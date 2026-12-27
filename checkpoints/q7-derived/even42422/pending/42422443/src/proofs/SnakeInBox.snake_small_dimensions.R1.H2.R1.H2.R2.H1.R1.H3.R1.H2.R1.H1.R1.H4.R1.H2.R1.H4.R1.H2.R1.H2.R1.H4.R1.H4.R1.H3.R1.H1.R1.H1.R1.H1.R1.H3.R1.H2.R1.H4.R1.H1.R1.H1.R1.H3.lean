import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s33953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 57349) (lf 57349)) (node (lf 828755251310133384) (lf 900818891990007836) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465167) (lf 9298194946625347829824) (lf 5436465167) (lf 5436465167)) (node (lf 139104127639781) (lf 738667307521572876) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 13490004101) (lf 3539307) (lf 13490004101) (lf 13490004101)) (node (lf 167130062766120) (lf 7084324435803647606824) (lf 167130062766120) (lf 167130062766120)) (node (lf 1549304248956272724) (lf 98415417835528) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1859795) (lf 8560226076996030562318) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 136352864755832) (lf 14429659287) (lf 14429659287)) (node (lf 1126004373065261234) (lf 9372062974519473537064) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8265145767599913156766) (lf 16577708126) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658288700) (lf 140751448047696) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365592719) (lf 9150422813661565763608) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 1008916279371497518) (lf 12819226783) (lf 12819226783)) (node (lf 108203214755541699262988326) (lf 84671522357256) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304224686273) (lf 9445804936808404729936) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1138823) (lf 3178813) (lf 1138823) (lf 1138823)) (node (lf 3020251149) (lf 1026930676673052700) (lf 3020251149) (lf 3020251149)) (node (lf 16040714383) (lf 1135030264822464608) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538181550126) (lf 8781541968785162420236) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9887652997285959254020) (lf 3375481) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9002857885867424759972) (lf 6862999535715749363752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569883) (lf 936847138179645452) (lf 14698569883) (lf 14698569883)) (node (lf 16980549861) (lf 120956614574106) (lf 16980549861) (lf 16980549861))) (node (node (lf 32437673631771) (lf 7084252369413516525592) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311925) (lf 7084387488397454164012) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025212113) (lf 103366105989162) (lf 123710025212113) (lf 123710025212113)) (node (lf 139104127525053) (lf 846766893926006820) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88255274414894044227608610) (lf 8265105198911463276568) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15369576581) (lf 900822192135553076) (lf 15369576581) (lf 15369576581)) (node (lf 66527500754985) (lf 130851011411976) (lf 66527500754985) (lf 66527500754985)) (lf 3383707))) (node (node (node (lf 1122437) (lf 3244363) (lf 1122437) (lf 1122437)) (node (lf 59927477723149) (lf 9150611967044938924060) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698586323) (lf 9298185950421209350228) (lf 14698586323) (lf 14698586323)) (node (lf 8855513644349823500462) (lf 8191048001141289992206) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9597722761) (lf 3211649) (lf 9597722761) (lf 9597722761)) (node (lf 1368215) (lf 8265006128515753967656) (lf 1368215) (lf 1368215)) (node (lf 139103053766869) (lf 1112497969141694478) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034793) (lf 129753378816036) (lf 8658034793) (lf 8658034793))) (node (node (lf 1286173) (lf 7895963151853741735960) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 1135017068803883052) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772475619) (lf 1044949474772582480) (lf 15772475619) (lf 15772475619)) (node (lf 141304358756543) (lf 999913472794427434) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6641602578041397330052) (lf 9372062965723380514840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789254) (lf 9150593965840568942644) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835899593) (lf 8117504215927661133832) (lf 136904835899593) (lf 136904835899593)) (lf 3293455))) (node (node (node (lf 10134610055) (lf 3277149) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810447) (lf 1080958479172468766) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609976533143) (lf 9372063005305799114848) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153054011731837136) (lf 8191093037137563779086) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 945853788618670227) (lf 131952938606636) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12416622745) (lf 9298113868637915480104) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451359) (lf 974890) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114833147) (lf 127555966140476) (lf 17114833147) (lf 17114833147))) (node (node (lf 103364630364300) (lf 9371720692151699734552) (lf 103364630364300) (lf 103364630364300)) (node (lf 4362592315) (lf 1144046258291195948) (lf 4362592315) (lf 4362592315)) (node (lf 134706081112293) (lf 1153052358504087662) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889394241) (lf 8707863110767084290118) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11745419427) (lf 1080956280014962716) (lf 11745419427) (lf 11745419427)) (node (lf 647179) (lf 9298167921729048674362) (lf 647179) (lf 647179)) (node (lf 7449960491) (lf 8707502790911056789516) (lf 7449960491) (lf 7449960491)) (lf 3440927)))) (node (node (node (node (lf 90119) (lf 3326257) (lf 90119) (lf 90119)) (node (lf 1044936279962452104) (lf 9297969746852769595420) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7449862223) (lf 1144046259633373248) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091565) (lf 846753699786473484) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7379454317793297612932) (lf 3260781) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 417827) (lf 1080958479843557416) (lf 417827) (lf 417827)) (node (lf 8255152219) (lf 1044933528968298504) (lf 8255152219) (lf 8255152219)) (node (lf 2007157) (lf 8707854072781503954958) (lf 2007157) (lf 2007157))) (node (node (lf 14429708439) (lf 131956428505155) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 8486285994806401679404) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 16577790056) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067180253) (lf 130856648556636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 999903581552459918) (lf 954873082366558232) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8657575999) (lf 1117002670428586030) (lf 8657575999) (lf 8657575999)) (node (lf 131407277777063) (lf 8191047997842755108872) (lf 131407277777063) (lf 131407277777063)) (lf 141303419248833))) (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 8412670146501176623132) (lf 59926403964965) (lf 59926403964965)) (node (lf 22549241934) (lf 1117018065336205412) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735783) (lf 8560226075896518934540) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 774704907278172292) (lf 3539321) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104730989123072213014) (lf 8412526037910170271784) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 999897532962947084) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547829) (lf 130852219371546) (lf 16443547829) (lf 16443547829))) (node (node (lf 85232590957988797898440714) (lf 1080949682676662296) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33538661785629) (lf 9297996777246626889772) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564942032) (lf 127555362160682) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513899808129212) (lf 8781541981979301953572) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274414894044227608580) (lf 9371909843336049639448) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125358554284164) (lf 9150422829054728552500) (lf 125358554284164) (lf 125358554284164)) (node (lf 1621361843598295080) (lf 7674584199774221926408) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3260681))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 1117024659453181980) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569875) (lf 9150593984532266614870) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107241) (lf 103363622961166) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9530605704) (lf 837753098071392280) (lf 9530605704) (lf 9530605704)) (node (lf 1515577) (lf 9371810772940340330536) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 999897533097164814) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956185273) (lf 13288128554) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537051025421) (lf 6420241640352802766872) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472877) (lf 9150539918246993887276) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 1071971072536854608) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106302) (lf 1044956066809085994) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412526040113556504708) (lf 8264852999531353325596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512009) (lf 1080990366486544436) (lf 13490512009) (lf 13490512009)) (node (lf 132506789159081) (lf 9445669789237164769288) (lf 132506789159081) (lf 132506789159081)) (lf 3227925))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 104465350049934) (lf 9150395795362336374814) (lf 104465350049934) (lf 104465350049934)) (node (lf 1108007568553853078) (lf 1117024664419237990) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007667) (lf 936826793187688462) (lf 1007667) (lf 1007667))) (node (node (lf 5704687641) (lf 837768491234181172) (lf 5704687641) (lf 5704687641)) (node (lf 16711688377) (lf 9150548923247225389096) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 12617441340) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114816747) (lf 114362497499206) (lf 17114816747) (lf 17114816747))) (node (node (lf 990895282651873420) (lf 8264925054926368129048) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228341807) (lf 6862999539014284247086) (lf 4228341807) (lf 4228341807)) (node (lf 15638241445) (lf 7674476113383164837896) (lf 15638241445) (lf 15638241445)) (node (lf 14167680482238421270592) (lf 9445777909713082318918) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 15503515783) (lf 6862963500321660567580) (lf 15503515783) (lf 15503515783)) (node (lf 12175328519692063621130) (lf 131954818678848) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 15906726115) (lf 9445426597056309575692) (lf 15906726115) (lf 15906726115)) (lf 3227941)))) (node (node (node (node (lf 286739) (lf 3522869) (lf 286739) (lf 286739)) (node (lf 58827831894059) (lf 8486340029205837201436) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966989007) (lf 1008922878186094676) (lf 14966989007) (lf 14966989007)) (node (lf 1135039063399415980) (lf 999876089398771724) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 352267) (lf 3211631) (lf 352267) (lf 352267)) (node (lf 1466531) (lf 7084333443002902364200) (lf 1466531) (lf 1466531)) (node (lf 6376087579) (lf 1153019920025387016) (lf 6376087579) (lf 6376087579)) (node (lf 8389566565) (lf 8707908115977032499214) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910025) (lf 136355549110392) (lf 1677910025) (lf 1677910025)) (node (lf 33539064504365) (lf 9371729710346070769708) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329693) (lf 16577839214) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719069) (lf 130856782774366) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2886000675) (lf 1117002668952191000) (lf 2886000675) (lf 2886000675)) (node (lf 106115624304824) (lf 1080987067548958766) (lf 106115624304824) (lf 106115624304824)) (node (lf 131407143297191) (lf 9127149576) (lf 131407143297191) (lf 131407143297191)) (lf 9482770506746634698944))) (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 8412724189696705167388) (lf 3020201997) (lf 3020201997)) (node (lf 15101206735) (lf 138554572865660) (lf 15101206735) (lf 15101206735)) (node (lf 132507191861423) (lf 8560280119092047478796) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 9961593105863866925062) (lf 3391869) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1515671) (lf 900822191330246696) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861204) (lf 1153019920293822476) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1040503) (lf 9445624763136495632410) (lf 1040503) (lf 1040503))) (node (node (lf 120407194837147) (lf 7822131139562495524888) (lf 120407194837147) (lf 120407194837147)) (node (lf 95509714830349899919622172) (lf 9150449846254446313516) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140752589668560) (lf 1044938479656304700) (lf 140752589668560) (lf 140752589668560)) (node (lf 70927023726687) (lf 9445732855025110859812) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125906229436579) (lf 9150593950447406153752) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027664488512300269574) (lf 9150449850652492824628) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608659625) (lf 846751500763217928) (lf 128108608659625) (lf 128108608659625)) (lf 3195149))) (node (node (node (lf 4764803079) (lf 3293521) (lf 4764803079) (lf 4764803079)) (node (lf 129754989961356) (lf 9372062967922403770396) (lf 129754989961356) (lf 129754989961356)) (node (lf 14832804051) (lf 1080989269927690336) (lf 14832804051) (lf 14832804051)) (node (lf 132507192074449) (lf 122055320911886) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13959790728) (lf 1144000075715338268) (lf 13959790728) (lf 13959790728)) (node (lf 8120639541) (lf 1035937876733116456) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520860) (lf 1071955127135223822) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1121531563521933496) (lf 15570108458) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6241361933) (lf 900814493674995736) (lf 6241361933) (lf 6241361933)) (node (lf 139100905971869) (lf 1080987067414741036) (lf 139100905971869) (lf 139100905971869)) (node (lf 107598678076773038304280612) (lf 1071978769118249054) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841401) (lf 8560181066288524214332) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 3154452519) (lf 6641584557038233780252) (lf 3154452519) (lf 3154452519)) (node (lf 15638077641) (lf 9150449853951027707962) (lf 15638077641) (lf 15638077641)) (node (lf 8855486620552901755048) (lf 9445732839631948070920) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162395))) (node (node (node (lf 9740061028098481635332) (lf 3359079) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176664227982) (lf 8412724190796216795166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167513) (lf 9372081032898448162936) (lf 5839167513) (lf 5839167513)) (node (lf 2007251) (lf 7305757407988951777294) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645284696068) (lf 131954281373760) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 9150449853405299277976) (lf 9150593959243499175976) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862863) (lf 16577511494) (lf 140202833862863) (lf 140202833862863)) (node (lf 16846119099) (lf 129755660517446) (lf 16846119099) (lf 16846119099))) (node (node (lf 10551960982613777399830) (lf 6862999526919656341528) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 9297969756748374245422) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 6051171642093026263048) (lf 16443547813) (lf 16443547813)) (node (lf 141304359002305) (lf 8560280156475442823248) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 7046766629) (lf 7895981168451274506268) (lf 7046766629) (lf 7046766629)) (node (lf 1925339) (lf 1080981571198697536) (lf 1925339) (lf 1925339)) (node (lf 1126030764565946594) (lf 108861046964236) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3522857)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 7896071240443822080028) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714439) (lf 131955758268502) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291503) (lf 7674737324360576057356) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 8486285992607378423848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853147) (lf 806234502648332300) (lf 14832853147) (lf 14832853147)) (node (lf 16980582645) (lf 10335109146) (lf 16980582645) (lf 16980582645))) (node (node (lf 101165338640520) (lf 5829873772398985314328) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860077) (lf 8264952087519248678956) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321745) (lf 936847139790258212) (lf 6510321745) (lf 6510321745)) (node (lf 141304224522429) (lf 140753058660456) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1017911383462019235) (lf 1080980469002698776) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 140750441906360) (lf 1117024660661141550) (lf 140750441906360) (lf 140750441906360)) (node (lf 9076870067985174806694) (lf 120955406614536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 7315234829) (lf 9298167905236374257692) (lf 7315234829) (lf 7315234829)) (node (lf 16174948553) (lf 9150548947436481200212) (lf 16174948553) (lf 16174948553)) (node (lf 140203773452463) (lf 8781713105571002810380) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745222791) (lf 3383707) (lf 11745222791) (lf 11745222791)) (node (lf 1466519) (lf 9297996775047603634216) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441811996) (lf 98415820488718) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2089207) (lf 114360215797796) (lf 2089207) (lf 2089207))) (node (node (lf 8043492070650799079562) (lf 6346436649659320827928) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103916399665309) (lf 1008916279237279788) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913024035) (lf 1044943977214443590) (lf 6913024035) (lf 6913024035)) (node (lf 141304358985951) (lf 999907975236206634) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125905424130181) (lf 1080990364607496216) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023044231) (lf 1135017069340753972) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835915945) (lf 1044909887320309768) (lf 136904835915945) (lf 136904835915945)) (lf 3326221))) (node (node (node (lf 9597689991) (lf 3277145) (lf 9597689991) (lf 9597689991)) (node (lf 4228243499) (lf 1080956280149180446) (lf 4228243499) (lf 4228243499)) (node (lf 6376054855) (lf 1117024664016584800) (lf 6376054855) (lf 6376054855)) (node (lf 141303419347153) (lf 140747018862606) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1812127763) (lf 131952670171176) (lf 1812127763) (lf 1812127763)) (node (lf 8120639529) (lf 7896161319033439420456) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001999) (lf 936847139119169562) (lf 53332690001999) (lf 53332690001999)) (node (lf 8389615675) (lf 108864268189756) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 8412490000317058220056) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697948) (lf 9150611975841031946284) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108474425509) (lf 1153057309863182440) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023808577) (lf 9445669823322025230406) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11342766243) (lf 7822176177757792567324) (lf 11342766243) (lf 11342766243)) (node (lf 1044949476249747592) (lf 8265105217603160948794) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925227) (lf 6051171644292049518604) (lf 1925227) (lf 1925227)) (lf 3293467))) (node (node (node (lf 1188972293469052932) (lf 3211625) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4362444841) (lf 9150620975343705309214) (lf 4362444841) (lf 4362444841)) (node (lf 8120967253) (lf 12013600776) (lf 8120967253) (lf 8120967253)) (node (lf 2023603) (lf 8781541969884674048014) (lf 2023603) (lf 2023603))) (node (node (lf 5838725143) (lf 123158724870155) (lf 5838725143) (lf 5838725143)) (node (lf 94905178124558541550665754) (lf 1080990365681238056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612319) (lf 16577593424) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889492541) (lf 122059750096976) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 105014032031887) (lf 7896044216647034552344) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114341567) (lf 900825490267832366) (lf 17114341567) (lf 17114341567)) (node (lf 57731273252903) (lf 8117206978352254140424) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304358904001) (lf 9445732879214366670928) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 92919941079177) (lf 6862972507520915324956) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 9150593972437638709312) (lf 1695823) (lf 1695823)) (node (lf 1639378441399517228) (lf 127552744914956) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3309867))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 90117) (lf 90117)) (node (lf 1044936279962468516) (lf 8264952078723155656732) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6375989319) (lf 9371981922920320254016) (lf 6375989319) (lf 6375989319)) (node (lf 130307900350637) (lf 6936714439023520940044) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 11342651529) (lf 3178861) (lf 11342651529) (lf 11342651529)) (node (lf 167130062749736) (lf 900814494748737576) (lf 167130062749736) (lf 167130062749736)) (node (lf 1549291054145634328) (lf 846775145363636232) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1859763) (lf 8707800029585975410702) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 131955757768790) (lf 10671546515) (lf 10671546515)) (node (lf 1126003273486450842) (lf 9372080988917983051816) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194654) (lf 15570108467) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768237) (lf 122060555403356) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 855771350710796430) (lf 9297996766251510611992) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 1026930677881012270) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777123) (lf 6051225685288554807304) (lf 131407277777123) (lf 131407277777123)) (node (lf 141303956250849) (lf 8781650099156684619868) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1204359) (lf 3195197) (lf 1204359) (lf 1204359)) (node (lf 7315234859) (lf 131954818383900) (lf 7315234859) (lf 7315234859)) (node (lf 1712209) (lf 1144037464077221984) (lf 1712209) (lf 1712209)) (node (lf 132507192090855) (lf 9445624755439914237964) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10537246853) (lf 3408249) (lf 10537246853) (lf 10537246853)) (node (lf 1098981675520925874) (lf 7084360464600666636328) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16846119067) (lf 1112503466565697548) (lf 16846119067) (lf 16846119067)) (node (lf 16980549845) (lf 122056126218266) (lf 16980549845) (lf 16980549845))) (node (node (lf 50029859659795) (lf 900805697581842456) (lf 50029859659795) (lf 50029859659795)) (node (lf 35738221912093) (lf 8264979109117012951084) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345490653) (lf 108863664209962) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513900345131228) (lf 936838887815594020) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274378863047984037892) (lf 1080981568514342936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15302557896) (lf 8264979113515059462196) (lf 15302557896) (lf 15302557896)) (node (lf 66527500738601) (lf 140746616209416) (lf 66527500738601) (lf 66527500738601)) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3260747) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 9298185919634883772444) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 1117024663211278420) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762365821102) (lf 8707556835206096961550) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14026924173) (lf 3277185) (lf 14026924173) (lf 14026924173)) (node (lf 2023591) (lf 1080969474959999016) (lf 2023591) (lf 2023591)) (node (lf 121510733455517) (lf 936847138313863182) (lf 121510733455517) (lf 121510733455517)) (node (lf 113643749955258445950943288) (lf 130852890460196) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946378253) (lf 8264898033328603856920) (lf 1946378253) (lf 1946378253)) (node (lf 106115557138605) (lf 1144024268058640428) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 1112516665268830288) (lf 15504007331) (lf 15504007331)) (node (lf 140204578824415) (lf 1044949469739221034) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8412526040113757855906) (lf 9372080980121890029592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575865442438) (lf 9298167918430513791028) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136904835899561) (lf 8191291192222633558024) (lf 136904835899561) (lf 136904835899561)) (lf 3326223))) (node (node (node (lf 11208351879) (lf 3293533) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 9371720695450234617886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553951430) (lf 9372081019704308629600) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153054011731804368) (lf 8707601871202370748430) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3556974611) (lf 1116987274916986924) (lf 3556974611) (lf 3556974611)) (node (lf 16711622837) (lf 8265105207707556298792) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 2023466) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599019) (lf 129754989428796) (lf 16980599019) (lf 16980599019))) (node (node (lf 120956816408716) (lf 6862972505321892069400) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362592303) (lf 9298276000423524368428) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 76974940848136) (lf 15906709733) (lf 15906709733)) (node (lf 70926620958785) (lf 8781650087062056714310) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15503515811) (lf 9150341751067296202780) (lf 15503515811) (lf 15503515811)) (node (lf 745539) (lf 9298276008120105762874) (lf 745539) (lf 745539)) (node (lf 8255266859) (lf 84671790792716) (lf 8255266859) (lf 8255266859)) (lf 3490079)))) (node (node (node (node (lf 155655) (lf 3375413) (lf 155655) (lf 155655)) (node (lf 32438747504683) (lf 7084387479601361141788) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989263) (lf 9298276011418640646208) (lf 6375989263) (lf 6375989263)) (node (lf 139104127590573) (lf 891789696731267084) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 106507) (lf 3309933) (lf 106507) (lf 106507)) (node (lf 417811) (lf 9150359772062875484200) (lf 417811) (lf 417811)) (node (lf 6241869851) (lf 1112516660436992008) (lf 6241869851) (lf 6241869851)) (node (lf 8389599349) (lf 8560289127390813863950) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642887) (lf 1117015862219309152) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 1080959579623637036) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 15839158380) (lf 1843297) (lf 1843297)) (node (lf 139105067180221) (lf 140752253354076) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 999903581552427150) (lf 963880281621315608) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8657575997) (lf 1135017068938100782) (lf 8657575997) (lf 8657575997)) (node (lf 128108608413863) (lf 8559982879317617229832) (lf 128108608413863) (lf 128108608413863)) (lf 9482770506747171700960))) (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 59927477723179) (lf 8265105201110486532124) (lf 59927477723179) (lf 59927477723179)) (node (lf 184724396580942) (lf 131956832010342) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192058031) (lf 8707800028486463782924) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 1515699) (lf 1080962877890134056) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 1044933529236733964) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443416757) (lf 140747824168986) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590957989897410068490) (lf 9150287705672744402968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723570810925) (lf 7896071249239915102252) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709958095056) (lf 129754385449002) (lf 123709958095056) (lf 123709958095056)) (node (lf 9335178535360133824700) (lf 8191291207615796346916) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905424130211) (lf 8412724187497681911832) (lf 125905424130211) (lf 125905424130211)) (node (lf 15302557828) (lf 9297996781644673400884) (lf 15302557828) (lf 15302557828)) (node (lf 132506789404901) (lf 8117306057544056471560) (lf 132506789404901) (lf 132506789404901)) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3211601) (lf 1006706695) (lf 1006706695)) (node (lf 103365704188044) (lf 1135039057962696732) (lf 103365704188044) (lf 103365704188044)) (node (lf 981902380739747986) (lf 1080989269256601686) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 141303419363565) (lf 108861181181966) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 114358739894408) (lf 1008889885857701912) (lf 114358739894408) (lf 114358739894408)) (node (lf 4362543157) (lf 963880282695057448) (lf 4362543157) (lf 4362543157)) (node (lf 139103053717661) (lf 1044933529370951694) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284712) (lf 13959299114) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51129237069837) (lf 6641602569237720039448) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472861) (lf 8265105209906579554348) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930430972003) (lf 1112519963803762768) (lf 59930430972003) (lf 59930430972003)) (node (lf 9445881521099733975230) (lf 1071977664975962154) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412526040113757855876) (lf 9150296715071022415900) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128107132035271) (lf 1117024661063794740) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 8191345235418162102280) (lf 136904835670185) (lf 136904835670185)) (lf 3277077))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130854635823270) (lf 963880282023968798) (lf 130854635823270) (lf 130854635823270)) (node (lf 9076798001593970114710) (lf 1135043461646352504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395718072385586) (lf 999877188910399502) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5704687645) (lf 1008908580441292858) (lf 5704687645) (lf 5704687645)) (node (lf 12416524441) (lf 8412724196293774934056) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862875) (lf 13288128563) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114816731) (lf 120959567364166) (lf 17114816731) (lf 17114816731))) (node (node (lf 120958896808076) (lf 1080959578281459736) (lf 120958896808076) (lf 120958896808076)) (node (lf 4228341791) (lf 7084360467899201519662) (lf 4228341791) (lf 4228341791)) (node (lf 16443613413) (lf 8559919828922833928200) (lf 16443613413) (lf 16443613413)) (node (lf 14167680481138641207360) (lf 8781713137456840015942) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 1384489) (lf 7084324429206577840156) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 1117002671636545600) (lf 1794255) (lf 1794255)) (node (lf 16846266603) (lf 90169349013516) (lf 16846266603) (lf 16846266603)) (lf 3309861)))) (node (node (node (node (lf 548883) (lf 3359031) (lf 548883) (lf 548883)) (node (lf 90067113590792198824411146) (lf 1080966175619760156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 131955624050772) (lf 16040730831) (lf 16040730831)) (node (lf 1135037413930598572) (lf 1062926485121482764) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1155211) (lf 3244399) (lf 1155211) (lf 1155211)) (node (lf 1466515) (lf 900815594260381736) (lf 1466515) (lf 1466515)) (node (lf 14967087323) (lf 806222408020246540) (lf 14967087323) (lf 14967087323)) (node (lf 8389566549) (lf 8781695092272004923406) (lf 8389566549) (lf 8389566549))) (node (node (lf 204809) (lf 138554572365948) (lf 204809) (lf 204809)) (node (lf 33539064504349) (lf 6862999537914772619308) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338129) (lf 17181335680) (lf 6510338129) (lf 6510338129)) (node (lf 141304224719037) (lf 140752387571806) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11208532131) (lf 1135017067461705752) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231151800) (lf 9150593962542034059310) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266394310) (lf 103363220307976) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 9482770504547611443392))) (node (node (node (lf 73733) (lf 3211591) (lf 73733) (lf 73733)) (node (lf 7315234853) (lf 8486511165991677591580) (lf 7315234853) (lf 7315234853)) (node (lf 16174948559) (lf 139654084493438) (lf 16174948559) (lf 16174948559)) (node (lf 140203773485287) (lf 8781641047976964751372) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9961593105864873598986) (lf 3416479) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 2023609) (lf 8264979106917989695528) (lf 2023609) (lf 2023609)) (node (lf 12839366271999406669852) (lf 12013649934) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974951) (lf 11006197796) (lf 974951) (lf 974951))) (node (node (lf 120409073885339) (lf 7895918115857467949080) (lf 120409073885339) (lf 120409073885339)) (node (lf 95509714830349899516968988) (lf 9298023798844391161900) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140752589652176) (lf 1071960077420576828) (lf 140752589652176) (lf 140752589652176)) (node (lf 115457138711704186634747966) (lf 891816085010481194) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 99517413531813) (lf 9298167903037351002136) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736546106338197510) (lf 9298023803242437673012) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803303) (lf 936823494652805128) (lf 136905372803303) (lf 136905372803303)) (lf 3244301))) (node (node (node (lf 1543626759) (lf 3342673) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763625100) (lf 9372080982320913285148) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443482325) (lf 9150612004428334268512) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363537) (lf 127552879132686) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1204243) (lf 109961767116830) (lf 1204243) (lf 1204243)) (node (lf 4362543145) (lf 131954818482216) (lf 4362543145) (lf 4362543145)) (node (lf 1135028616763703452) (lf 1153019920428040206) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153058410315186360) (lf 15838576682) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6241624093) (lf 7822194189957278826520) (lf 6241624093) (lf 6241624093)) (node (lf 139100905906333) (lf 9150593961442522431532) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134604255219359170596) (lf 1062977067421630568) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 70927023841377) (lf 8707755018878469062716) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 2751782919) (lf 6862945485923151052828) (lf 2751782919) (lf 2751782919)) (node (lf 14027399305) (lf 9298023806540972556346) (lf 14027399305) (lf 14027399305)) (node (lf 9150634525732254580904) (lf 8781695088973470040072) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195163))) (node (node (node (lf 1188963496369373188) (lf 3408231) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3154485289) (lf 8486511167091189219358) (lf 3154485289) (lf 3154485289)) (node (lf 8120967255) (lf 806221308240166920) (lf 8120967255) (lf 8120967255)) (node (lf 2007219) (lf 8191246159524894654478) (lf 2007219) (lf 2007219))) (node (node (lf 10182981059645553131524) (lf 1116998270033264704) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1531963) (lf 9298167911833444024360) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 13959299123) (lf 140202833862815) (lf 140202833862815)) (node (lf 9372081034554964132026) (lf 130855172161606) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10551960982613777399822) (lf 7896017195049270280216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575611) (lf 7084387489496965791790) (lf 12953575611) (lf 12953575611)) (node (lf 9003074085041039229092) (lf 639585916695986184) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358969585) (lf 9445723872015111913552) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 57727112224777) (lf 8264916049926136627228) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794187) (lf 9150548936441364922432) (lf 1794187) (lf 1794187)) (node (lf 1941613) (lf 114358605185036) (lf 1941613) (lf 1941613)) (lf 3162411)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 1080969474154692636) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 1117010368754810966) (lf 13893165199) (lf 13893165199)) (node (lf 13503584176538450182222) (lf 8191246158425383026700) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1206980094170578948) (lf 3482023) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103916265447589) (lf 9150368779262130241576) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070931) (lf 98415686270988) (lf 14967070931) (lf 14967070931)) (node (lf 16712114405) (lf 103364428267546) (lf 16712114405) (lf 16712114405))) (node (node (lf 101165338640520) (lf 6346382606463792283672) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860061) (lf 1080962878158569516) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838173) (lf 1062947929356861476) (lf 8657838173) (lf 8657838173)) (node (lf 139104664527069) (lf 130857722298476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351717) (lf 9150539907251877609496) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 1135039059170656302) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 122054918258696) (lf 1908841) (lf 1908841)) (lf 3227907))) (node (node (node (lf 303109) (lf 3342663) (lf 303109) (lf 303109)) (node (lf 33538124849165) (lf 9371954881531346681884) (lf 33538124849165) (lf 33538124849165)) (node (lf 16175079633) (lf 8412724220483030745172) (lf 16175079633) (lf 16175079633)) (node (lf 140203773255855) (lf 84671925010446) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 11745353871) (lf 3408255) (lf 11745353871) (lf 11745353871)) (node (lf 1564839) (lf 9371783751342576058408) (lf 1564839) (lf 1564839)) (node (lf 123709890978005) (lf 135799215833102) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023655) (lf 120957285662756) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539944263818) (lf 6862945483724127797272) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100906021045) (lf 1026930677746794540) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 1062958375723958342) (lf 15504023779) (lf 15504023779)) (node (lf 141304358985919) (lf 1062958370958917674) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 99517413499013) (lf 1117024659184746520) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575865450695) (lf 1080981570393391156) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136905372803301) (lf 7305757404690416893960) (lf 136905372803301) (lf 136905372803301)) (lf 3162383))) (node (node (node (lf 10134560903) (lf 3178845) (lf 10134560903) (lf 10134560903)) (node (lf 3154468879) (lf 9150341752166807830558) (lf 3154468879) (lf 3154468879)) (node (lf 5839052823) (lf 1135039062526099552) (lf 5839052823) (lf 5839052823)) (node (lf 141303419314385) (lf 6936714440123032567822) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403111059) (lf 783720902490964012) (lf 10403111059) (lf 10403111059)) (node (lf 8120639513) (lf 8265096200508301541416) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701911) (lf 12013830180) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833435) (lf 114361826410556) (lf 8523833435) (lf 8523833435))) (node (node (lf 121506572230797) (lf 1080958478769815576) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401632412) (lf 9150620983040286703660) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906676963) (lf 1071986465699643500) (lf 15906676963) (lf 15906676963)) (node (lf 70927023611969) (lf 8560280150977884684358) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 11745435815) (lf 8264898035527627112476) (lf 11745435815) (lf 11745435815)) (node (lf 647235) (lf 8486511182484352008250) (lf 647235) (lf 647235)) (node (lf 7449976939) (lf 639588115719241740) (lf 7449976939) (lf 7449976939)) (lf 3326235))) (node (node (node (lf 10268778631) (lf 3228009) (lf 10268778631) (lf 10268778631)) (node (lf 1369129474180087848) (lf 9298275992726942973982) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6510256153) (lf 9127780360) (lf 6510256153) (lf 6510256153)) (node (lf 2056419) (lf 9445624756539425865742) (lf 2056419) (lf 2056419))) (node (node (lf 10268893331) (lf 123158725222496) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559963) (lf 1117024660258488360) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699579551) (lf 14764703795) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889361469) (lf 127557308317776) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606218076303) (lf 8264979098121896673304) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 8265006131814288850990) (lf 12819325103) (lf 12819325103)) (node (lf 61029808136231) (lf 8559928836122088685576) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304224751841) (lf 8707908152260916215888) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 101716168319113) (lf 1080959578549895196) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465223) (lf 9298167925027583557696) (lf 5436465223) (lf 5436465223)) (node (lf 13429788191944845590572) (lf 129751768203276) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3326251))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 286725) (lf 286725)) (node (lf 1044928033423917192) (lf 1080962877084827676) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731143) (lf 1117024661869101120) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091621) (lf 7674584201973245181964) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13490135177) (lf 3195245) (lf 13490135177) (lf 13490135177)) (node (lf 434227) (lf 8264916056523206393896) (lf 434227) (lf 434227)) (node (lf 1794139) (lf 936847137911209992) (lf 1794139) (lf 1794139)) (node (lf 1728691) (lf 8781587005880947834894) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 131956428505099) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078618) (lf 900815594528817196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161129118) (lf 15570722920) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768221) (lf 127558113624156) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 999886538786652302) (lf 7896071238244798824472) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325151) (lf 1035937877135769646) (lf 17114325151) (lf 17114325151)) (node (lf 128108608643271) (lf 693629112224530440) (lf 128108608643271) (lf 128108608643271)) (node (lf 141303956250817) (lf 9445732885811436437596) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1335431) (lf 3277117) (lf 1335431) (lf 1335431)) (node (lf 33538124898341) (lf 1117002669220626460) (lf 33538124898341) (lf 33538124898341)) (node (lf 184724396580942) (lf 1035953272043389028) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735787) (lf 8117504218126684389388) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11610988677) (lf 3449251) (lf 11610988677) (lf 11610988677)) (node (lf 1098979476296319140) (lf 900818892795314216) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029675162) (lf 990868890009886732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549813) (lf 127553684439066) (lf 16980549813) (lf 16980549813))) (node (node (lf 85232590831888008332066826) (lf 7895909108658213191704) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723839311917) (lf 1080966176693501996) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345490641) (lf 114361222430762) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513900345131196) (lf 1062939679261016100) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88255274414891845003001860) (lf 9150548914451132366872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14228717700) (lf 8486340042399976734772) (lf 14228717700) (lf 14228717700)) (node (lf 1621361843598311524) (lf 738665108498317320) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3211529))) (node (node (node (lf 1155205) (lf 3293515) (lf 1155205) (lf 1155205)) (node (lf 130304812884133) (lf 1080990364875931676) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698602707) (lf 8412724221582542372950) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762097385646) (lf 90169483231246) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14026924169) (lf 3309953) (lf 14026924169) (lf 14026924169)) (node (lf 2023575) (lf 9150449844055423057960) (lf 2023575) (lf 2023575)) (node (lf 139103053766813) (lf 1112503466699915278) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956283625) (lf 140748495257636) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4093878299) (lf 1080956279746527256) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472885) (lf 7896161321232462676012) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772442787) (lf 1062963873282097232) (lf 15772442787) (lf 15772442787)) (node (lf 140203773386943) (lf 1062963868517138474) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412490009117514285188) (lf 6862900449926877265948) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 9150611980239078457396) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803273) (lf 8560226073697495678984) (lf 136905372803273) (lf 136905372803273)) (lf 3178773))) (node (node (node (lf 13355835527) (lf 3342685) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 6862999530218191224862) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951382) (lf 1080990369707769956) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011597586640) (lf 9445471634152094990350) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3557007385) (lf 837765197531136046) (lf 3557007385) (lf 3557007385)) (node (lf 12953526441) (lf 8486466136592473571368) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 12616958003) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599003) (lf 130854501072956) (lf 16980599003) (lf 16980599003))) (node (node (lf 120958896808090) (lf 900815593186639896) (lf 120958896808090) (lf 120958896808090)) (node (lf 4362592287) (lf 9372062976718496792620) (lf 4362592287) (lf 4362592287)) (node (lf 130307766132901) (lf 6051162634893771505672) (lf 130307766132901) (lf 130307766132901)) (node (lf 14167680482238421467232) (lf 9445732873716808532038) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 11745419399) (lf 9297915703657241051164) (lf 11745419399) (lf 11745419399)) (node (lf 876611) (lf 963880284305670208) (lf 876611) (lf 876611)) (node (lf 109412288176133265261609002) (lf 7305604284502109274124) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3522847)))) (node (node (node (node (lf 286727) (lf 3391797) (lf 286727) (lf 286727)) (node (lf 32438613270563) (lf 900822190524940316) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731087) (lf 9372062987713613070400) (lf 7449731087) (lf 7449731087)) (node (lf 1135039063399416036) (lf 936825693676060684) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 122891) (lf 3342701) (lf 122891) (lf 122891)) (node (lf 1482931) (lf 9297933724652820332584) (lf 1482931) (lf 1482931)) (node (lf 6376087635) (lf 1062947927477813256) (lf 6376087635) (lf 6376087635)) (node (lf 8121131093) (lf 8707863079980758712334) (lf 8121131093) (lf 8121131093))) (node (node (lf 7895918115861830975622) (lf 1135030260728823904) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026781) (lf 9150368781461153497132) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 16577822828) (lf 6510338141) (lf 6510338141)) (node (lf 139105067049149) (lf 127558247841886) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1335331) (lf 1008916277895102488) (lf 1335331) (lf 1335331)) (node (lf 11806492703664705601592) (lf 1144024268192858158) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407143526599) (lf 9445426594857286320136) (lf 131407143526599) (lf 131407143526599)) (lf 9482770506747171700928))) (node (node (node (lf 729663413244969092) (lf 3440961) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 59926403964941) (lf 1080981568782778396) (lf 59926403964941) (lf 59926403964941)) (node (lf 184724396580942) (lf 1117019164847833190) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735759) (lf 9445669791436188024844) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9961448981879698046982) (lf 3219847) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564857) (lf 9297969753449839362088) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 1062947927746248716) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298276040562678857908) (lf 9445471640749164757018) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 87421711769747) (lf 6198817661073102192664) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570810909) (lf 8265006130714777223212) (lf 68723570810909) (lf 68723570810909)) (node (lf 140752589668572) (lf 130853897093162) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872510601273245884) (lf 8707800041680603316260) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 99517413499043) (lf 8486511163792654336024) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 8781388844198808289288) (lf 136904835916005) (lf 136904835916005)) (lf 3326217))) (node (node (node (lf 1543577607) (lf 3244369) (lf 1543577607) (lf 1543577607)) (node (lf 129754989961380) (lf 1144046257217454108) (lf 129754989961380) (lf 129754989961380)) (node (lf 1744981) (lf 1135039061855010902) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 114358739402766) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13959807116) (lf 774704907143184412) (lf 13959807116) (lf 13959807116)) (node (lf 3825639465) (lf 1008916278968844328) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520916) (lf 1062947927880466446) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445854497302812360888) (lf 14764703786) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51131384569883) (lf 6862963498122637312024) (lf 51131384569883) (lf 51131384569883)) (node (lf 103915996946589) (lf 9150548925446248644652) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745951333) (lf 1044956071842349148) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445881518900173848766) (lf 1071984262045827114) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1368103) (lf 9371657643955939688476) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 8265006138411358617658) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063176) (lf 8560280116893024223240) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293461))) (node (node (node (lf 1122313) (lf 3375461) (lf 1122313) (lf 1122313)) (node (lf 130853629116558) (lf 7896161313535881281566) (lf 130853629116558) (lf 130853629116558)) (node (lf 6510272597) (lf 1144050660901109880) (lf 6510272597) (lf 6510272597)) (node (lf 2056437) (lf 1044913185855193102) (lf 2056437) (lf 2056437))) (node (node (lf 10182836931263069306884) (lf 131953878720570) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 16711622825) (lf 8486511172588747358248) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 13289021510) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816699) (lf 122059079008326) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 9150368770466037219352) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 1080962878292787246) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079461) (lf 8707493781512778776584) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002361) (lf 9445795924111591833670) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 7046766631) (lf 900814493943431196) (lf 7046766631) (lf 7046766631)) (node (lf 1925327) (lf 7896161332227578953792) (lf 1925327) (lf 1925327)) (node (lf 16040943843) (lf 9395585036) (lf 16040943843) (lf 16040943843)) (lf 3326245)))) (node (node (node (node (lf 548899) (lf 3424567) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 9150422815860589019164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448463) (lf 1008923977697722454) (lf 14027448463) (lf 14027448463)) (node (lf 1135039063399366828) (lf 1071933684510441484) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1171595) (lf 3285391) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 8264925063722461151272) (lf 1482805) (lf 1482805)) (node (lf 14832853203) (lf 12013633548) (lf 14832853203) (lf 14832853203)) (node (lf 8389566517) (lf 8781713106670514438158) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268885128) (lf 1135043454868357240) (lf 10268885128) (lf 10268885128)) (node (lf 68723570860085) (lf 7084360466799689891884) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838175) (lf 98417296883748) (lf 8657838175) (lf 8657838175)) (node (lf 141304224653533) (lf 129757942218856) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15235063971) (lf 7896161310237346398232) (lf 15235063971) (lf 15235063971)) (node (lf 140750441922748) (lf 9150620984139798331438) (lf 140750441922748) (lf 140750441922748)) (node (lf 9076870068535266394278) (lf 108860778528776) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 9482761497348356702400))) (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (node (lf 4094009357) (lf 1080987066340999196) (lf 4094009357) (lf 4094009357)) (node (lf 132506252353737) (lf 1135043458961997944) (lf 132506252353737) (lf 132506252353737)) (node (lf 131407411994799) (lf 9445723834631716569100) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81605370723245044522893318) (lf 3539325) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1564851) (lf 8412553059507934543912) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861148) (lf 16577052686) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974935) (lf 103365099356196) (lf 974935) (lf 974935))) (node (node (lf 120409073901723) (lf 8412426949922274918424) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557187757) (lf 9371810775139363586092) (lf 106115557187757) (lf 106115557187757)) (node (lf 6913040483) (lf 936857586157355078) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634616894) (lf 1044938474622779434) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 95119098552453) (lf 9371954879332323426328) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023060679) (lf 9371810779537410097204) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 990866690986557448) (lf 132506789404873) (lf 132506789404873)) (lf 3260685))) (node (node (node (lf 2617368583) (lf 3211609) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 900812295054360606) (lf 1433647) (lf 1433647)) (node (lf 134155184283858) (lf 9298185957018279116896) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419347177) (lf 129751902421006) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 188435) (lf 1116979578335592478) (lf 188435) (lf 188435)) (node (lf 4362543129) (lf 1117002670025932840) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232471708) (lf 12013748250) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056315) (lf 15972810794) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 7895981166252251250712) (lf 51131384569869) (lf 51131384569869)) (node (lf 7084401006900703232156) (lf 9371954890327439704108) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307766132963) (lf 1071984266676387944) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841345) (lf 8781541995173441486908) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6912548903) (lf 7084306414808068325404) (lf 6912548903) (lf 6912548903)) (node (lf 15638012041) (lf 9371810782835944980538) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052579047833768) (lf 9445777875628221857800) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3244315))) (node (node (node (lf 1188972292462395396) (lf 3457383) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4362461229) (lf 9150593953745941037086) (lf 4362461229) (lf 4362461229)) (node (lf 6510272537) (lf 806222407751811080) (lf 6510272537) (lf 6510272537)) (node (lf 2056439) (lf 8560181040999756775438) (lf 2056439) (lf 2056439))) (node (node (lf 10182981059645553180676) (lf 1135012668542779456) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 33539064422427) (lf 9371954888128416448552) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202699612375) (lf 13960110160) (lf 140202699612375) (lf 140202699612375)) (node (lf 2072701) (lf 140750776959046) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777367054) (lf 1080962876816392216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575599) (lf 9150422825756193669166) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 6936615357632695353352) (lf 1892455) (lf 1892455)) (node (lf 141304358969569) (lf 8560289163674697580624) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 7046766601) (lf 1080958479038251036) (lf 7046766601) (lf 7046766601)) (node (lf 1925259) (lf 8412724209487914467392) (lf 1925259) (lf 1925259)) (node (lf 1639378441399517284) (lf 120955675049996) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 3020251173) (lf 9150449837458353291292) (lf 3020251173) (lf 3020251173)) (node (lf 16040845519) (lf 131956429357152) (lf 16040845519) (lf 16040845519)) (node (lf 13503516619794991923246) (lf 8560181039900245147660) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1206988890263601156) (lf 3359091) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 134702591025317) (lf 9297942731852075089960) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846151899) (lf 135799081615372) (lf 16846151899) (lf 16846151899)) (node (lf 16712114389) (lf 108861986488346) (lf 16712114389) (lf 16712114389))) (node (node (lf 12349284488) (lf 6641530511643681980440) (lf 12349284488) (lf 12349284488)) (node (lf 35738221977645) (lf 9150395803058917769260) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010313297) (lf 1071955128611618852) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527037) (lf 140753327095916) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528894308389) (lf 9298113859841822457880) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369674953) (lf 9298276001523035996206) (lf 15369674953) (lf 15369674953)) (node (lf 66527500755045) (lf 127552476479496) (lf 66527500755045) (lf 66527500755045)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 3162443) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723173) (lf 8486529180390187106332) (lf 59927477723173) (lf 59927477723173)) (node (lf 1080987069898670280) (lf 1080987070099095636) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372026984762366017742) (lf 7674539167076483022862) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13892837519) (lf 3441023) (lf 13892837519) (lf 13892837519)) (node (lf 1564823) (lf 7822284270745919422504) (lf 1564823) (lf 1564823)) (node (lf 139103322218715) (lf 846775145766289422) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023639) (lf 122056797306916) (lf 2023639) (lf 2023639))) (node (node (lf 8043618171440365453450) (lf 900812294651707416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399599773) (lf 131954818514988) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772459235) (lf 1071965574978715718) (lf 15772459235) (lf 15772459235)) (node (lf 141304358887647) (lf 1153030364848504874) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229502117) (lf 1135039057694261272) (lf 125906229502117) (lf 125906229502117)) (node (lf 963883583378350214) (lf 8486511179185817124916) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 132506789388489) (lf 8117414143935113560072) (lf 132506789388489) (lf 132506789388489)) (lf 3211535))) (node (node (node (lf 11208302727) (lf 3195229) (lf 11208302727) (lf 11208302727)) (node (lf 7449468971) (lf 7895981169550786134046) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631495) (lf 1144046261780856928) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153054011731837160) (lf 7674584203072756809742) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 109962706640940) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 1080980470076440616) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 417834) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833403) (lf 120958896275516) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719730843) (lf 9150359763266782461976) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298010295745849426076) (lf 1117024660526923820) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307497681061) (lf 1112519965682810988) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590881) (lf 9445723866517553774662) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 11342766215) (lf 8412471988117571960860) (lf 11342766215) (lf 11342766215)) (node (lf 745551) (lf 1080987068354265146) (lf 745551) (lf 745551)) (node (lf 8255283307) (lf 7305550241306580729868) (lf 8255283307) (lf 8255283307)) (lf 3391773))) (node (node (node (lf 11342520455) (lf 3309929) (lf 11342520455) (lf 11342520455)) (node (lf 167128854790184) (lf 6420241649148895789096) (lf 167128854790184) (lf 167128854790184)) (node (lf 8120868889) (lf 16577003528) (lf 8120868889) (lf 8120868889)) (node (lf 2056403) (lf 8117504219226196017166) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 123158724870211) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393243) (lf 1135039058768003112) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699514015) (lf 14765416540) (lf 140202699514015) (lf 140202699514015)) (node (lf 68726792364093) (lf 129756331606096) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122608365592731) (lf 8486340027006813945880) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 8486367060699206123566) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798918) (lf 8707502788712033533960) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 141304224751809) (lf 9445777915210640457808) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 128105521160357) (lf 6862999529118679597084) (lf 128105521160357) (lf 128105521160357)) (node (lf 6376005711) (lf 9371954901322555981888) (lf 6376005711) (lf 6376005711)) (node (lf 1639378441399468076) (lf 130851279847436) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3440943))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 1044936279962468488) (lf 9150395794262824747036) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5302181903) (lf 1135039060378615872) (lf 5302181903) (lf 5302181903)) (node (lf 132507057823917) (lf 8191093036038052151308) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13490266249) (lf 3244397) (lf 13490266249) (lf 13490266249)) (node (lf 483379) (lf 8412490009113151242280) (lf 483379) (lf 483379)) (node (lf 6376104027) (lf 1112503466297262088) (lf 6376104027) (lf 6376104027)) (node (lf 9224480056518695862450) (lf 9445669792535699652622) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671546503) (lf 131956428857440) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 8264925065921484406828) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 15570231400) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768189) (lf 129757136912476) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 999903581552459926) (lf 1080969473886257176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 131954818531374) (lf 1581121) (lf 1581121)) (node (lf 131407277777095) (lf 8117261021547782684680) (lf 131407277777095) (lf 131407277777095)) (node (lf 141303956119745) (lf 8781695135152958406748) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 1135017067730141212) (lf 24741897609229) (lf 24741897609229)) (node (lf 184724396580942) (lf 131956697792612) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192090799) (lf 8191291194421656813580) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11611119757) (lf 3473785) (lf 11611119757) (lf 11611119757)) (node (lf 1098981675319574692) (lf 8264952085320225423400) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810525) (lf 990868891822161932) (lf 1810525) (lf 1810525)) (node (lf 16443547861) (lf 129752707727386) (lf 16443547861) (lf 16443547861))) (node (node (lf 85232590957989897477251082) (lf 8264843990133075312664) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723839311901) (lf 9150422824656682041388) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345474257) (lf 135803645329450) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445872513900345000124) (lf 7674737337554715590692) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414894044026257412) (lf 9298122867041077215256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15302459524) (lf 1080966177230372916) (lf 15302459524) (lf 15302459524)) (node (lf 1621353597059760168) (lf 6936714436824497684488) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3227913))) (node (node (node (lf 1351813) (lf 3342667) (lf 1351813) (lf 1351813)) (node (lf 130303739076749) (lf 9150620974244193681436) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1080987070233313366) (lf 14430134419) (lf 14430134419)) (node (lf 9372022478413690945710) (lf 9529802766) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14026907785) (lf 837753102903230488) (lf 14026907785) (lf 14026907785)) (node (lf 9076653869361316282518) (lf 9298023796645367906344) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218709) (lf 990890333842407438) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303956283577) (lf 12616957994) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6241361947) (lf 9150341748868272947224) (lf 6241361947) (lf 6241361947)) (node (lf 106115557073053) (lf 8265096202707324796972) (lf 106115557073053) (lf 106115557073053)) (node (lf 1053968771944571042) (lf 1112518864292118608) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 9445881521099734106334) (lf 1153035862406725674) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8412526037914533249156) (lf 7895918118056491204636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 9371972909123995729972) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803241) (lf 8707800026287440527368) (lf 136905372803241) (lf 136905372803241)) (lf 3195157))) (node (node (node (lf 13355901063) (lf 3162463) (lf 13355901063) (lf 13355901063)) (node (lf 131404458745999) (lf 8264952079822667284510) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108003719927611542) (lf 1117024664285020260) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007715) (lf 891790796242894862) (lf 1007715) (lf 1007715))) (node (node (lf 5704491033) (lf 1144009972192886830) (lf 5704491033) (lf 5704491033)) (node (lf 12953526425) (lf 1080981569588084776) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 12617932860) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980598971) (lf 140750105870396) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282651873420) (lf 7895990173451506008088) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523358271) (lf 9372080991117006307372) (lf 8523358271) (lf 8523358271)) (node (lf 16443580645) (lf 6936606350433440595976) (lf 16443580645) (lf 16443580645)) (node (lf 14167680482238421467200) (lf 8781695123058330501190) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 15503581351) (lf 6641602571436743295004) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 1008916280579457088) (lf 876635) (lf 876635)) (node (lf 16040960235) (lf 7674539165976971395084) (lf 16040960235) (lf 16040960235)) (lf 3195173)))) (node (node (node (node (lf 548871) (lf 3473717) (lf 548871) (lf 548871)) (node (lf 58827831877675) (lf 8264979100320919928860) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 9372081002112122585152) (lf 14027448519) (lf 14027448519)) (node (lf 1080994218402152620) (lf 990868890009813004) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 221195) (lf 3162479) (lf 221195) (lf 221195)) (node (lf 1532083) (lf 6641611585233067819048) (lf 1532083) (lf 1532083)) (node (lf 8255168603) (lf 1071955126732570632) (lf 8255168603) (lf 8255168603)) (node (lf 8121131061) (lf 8781650056275731136526) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 1144037459983581280) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 9297942734051098345516) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051153) (lf 15973376110) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719085) (lf 129757271130206) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2885984291) (lf 131954818351128) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744829) (lf 8486511175887282241582) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407143526567) (lf 90169080578056) (lf 131407143526567) (lf 131407143526567)) (lf 9482770506747171569856))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 4094009381) (lf 9371909845535072895004) (lf 4094009381) (lf 4094009381)) (node (lf 22549364817) (lf 136355549610104) (lf 22549364817) (lf 22549364817)) (node (lf 140203907735727) (lf 8191345237617185357836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9961593097067773902854) (lf 3375485) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515687) (lf 7084387486198430908456) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 1071955127001006092) (lf 68725718556701) (lf 68725718556701)) (node (lf 991351) (lf 936833390257455130) (lf 991351) (lf 991351))) (node (node (lf 102815008792731) (lf 6641539518842936737816) (lf 102815008792731) (lf 102815008792731)) (node (lf 95509714830349899919687724) (lf 1080969475228434476) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1153045214564942032) (lf 140749501890602) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2089087) (lf 9445669804630327558180) (lf 2089087) (lf 2089087))) (node (node (lf 125905692565667) (lf 1080987066072563736) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504854511682) (lf 8412580087702768582708) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608659657) (lf 9445471630853560107016) (lf 128108608659657) (lf 128108608659657)) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3260753) (lf 2617319431) (lf 2617319431)) (node (lf 129753983254668) (lf 9298275991627431346204) (lf 129753983254668) (lf 129753983254668)) (node (lf 761941) (lf 1144046261109768278) (lf 761941) (lf 761941)) (node (lf 141303419363561) (lf 120955809267726) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13959807112) (lf 109961632899100) (lf 13959807112) (lf 13959807112)) (node (lf 3825639449) (lf 1026930677478359080) (lf 3825639449) (lf 3825639449)) (node (lf 1008927827197329564) (lf 1112518859862933518) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153058410315284664) (lf 14898937898) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4093878285) (lf 7084324427007554584600) (lf 4093878285) (lf 4093878285)) (node (lf 139100905971885) (lf 9371909854331165917228) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930430971941) (lf 1071977669606621276) (lf 59930430971941) (lf 59930430971941)) (node (lf 2105473) (lf 1071986461069115434) (lf 2105473) (lf 2105473))) (node (node (lf 2751782947) (lf 6420223628153316507676) (lf 2751782947) (lf 2751782947)) (node (lf 128106595147913) (lf 1080969476167958586) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063144) (lf 9445723832432693313544) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326229))) (node (node (node (lf 22541666164743) (lf 3391845) (lf 22541666164743) (lf 22541666164743)) (node (lf 130854635823246) (lf 9150548917749667250206) (lf 130854635823246) (lf 130854635823246)) (node (lf 8120885333) (lf 1144052859924365436) (lf 8120885333) (lf 8120885333)) (node (lf 2007267) (lf 1062927584633110542) (lf 2007267) (lf 2007267))) (node (node (lf 10182981046451145162756) (lf 1008911878976176192) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 16711622809) (lf 1080987067146305576) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 13288529990) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846250171) (lf 127556637229126) (lf 16846250171) (lf 16846250171))) (node (node (lf 52228882915343) (lf 9297942723055982067736) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 9150395804158429397038) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 78074452492296) (lf 15906676901) (lf 15906676901)) (node (lf 141304359002353) (lf 8191345275000580702288) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 2751766537) (lf 7822194192156302082076) (lf 2751766537) (lf 2751766537)) (node (lf 1695883) (lf 1080980471687053376) (lf 1695883) (lf 1695883)) (node (lf 16846282987) (lf 103363488743436) (lf 16846282987) (lf 16846282987)) (lf 3457321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 9297996768450533867548) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 1035945575461994582) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 7305757406889440149516) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 3309935) (lf 1269899) (lf 1269899)) (node (lf 4094074917) (lf 8412499016312405999656) (lf 4094074917) (lf 4094074917)) (node (lf 16846135515) (lf 16577036300) (lf 16846135515) (lf 16846135515)) (node (lf 7852564533) (lf 90170288537626) (lf 7852564533) (lf 7852564533))) (node (node (lf 12349284502) (lf 1144050654123114616) (lf 12349284502) (lf 12349284502)) (node (lf 33539064438813) (lf 900818893063749676) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329681) (lf 891811143516471332) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224653501) (lf 130857453863016) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15235080355) (lf 8265096191712208519192) (lf 15235080355) (lf 15235080355)) (node (lf 140750441922744) (lf 9298194936729743179822) (lf 140750441922744) (lf 140750441922744)) (node (lf 9076843046387410583718) (lf 114358336749576) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162371))) (node (node (node (lf 106501) (lf 3260743) (lf 106501) (lf 106501)) (node (lf 7315365933) (lf 9150593952646429409308) (lf 7315365933) (lf 7315365933)) (node (lf 15101206729) (lf 8265105231896812109908) (lf 15101206729) (lf 15101206729)) (node (lf 140203773485231) (lf 8781650055176219508748) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671480967) (lf 3359103) (lf 10671480967) (lf 10671480967)) (node (lf 1466535) (lf 1080966176425066536) (lf 1466535) (lf 1466535)) (node (lf 12839492372788973043740) (lf 806234502782550030) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2040055) (lf 108862657576996) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 9150296712871999160344) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557187741) (lf 963880282963492908) (lf 106115557187741) (lf 106115557187741)) (node (lf 7181492323) (lf 1112503470458011718) (lf 7181492323) (lf 7181492323)) (node (lf 141304358985967) (lf 1062952873400696874) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 125905692598437) (lf 1080989265095852056) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 131954818580532) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404841) (lf 999873890375516168) (lf 132506789404841) (lf 132506789404841)) (lf 3293453))) (node (node (node (lf 4764852231) (lf 3227993) (lf 4764852231) (lf 4764852231)) (node (lf 3154468903) (lf 8264898036627138740254) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 9150621011627589025888) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 130851414065166) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 221203) (lf 109962438205480) (lf 221203) (lf 221203)) (node (lf 3825541145) (lf 1135017068535447592) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 16577151002) (lf 1826911) (lf 1826911)) (node (lf 8523849851) (lf 17180917802) (lf 8523849851) (lf 8523849851))) (node (node (lf 10478164998020038606860) (lf 8264916047727113371672) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9298023808194401697964) (lf 8486529189186280128556) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15638241507) (lf 1153049059969204328) (lf 15638241507) (lf 15638241507)) (node (lf 70927023808609) (lf 8560226107782356140102) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6912598055) (lf 900812294920142876) (lf 6912598055) (lf 6912598055)) (node (lf 128107132035209) (lf 1135017069743407162) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052578913616040) (lf 78074720927756) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3277083))) (node (node (node (lf 9740061028098481635332) (lf 3539303) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362461225) (lf 9150611968144450551838) (lf 4362461225) (lf 4362461225)) (node (lf 8120885273) (lf 9127223304) (lf 8120885273) (lf 8120885273)) (node (lf 2023651) (lf 8707754993589701623822) (lf 2023651) (lf 2023651))) (node (node (lf 2080579607) (lf 1144019867797536832) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550665770) (lf 1080989266169593896) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245099679) (lf 13959618640) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889492573) (lf 120960238452816) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 87421577519247) (lf 900822190256504856) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575583) (lf 9297996778346138517550) (lf 12953575583) (lf 12953575583)) (node (lf 61029942616135) (lf 7674485120582419595272) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969537) (lf 8781650092559614853200) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 89464347826474012186542088) (lf 9150359765465805717532) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 128657491869834) (lf 1080987068756918336) (lf 128657491869834) (lf 128657491869834)) (node (lf 1639370194860933164) (lf 122055186694156) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 4094009387) (lf 9298023790048298139676) (lf 4094009387) (lf 4094009387)) (node (lf 14966972559) (lf 1117015866312949856) (lf 14966972559) (lf 14966972559)) (node (lf 13503584176538449985582) (lf 8707754992490189996044) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1206988891270258698) (lf 3252619) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 134702859460773) (lf 9371729708147047514152) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070875) (lf 891811141905858572) (lf 14967070875) (lf 14967070875)) (node (lf 16712114357) (lf 114359544709146) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 6862891440528599253016) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 9297969755648862617644) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838161) (lf 1153019921904435236) (lf 8657838161) (lf 8657838161)) (node (lf 139104664395965) (lf 140753461313646) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88253503491431971867082756) (lf 9371900836136794882072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295834757) (lf 7084387492795500675124) (lf 14295834757) (lf 14295834757)) (node (lf 57731273498665) (lf 129751499767816) (lf 57731273498665) (lf 57731273498665)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 1080989265364287516) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 8117261024846317568014) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7600842271574514024582) (lf 3539327) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 2023615) (lf 7896071247040891846696) (lf 2023615) (lf 2023615)) (node (lf 123709890977949) (lf 891811142040076302) (lf 123709890977949) (lf 123709890977949)) (node (lf 2039929) (lf 127554355527716) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 7822176175558769311768) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100906021037) (lf 1117002670294368300) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789603) (lf 1153030368271532102) (lf 15369789603) (lf 15369789603)) (node (lf 141304358887615) (lf 990906273405468714) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125906229436549) (lf 9298275989428408090648) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035941177416278150) (lf 1080987067951611956) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132506789388457) (lf 8560136001704948105224) (lf 132506789388457) (lf 132506789388457)) (lf 3244303))) (node (node (node (lf 13355786375) (lf 3244381) (lf 13355786375) (lf 13355786375)) (node (lf 7449468943) (lf 8264916051025648255006) (lf 7449468943) (lf 7449468943)) (node (lf 122609976631447) (lf 9298276029010826690656) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367919587536) (lf 8117306060842591354894) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161240211) (lf 131952938418187) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 9150539916047970631720) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701855) (lf 1466410) (lf 69825498701855) (lf 69825498701855)) (node (lf 8255266875) (lf 122058407919676) (lf 8255266875) (lf 8255266875))) (node (node (lf 121508719730829) (lf 9297933715856727310360) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808193998979228) (lf 1135039059036438572) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15369789605) (lf 1153051258992459884) (lf 15369789605) (lf 15369789605)) (node (lf 70926889590849) (lf 8560289158177139441734) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15503532199) (lf 8486258964412544385052) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 9150593969139103825978) (lf 876623) (lf 876623)) (node (lf 7315742763) (lf 7674485122781442850828) (lf 7315742763) (lf 7315742763)) (lf 3408159))) (node (node (node (lf 13490004103) (lf 3342697) (lf 13490004103) (lf 13490004103)) (node (lf 167130062766124) (lf 6862963506918730334248) (lf 167130062766124) (lf 167130062766124)) (node (lf 8120967193) (lf 806234502379896840) (lf 8120967193) (lf 8120967193)) (node (lf 2056371) (lf 8191291195521168441358) (lf 2056371) (lf 2056371))) (node (node (lf 10268893319) (lf 16107765899) (lf 10268893319) (lf 10268893319)) (node (lf 855787295844221082) (lf 9298275998224501112872) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194702) (lf 14899634270) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672658419772) (lf 130855843250256) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606218043535) (lf 1080966175351324696) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 9298023799943902789678) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798886) (lf 9445372551661757775880) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224686305) (lf 9445795929609149972560) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 128104447385737) (lf 7084360458003596869660) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449747535) (lf 1080990367291850816) (lf 7449747535) (lf 7449747535)) (node (lf 132507057873125) (lf 140746884644876) (lf 132507057873125) (lf 132507057873125)) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p33953 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7484390b901ae04aa85cc2f51d9142de21180d0a16b0ffc779509f8802392c84f8ed8a1671af423350a791123f4c25a509f87fe429c84f83fd07f23bd484d8eed1de61cf44418885111222ac45688950fe6212c43090b30a0a142c21750b387f20ff477683ff1de61cf48558eeb19e202541ee83f1093e3a740a684b7089a42cc05f86430c8e0064031864f20220eaa859c3e107be095476490b185ea085a857c0bf215b016406850a989261cf485450ab892642a62918504a14f3cec7a982231e653cee11b821f1e75429628e842ea1471a8c39250a1808a15a41d3509f87be3bc42fc8885115a212c84ec51f085d426e1ef8ef11db208dc2fc50998062027284bc42f212b0a0c849c80710a1424635e86b90a11423e35e86b909fd423615b86830b290a5614a81c6a117147c7ae5089806201d2843c17b1d391f5e44a87d6a10b393c0bd8ea0a10714646fa471380820222383c7070e261a1a840c05f07920efa83fc2690c8d3f7e0f88fdea0fb41cc04e507b8dfa09040aa90798bf241de7ce809e90c7141c431507585260a4401650739f3a17e2838c1f515a541be28c8f029fbb00c40fa8fdca0db161c1e383bea0d71bd42fc50698f2a18bc3c7480790d2201a7c2c85310ca109c1ee84b29edf3dbc7b9cf730a2614647c24f739ede3dcc2868f789edf145428f851b1edd419e013801d01513e260ea8f88a0cb00dc0508f9d0bed141e434888a85d7011c1d4411b85d6046a281c50707d6140a831c3ed07e21402830c62d0c4a0fda82fc10508c9403e35c837f201d1d2e35c874aa0bb0bb4103489b9136244248ac18f1f8123ce3dd88ab0f4506264798189122a242a82dc09d20b31ec445687a500e5211e42383e8a0af109c82ac7b9104e214a367c6b70d9d414e44f87a68da71adc17485c50da5414635b86d2a08f0b9c823504b87e60fbc282904b09fd413e3de904d915a22127dcc6b71f7103f607e9045022d407e0498095203d412e04b809506ee04240c1504986f21de41cb5047872e0af408b42f9850e0be2822c097012a22e615882ad030522de45c88b6a087024c04a80cc91e706244795041892205bc092503f857a0e5a81ec0d7024940ee09290399f461eba81bc109206b10fc2335033906a227c3df503190ce22ac424502f870209a2816c097012a024c6fb8de302de375a815c14b1b0140a60ef8596a04f1554343500d8d6e4032477c28706d6048435782db01ee23ba812c6a10c0a1c8a80ac377072d3fae33e8726920f0e0c32048f1920e24443b188f0922f024c80a48119022245a47bc6a5054923be0b882a91fd61f82408c8ef11ed1e7e3cf8810a0471ae43708746a043025404980c8a03f10ec066501d8992058a489c28d068a0b7435282a29137244c3af88f08fdf226c3f7490f851e1bb418248f791ee1d8c487501b8d421c9a153c28d054d23be3ab875911dd406621c8664a02f1b8439250158c120942486c607038d23d640688a283130624486875f11dd06263ae876311e906160c282bd0311404e0a38de2913b1a943934875913621d23d0c6b70d3e0b8c366466b8f42227433550118a76165a406c8b31019403e376874a90271e8440982a890e322e4438500d8d321b32805c6a90549043608682c6a0130a3c35c86ed0d0d0a8614682a0854b0a3415242f7850e0bda48ac761122909be370874884db09b415d826ea00f257423c89528f9722543e5472d893204e2394c72d0cda1ca2802c9d515460c4c5575003851e1b9c18150018d7a040421f846492eb261c4ba831f12513ffe35b869b13353ff633d857285ff0a3c17f4ff98d6e3fe27d6c6a30e552afe1548fad1051268635b89a0957b1aec0f185430b290e665628abf08de2af208ec66d0cfa115208ac11d056204521cac399055a0e527fdcac915821d5c5624ff985da1a743684ff7980a31ac3aa8c6c9feb2cb43ac8b549fe70bac103487d8b4e1e763ce887c9fe30aec1c94fef85d21b4a7f6c045074d1ff63fe8feb914a20527f4c6b705da1b4a48bc91712161d6c479420984120af43a64879910a22b443c4fe78d7a18941fb844509ea1bac23282bd0e95269639e85250c860fc427f42098d72119433e8746840b0814157820893370bb43684997932e266c4d2846d13613f9617786d293430bbc3684997935226842378996935311cc23c8994933f27044d4846f133d3f8e0f3853b0b293f8634d86ca9fbf00e41188fdd813a3f6e13e8fd98f6222b44004215812208527ebc8ab0fe53f563da8fd3912a21827e8c5e71fa2007c0cc85970ade18f41d5860d0dd61a8c22086869fa3078c0f086409f9f00d40f980748ff31e743fc4fcd8bce0fda3f5c8690fd53f2e24d86869f9319342f3860e8feb22b43fa4fc784be02c27e2c0b11f3f3e7c3fa4fc3893e0fda7e0c0391f360276045809c9f7f195c3074fbd80a201d27ddc5e104ba08527dcc6990d9d02c604680b09f6f0b9c1cb4831915620c27dac7e71f6722b43d24fb18bbe17da7d7c2a910163eb645c88129f571fcc45587ae9f53015c0584fa7812202c41ef82149f4b22ac3dd4fa391561f427d0c7d31f3f22b43de4f9d911621a43db4f9b83463e663d987e9913e1fa27cbc54f0bed3e5621080be837306ac0dc802c9f27079c2cc4f9198d23e3e2cf8afa9f1b077c2ca4f8b820211927c4c5350afd) (ReplayFast.packedGroup 6 0x165e35d85969f271aec7c945998d7616622c9c6bb0b253e3635d8f8c8b2b1aec2ca4199852206627c5c6bd1f15118e35e846288d71af423544658d7a1192234c6bd08d119e633c908c8b87170c7ff503b8116050c06b903b0141440e0238453220315c41d550ff88320fda873c49721cd43f622c83e9076220fc4568832912f21a444b50fb8aae159c34350f987b20e9a87bc08b0bbe08b483250f58e62187a879c05b00ba0b1a878c5db0c3d43be2a485fc8b4b15dc2d250eb806643aa3d6c8270f5943b63608c1e8f731ee44138853085143ae089807283971a8439241c380a2422200fc1cb003e070a874c4410949439e24a8686a1cb003403841499be6052474f50e38ff21f6240cc2a9105e20623e9c8ad0fa5438677b814d1d3d437e1728390a1bb09440e550db9bde436676e814b1d35286611c8a18a18307d403c50a78f4a1ec645687b09fb306dc1024f3780663ef271fc23904423cda662c047074d2c0e01884669433088c70448c182a6051471f488b8926133a442c6eb0e9521ae37e85f890c32bfc57987571605215622780ee904b0ab413548099fb209fa39fc73f04ce190a3fec7fd02aa05346f147fd9bea052475045cf87be0f7437e85ce8fe70bd476947e380da03223e8c2af04d51da641388088ecf10fc34345cfa14e17e2233c1f51f790cbe23383fb1db6119c1fd8efd046e0cbc23383fb07be3bdc37e85f911122254430846707f60cbc77b815308ce0fec1978ef707ba41da1b4c86b0fc50cbe1b487fd0a621ff42338369065e1d9a1f0c47714310cbe285840707f60fe41f083df07ba3bf47808e4d046e1be41c585f91106221444488ab115a22543e887f310aa230441287690e5e173c198832f111605b40bd8e9f0256004410c8eca9117124c284845701d6039424145cf8926024c1798ecb05ea3a7c0bd85ce8ffb119c1b4840307f6148c77c4767a182148c445436988ce101c1fd87fd06d239322e7c15b02750da620183fb1df20fec77e823711160e5420283fb07f20f7c7808eff0df20e2c2fc8883110a222445588ad112a1f4440088c1104a173c0b6817b1d3e0fec67b828304fe05141b445cf8926024c06085051b2e1cbc3b386bf0926141414181eb03ea3bec1fb90610c66301c2e786a1202d222e1fd888a86d30744202840707c20f741988333050e0b341b4812505ea0364131488b87be3bf47808df3046e1be42fc888b10d21edc0a783e1013d1ff623383fb198a3bf2131c2a90ffa098a662c467080e0fec6628e4d08060fec77c83df046e17e444188ab0fa210141fd83f91dfe42a40b6817b1d3e051481e50c187f6100c77c50b58a9217da662c6f508ce1014203840307f60fe485a8cc51cfe3a1424990c0a16b119c37a840508060fec77c83f9216a3bfa86bc44f0965435625990d190ba212a864c885115a212a85ad0a902fe4322233c4671db13d8607787c78f4a1eee45687c68f4f227c3d3807889b30f4486144678f7642d423384d91dda102c7254cc1857a0e4226cc4d90186330226cc46719821eec26c8f610df243442938e7b08163d927b0ce7708163d82868c6f921aa0fe486b840b21a239ea86bd0d507f23d94868c65321a1435686a840b081239e286ace73081a3d8a26cc4d91de128b62298451218d136666087bb0df213642938ef489b31eec37c846719821bd404a8eed1be23bd467884091de6194c86a8499092a3a740a490d7098628d426c84631459435e0b084d4a1ab0fe46788ced21a71334229909b88a2432a233ccc10f76119c77885210dea124c26686f9213540de35e9036a137124c29083f91dea392c678840d21363bca868c43d07a60322867c7910f160ba41c850cd8ca210f23e4c89f0f91119e66080c308cd43160ed826aa10f07d43a0c11300f300cc03c44679de21eec37a8cc10a42124c26890870f761be466085210dea124c23384cc86030a3c180446787f214842498501087e141484880951dea42a43a084670582018413580bea187196c21e4cc199823ba284dd0a90e7a426a660c7bb198242d677886fd1dd533061fe8eed07fe10043dd86f507f2124c85a8e77198239e437c90c2a16b0ffc3dd86f5216a05fc86283f91de6432477a50cba18e0fda864c4930a461cf426684ff206b1af481a50c78bde17b434350b58f7642d4862c6f91de142d61fc90b521523bd2857c095215d430e73d8523218342a439e84cd213740dc27f508782f6058283cc3ff07fa3d8a3ddc7bb1db1405e24990a9202e14127d9cfb311093d4e3a285049e77194c70fc73d0c851b9e37383008f773cec70f8f53210e3ba4725909b018e220c4428d95115622b43dd87f3100241e413f90b184b63b2283cc04b08163bb42068ef307163bd439e85251d92102c77683f907c2096c85880ad1d3a05b424f8504957341e42fc4823915a208a556cab906122ab285fc2e7072142c61f083df216141e67eb8882a0ef113c25b4e1fa0ee387a7a9cf53210e030c7744f539ea63b6483bc14f1be13d4e1f083df1c3e3d4c70b823920f1387e70f9076a17b22544124e1f846e08d470f507787c2426c83b8df0a177209c3dc5087a10e10047255087a10e3b6281ec3e107ba40f2843c3fd210e3bb285cc80104fd427e3f988ab0ffd2176456885ca10f427c843909a964b029c5925087910622ac3e8816d07c2)) (q (ReplayFast.packedGroup 6 0x20de42c8836a46b015c88f883b0f864102919c43f08a948c625184a1245f156c2b5868690ab035c42a522da09a488a915d1371f3e3ea2914c569038d489e0f18543033148960848468a447176c2fb52218d4215ca90fc409102948762258686a4371f3c432521984ca099c16352178f5e20c43db87f9223e003444a521582fe06041635213888e42ca908c16d0a1145ae8b591cca41f0fdc09e86ef0601483624984cc88bf117c225520b88ba112a904c1b10059481e1568186a40b064c16352038bc20852900c06100c60b1a8ffc0470946128489683aaa23f101488f51fda39a0fda8fdc025038d47e68639150a3ef142428091f58e7a14ca8f9cf9f016547c603482c6a3df035c07751ed815603328f5c5e722a3025c8a851e989a604f48f3c37d0dcd47960f98fbc9fa310647e851e38ac63fb28f0c25b031e3e9a071c18f043a067c071879aa3bf091c02180a8a3bb179c87f51db813647663e587b4a3af08c404e51b98d3e46e28eac16f1349474e2b1905ea39f11648e74c1788b215dc60b51d1881605bc05951cf880a15dc1d751cd8bd617a434351cb8d520a9a8e4c3b304aa471e2ba8640a38b1bd425851c3844e44da8e0c459076144de2f0818f226d46fe3608515189146f687386870bd60fda8d7c095084219242f38565235d46ee2f0883ca223179c20c86492221466e205919aa3730b8c36751b7805607128dac56f198946ce11881ef233a070a8d8c3b320663ea28d7c559234d46b62ad856b073a439c26991ab8c020fda8d4c4a10d0d469e30691a58e36439c1fb51a386f61b9a8d0d19d1605457e0a1915ea33f014482cc03102a2044c82c809aa33b429c84c519b82de02ba8ccc7b10141465e00683b2a32b1c543064f9b9f3602827c4c7b70f5e1fe47d28f88a32700340585191879215bc82f518f8072063c0508fab112946368bf87bd0f62027a8c3c797230d462e0f7811300ed45768ae80b0a3130b7c35582a2a30f1ebc0505185808e15bc1d551838f5e3e948bf50278ac2409a8c0c53b0b2945fe12d8fa8a2fb10341309108855321d4154517b80c20b1a8bcc7b322ef414c3a05175887e119289cc40d227145ce2f386490c1d454e2439152a2e342ec04d516f8ad6184c35183aaa2db1a8c393516b88a20eaa8b4c8310f45459e2b7861309960eaa8b2c44301c1458e39e84fea2c3035c0a38124820f040c083802ca2bf035c092515d9f3e08528adc7e70345456637b85fca2af063c10a51558b0e0eea8a9c50d0965454620e8fc2a29f1e5c3d18074a29b0e948a5c6a70ae5452601d81a901e6451e2a4844d0755451602f802ca2871bdc2fc51418a92068a89fc25b227e1ef4058513f8fea02342ef825b107a005410a506d84b63f14836513ba276085289ec7cf111944ee3fd8846a273012c7e34559832a156289bc261042944ae16a912aa26b0e3440d882aa2671ebc04f5131832600b240fc81f117d44be1f384b4a25b157c2b88686a2572afc1c65129912e1872893c151013d44963cc88bca247122c890c0d70251447e2bb83b2a23b0ecc30e911b912e20e288cc04b00e5445e40f82f6a22b00c404d511388b23e3a888c5870c81443e11c9098a21b08e4854510b88320ef22acc5590b06151a884c04b0161441e20d8065017d44163d890a9806e027283cc09d000202c2836c5df04b6085a832c6ed06fe0c02820c25f1f5140ee0b788ab001602ba80bc5db04be187a7f3c11312ad3f462c383be9f7701944174f8f80ae0ec27c4c0b1001a08527a9c3eb1fa13cee20e9016943318b47f349a9811641924d2c037207523161fd8428918708dc50c48b3883a269239fc4210e7d22c620e8f3a915b10747a948ab811e4102452c6b31f11082635c8208913f11fc4d442138122084a10cc0910431160635985808afb1acc2be457f8d6615fa10bc091042d22560488fba8d871abc36147358d621cd2399c6b10e6504ae047812a8253023c0944127811e049a1d7c39b075d0ece1cd83b2911f16747c74125811e0492059c08d01650a661428298815b023405640b5811a02d2057c08d015d0ec61cd83b08137022c04d409f8116027a050c08b01411b9e14786e691030fec83c482f883241b2413c41d2151207e417881e8fe320bc3f847e5905e1f923ccc8a50f311fee41387fa8fdb209c3f647db904e1f6a3e7c8270f9d1f0e41387c2907b22b441e4017915a005a3f3c8ad0fcd21ee45988b090df22cc437481b9166206a3eec8b30fb921a643488c490cf22544614859912a21623cdc89f0f35215e44f887a908b227c42b4835913e20d240ac8ab10291e5e4558796908722ac44748419156219a2f2c8810bc90fa642183e8907f21041f4483d907e0fa240bc84507d1205641e83e88553205c1544799902a0aa200bc799002d1e6e3cd80168f2f1e5c00b508d812e02540c24fa9880e02347d4505f80820e9a369c7850da540a635d9028a023111c82f426f8d7209ba7ffc6bb20211cb604b872c9fcb1adc7f24fe18d6e3f827f7c6b71fdd266e35b899a9fc71aec7f1413b812e04ea09bc097026d04f604b813c827f025c09f4f95812a3e5205fc095017d1d1e35c8746860b0a3c1824303851e0c0a3a4c6b90e9104e604b81388153024c05446d18d6e1b42366c6b70d991b2e35b86ca8e9b1ae43a640e185260382151c28d0545) (ReplayFast.packedGroup 6 0xf949d082f527471f643fc8218a7430bd40a68128a73f01947e8539d83f2064c0e0539b829604929ccc4b51faa027a9cbc25b01614e562b6855d0d0d10b6287842ca72701041d44287850e0dac40c539183aa160629a8580a71f0ffc215538d812e128c1fb4f8f880e3e3a9c5c56d0aba439a9c4c22101394e1e2f392d7110a0fda45ec8bd0e6947262b2824722e5205e02b8fa51062472405847d7838a007c0ca829f0d0d0fa604785df04560bd41f488170fae1fe4094801125fd4e162ff860315114e0e11185df085643242fb538187aa417a988c3c507453e3e4188fa500ae3e3c057845726214dfe02883b2a6fb156c2b590e709992b463748ad0a6f710fc9bcc10908c94dde1e283a4a2e345c4432537581be112a9b9c5250cb210f29b8c6a308a94dbe38b8614a517124c291928aa3e3019c8f84ff3a6de0b047f952bb82b64aea9b7c08302354db60bd813ea6d7045444f5369810a04529b3c6c115154d9602283aaa6c70144039404f809e204a5a3cb5308fa2d1a9b0c0a704a1098e0278262a4231cbc908535fa51e01e29aec06508360ef28aac41922a910c61de8431082e14c29adc06d022947ee00c91faa6b3012c82dc03120b54d5e1d9928908514d5601581c6a6a701041d55351880e3e3a9a7c401084d1e9e3d387b2a69b053c11d80a0a697131c9a4c6a30e454d1e0af80a8a4d742cc93584649627119444f49eb83260fcc01f805d00590ca68968323808e0eaa18bc32306520c5c5cf49e796262c544f3830913d52c56589830d06262c52996c0d7006e4cb40944b298b0e1904134806508ca0f0a589c9e916260c7c5904b1fa68e2ccc58f830916514d1e9a38b21062a2c529a3c30f06422c4a9a2c237044608cc7905259812249629a1c3f301ff03fc07d802ca6831004058533f996e012c63f533d83e22bda99dc849085140ee7d18fa5081640ea99cc64b25b94cde0f8827ca66b1554873533380ae4b7a998c10500594cbe2c683c2a65b1f5c3da80a0a6571aec35c8646a6531aac15240ad809602b260dc6d725c61c044c8c87b1175262e4c58c1b131a11cc4c84c1b88ee11d460f498b982a262c23f8c1a97af0aac36840b580ae101c05a432d865a0c4c5eb53278a2610b61fe842ca64b1004214532387e2192c306523b8d1e48ea522c5a114894c861f883eb263f1aec35c863ca63b012c03a531b80ce0efa624c04b25bd30fe1f982b9187301ac83a4c3784fe0cbc4039280932f09fc93b8fa8913f265c44f8c3708ea11c461f4c37987211ec624489f88fa227c23b8c36a1e743cc0444c2795a6309c2d18c2ea633104c329843ca62f113c98753158bb60ffc40a5297a52e10aa989c2390bf14c460b68500a61f054497c8fd509654c364258428a61712cc984cfd3109e10aa983c48707fa20f2925c09124954c1602b83b2a60714642135073a0e602828b0c48b22c14c062279152a5ff177c10c52fd8472027297dc42710961ec497cc03702a2026a1d8c05107614bde2e5899aa5eb079c2ca52f3893e04ea978c02d20ea078416352ef8dc61b941fb52ed803200940e452eb84ba085a974c3cf00be3f42973c5c31ff20ea293ec0390a9e49f2972c6dd05f14b8e36b8732985b3c5478c86f71e0930a6314874c984b0d941c64ad1a0c21d22567cc2515aa2b442ce8ace984b30a42d185a1184930a6616859f185140c61fe842520621392970c84d08514b7e2008429253202c296ec5e70c214b6e370874aa5b3195c21e52d789264b5620e83f6a1f3011c87c52d3807208fc04e52d187be17da967c3ff08514a4e1cd9292a59b15dc965c5a725931e7441c52c78a3a1092962c6f509994abe24292aea587205444185f8a5830fb483184ff070a1d22407c5e70c191fbe3f7880ea3d347a409c52bf89264a1a95ec3f10c1d4aee24c84cea5730fc426752b78a46458a95ad0bb1f094ace17992b1893204f2957c6f509a14ab682990eaa55701448755163883a458a954cfd30961461e0458227031e461a953c56322e545ae023910322d50a560238569075503c614a80f0a5371ec494d884b084d4a962f585e92547114c950c4510d0d4a6e02887af0f6620c4829929aa53f063c00b529d822603ba94dc07308ea0ec294cc7c310a54a5e40a8848a52b08a42ef854f0bee068c3f6c7ed11194a4e88f85db107d4a464248424a51f1eb4429528d844e2452945c715099943e62b790f88347063c0d15289906a2132943c41f0a014a162fb90c911894a0e82685f6a5032144214527f806249f62fb8f9d013941564629055013949ee2149279a20a212a93bcfa50ffd49d629f853b005a0f041df8417202149ce29184d0a4e3096c7d28fd71f8e49be0069242a4db105c800526b882e0efa934c49f0315499e111840720d949962f38642a25344a440b5263834649860068074a4bf0f647f6525d9f6a068a8ddc4052375496e24e849b245d49662ef82230bee495e2838816a4ab206445452538a7e49460f08198a49f177c40a524d80ae101c057483f906a20fa925c5df1079474e1ea91d2a493008c09e52478832432a922c25f0165490e2ef82230429490612d923f8bbe08528f3c13d23ce04e291ec01104293f1e2068fc6a4770b443615239858209aa376c6ed01dd48de26884cf0d461b8c34346ed801601ca1bfc6ed06fe1d2242cc87b0dfd))) (q (q (ReplayFast.packedGroup 6 0x49ce2499272a9d702ec31f54e9846e1bf4a42c5db0bf1229e29184cc90eb21d44534871811e5212436c87110d90d361a681c6a9cf030471554e589164c52a71c469113d48e615e9238a9c33f5c92154df8e7a148c3c954dd855e2092a6dc32111e9036e06d802ca9b30a3414881c6a9af15dca5354d58852424c13e54d3852e2c5aa68c2bb030d07ee0fd81f9058d533e2a48fb0a99b09e413a8a94a997177c1149156a98f214444b94c687d3122c0a683e8a99314ac60e54c79c26529e2f094a6a98b00ac0e054c3810a268aa60c18104ce441aa4bc41b292d52fe2838fb0a97b08dc43554bba02200b27d8c2231f614b0e2ed92c2a973004407954b78046056c05b872ca96b099c0c08f94a7e3176c4258891271e4fc430f54b381b604fa9f8c72f27e152c60ad849909a552be8268800a95b056c24c813aa907023ca4154ab818237caa54d23707ed529e12e861ca94b0ddc1c854a3812a016401f9074a943050c0a88ea0a41306fc90451b7803a46da86cc28d052207223fec0990ffa4362a4fc1551ded52760bd8f952937008c09f549987e21842a4bc6bb0d7a01941e1549582a2053c76e4f8387fe0ff47c154938a1e14746e854919b4614746cc548f87fe0fec779548d8a2e3c42a45c50f0a3a3c4aa44c1511e09521e35d83c2a407063c901548587fa520e2488814a43f121c2f0921ea903014488f547f85260a3c09e547d82963a5aa3dc7b9013946a625191a8a8f30fc43095477909610b2a3ac6a50545214e3fd8852a8e7107c05f54718536007aa37c3ed0c250a8635482a0a8db1af408482c6a8d70d5c097835ea8d31c5c96d5275868a007a8f9c843109143d620490f48cef19dc93a51878072461a836c22320d9478610e91e0a0f3100483c50e384c247ca81cc21f21c52c560a59038862f0c5c58a51d589224752996c143265949f611f927ca4cf015c93351bb812246ea8c7c221231d41ee045907a91eb0b4447a53a189164e821f1c01507c5444e2039112987f0adc61f48b38ca622ca9cec03f273950561b39414a60b101c982540d86da50329c8c59f27214dce2089372a65f106499752e586da4b92891c147224522962cf88a4a8cf107c0c08383017d4ca602283a485c30b8499445598bda1562808c6bd202151961f68610a8c7126487f54618dea134aa2fc72128a1139e24384e6a8bb1e6c3df4907920e18f2a2dc53b0b623e32a2cc56905d5515e02280a8a8ab0f2482f545387a6417aa28c49902ba134aa27d0bb25f129ae22c8a6aa89b1004981526f881e0ef2457c41707ed20a64248fa510961fd412d926f272d1fde3f487f6809f013c414838c897b12f41fb466b8cd622bc38050cd882643327c2c2470c251f3e7c287ad0f9e1bb2a1dc0352875512e34e86caa893205c3d1544784ba068c13e87e91005511622884bb2195510e2a48cc4a8830f44a1fc56919892c0e0188b03214e4bf2a1ec39b090e100c40a543b83e64a52a1cc051238150de1e892d8a55b4ab43d9543587a2158c1d3543389660ff49845431885e4a3e9478740a56b146497c8151089e4ad2a17c04107920e92a16c1f3006a4ea2a15c1ef043a012c01a91e100e950a612d840108524b7c425800d0fea490aa13c40b015d47863d18fa50f4a1fd48f04fa784b63e9aa10c04b27a23f1a40fc43f08c51b7619f91a28c8b0db436e82f7103e1cca31fc64507da18fa47ad42111ea48ea898c0692261470620191c0a84b040408b463b8c6e18ec1fb50db8ffa436a80ec097012640724c8c2d90d851bfe4c886fea8471a7497b54218d1e0a62a0fc6a5054150767238e4905ea38eaa0dc2291bf5506634c86caa82f1a5438054158eaa1cd636b8734a8270d641bdc37b060950461bd8642a81f3f5c7d1821704260f9c0088128a7771c0443d88a2a3e710348f99136a73710349dd4f999f32069a81cc48b273640e404f540d8dba1cd2a05c34304a150261a68250a33300c48cc540787963f42a00c69f2801015602980550f31501624593a100164e5aa01c0d701e5500617186d0902f101c40b50bda17a1ed29ffd05300e14ff63908610a7f708b4050518d844246329fcc2bd08c9438e24582f52742438c97553f7868e0e529fac85d096949de93b827ea7e7212c46253f18a1614129f7c27d05a609fa9f6c15f27914fae0ad80a8a7d30ffc9f3c05704be02c49f2cfa527c7212446253e1831e22528ebc03923ad4f7e03680d0a113100402581f521111c7e38f8686a7b3124c20893d8a7bb07bc1188282824b4be43d99053210d036606c80f70249013e026804ea7b7019401641fd853607f40e053d98a4214129ebc14f01414f5689c825f27994f4e7d2933aa7a34ab43df53cf84b64e5c9e6d27704f94f2602193c8a797096c13e53c9848602a2198c38b06614bae2f092eaa74f01449d388c4a78f01b49e2c09901a1038e04880e2a787066401653bba77602c29e0c057223d4efe087844f0905434686884b4a77b044c49e53bb8f82225c30f53b9804a2af41df51e5806a47929dbc40526fd4ed602b911f10761f0c20680b0a767187444cc7fb11314ec620783cd275f017c1df45938a76164a9d6c22723863eac89353ab80664ea6200804b08524e9e9478074a11310a49479088a2d301447de9169223d4e967ed809e86631bec19843e5891626921f1c3e30026) (ReplayFast.packedGroup 6 0x1fc06650ada15a3e52af3c5630c195796147828d143e27faaf1c4c50262059aaeeccd104b634b2aedc04b272d57669e9917ea50b0a3c1498137016e41d25d3c22f043a348203fc2b705560a4414695d5008a2e9c03f8243039207042b4807d040d49a60ac9268a5033e7ca65514fa97e4a0203fd5d5250a0164a3f8ba7229e092403f8cdf1a1633b4659917f297e1f02942c4232baa336c63c81ef006a4e9c942514f88462e9caea804928ae336c0ac95d9019e019466f8091031e31e46768cd5006607bc1cd80d7229d57665d3945702b25754024947f00b2337c0c7809119da32cc66a839b22fe035c01d945c974f57546738ba72bb2336c11795db19be577463c947f00b233b465995e184b64ccaaeed5d5009207bc01a80751f6a068aaecd5df1a16177c66f4ba799ce575421195d919b6577c68595dd174e4a166768065019d2e9e11b8045056e0aac148828f051a4a144628549109621447f681c7209a201c0f582070b9217e41418321061e2e9aaefc045048e5742aeed4a3196651fcaee8cecabb35754aec8c7928fe01646768cb32bbb4ccc12d8cdeabb35764aea55dbabaa01fc63c95d9806a576203fc5491fda024c03f55d983de4e9c9d48ced00ca32caaebc3e7096d51fe049947eabab024c0229074aba70a3c149952a834f063c01d81a6a8ff00f48a25269856a0ae41478293026e49a4a3f55d185220a342b781c8a4530a441469228ab9f0f1cad8514585220a4c8a24bcd82b62f32ad2c0592b49287e50f8315141502062648bcc80ff01fc0409074ab9b108c2954be1849202a25e6c49928fd2f0e053891e975b0a3c1468bad179a2f841848bc2979b0a3c146830f06422e8a5d6c28f051a2eb45e6831517f5572e053816aaa7f0d4400f53c380ca106c04a953f077e40442c593c2ab9315848de55c79f3a488aa5dc6d1113d4c56032841b012a54fc9dc94ba801300240079314ab8b042488355c387b20e92ae0c3c7287d15062a08594ab7f152487b5567aace1332adec30f042d56ee283885126053f567ea84b8a66b158499a55b987d6134aa3bc22d01394c1e9839476ab6f05ec05f55b580a2416e089905aa50f127c0bd9286a58b440c02383ab0a92157c2fa90e7258956ce37a84b8914f124c45355b18ac60e8aad7c18f29964bfc12a82f32937526c05f53b7893e05ec09c529380a21014949483f8736121c41f9438a59715dc0f9854f25964edaad6c1530dfa12e2ad5c53d0be1465e35282a69127176c202861d1122224c3fa8835232e48faad4c005247d569e0a891272b3b56743da55a5808241d29d9c6c118b1480e2f093b3240528fe51f89e1033a2812ad1c67d0e49308e0808468982b308c1048c14a74712440a282f5031e178411293a32241069e14b81a69f33053c14b8f99014156868649222ab3f08a40d148578b4e215c426559d9fa64c0264ecc9d19360b1aacdc50f1bed5666174889eab2f0ffc1fe8e3696af2d5c54385a116b1356e6ad8d5d058d3fae3388feaab2b131430955939a16343416355918bd61d22ac7d00b06ad5636609898f08fa30ba38fc70d0e3d562e0a18e9cab0f561c76d55899fea2d4a300c601099930ae6178c2b0b422b4a978c337027d49be02f83cd24dd2c5e541819d162d03b697881e5058d01be0cf800b00de03b2aa7c4110a42553aa49d4931b96145c6e755879dce145c76f558587ba0f7c094c1290022086294dc3fb2535560e1f884d2ab030ffc747557f88fa27da445c521111555f63818686aaf71c84309502ba0563662abcc2ef022d05f60be88acaaef0de4321557586fa04e22eac6bb0d6e1752ab9c2c50566045aab8c28d05220702ab7c16d249955b686186cf0bad55ae0f981a2aad315041fb4fb99f721b3c34e84d2aa470a34a9151198f5a4462ab3c71902c123d63a888f4aacb12941fb5563912e214496748f791ee0d52ab0c6f72909557e7e984b6aabb017c1e0555b8e624e6a645cc8b19120b1a8f8d1f108c20f0aaacc5db0be9555e0a78edaaaab1ae431f5553890e12c2aa8c3e70961553e2498f8eaa9b0ed444f554b828226a2aa4c6b70d721e4aaa3c40128f555161308f899f1202728c9c09d0f6e1ebc3fc8fa5232648faaa1c7bf106a444aaa0c527263154fe03283bc931b263c21d898c8d631ac4359861aaa7b12640ae84d0a187149c861520d8a424832a9dc459166d1e9e0f787a723ad03c6008818d01e154e617a940ea93b127ca4e553782a254d637b9072a907100ca41553383ea45a2a98c88d2176475aa97c195005954b62d18a3eaa57126409f552985360bc2a93cfdb25f95496187827eaa470b741634f258462088479255218fee532aa8fc113028e03baa8ec2f525d5546e2ed861c89cf115c0b684e6a5231464a7283ff2521546699392892381545e8648424aa2b08dc37e85fcaa2709742f0818f2275493e048924eaa230dd4135550f87163c02a86d4bf1d95542e2ed8405102954262ed840510793d1610e8f44aa0f003497f52c3846e1bf4961550586f21d32835c15b093202a483584d2a8c351842fc55038dde0c0aa80c591078553fe11b8ec6a9fb051489054fb8f5a1d02835c21b20d54986930819ea9f31c6493954f7831e0a5c0cf54f5832a151aa79c5d921fd53c62ef82230bf1487e048921ea9df087c44a54e5811e5392a76c519085d)) (q (ReplayFast.packedGroup 6 0x1b641b692e30c8a22ec1118858aa3f00cc227951ea51323149449350a0c70fc428490630c6e0e0c2928748ad9f17bc1fb56cd87ba4c5ab65c52509b15686ad092ce8c034a943009364a2c7101c9a8969108ae0fc48b1554faa9e1e8ab64c90725b546c602b840723615b1e3658fe10d321832b62c401105210aa5bccb79171b2e043ad8b8c802b005492141d983b200b2b61c53f00594896912901108c6111409f56c18dd21d1ab5fc64d0879155632a8554ad7b44b419486870d5607227e6c09508423f32abec68f247621644515261806a200440187e720a649822aac555239a1c3c2b086148aab183c30885610aaa55f20d4c03500e106860d4800503415a7e6e6969f1b5537360f881ef1b995aee05a8f9f04253ff63368ffcaacb14fc0cc44ef89de4892632c6810cf6129257cc2e90da1269eaaf88888fe73b8c3f98ea6907f100c41f47878f0e14b22a2c1990d0219ec2a29564933b26fc4ce846f134d2bde6328af70b3a2be2632c5a30b423192b5cc40f07ed0ee6808802d0772042c23456b785760ab41005033a06645fa3f6d59f0fda3ec28fed25b23f95ad60a682f513a55ace92d860307ed4b562f392d4ad63190c31e81e70b2d5abead0938ead5b431c96b56ab845244dab54c5212d4f104421e56a584ce3e52b2dc4a3094243ea09ec443088204f27fbd0530f921bb25cfc19d29b518e631c8fe296ab0a3416f82c6969f0ddc0c5431986560c645cf4b4b882a10f2531c1ef15a5297e1f583ed0de5297652e8b4b14be138c5aa4a5d969e297426d8a62969f137426f8b4e86170c2c192831d175531beb2d8ff718de3022b2ac0412ca95a8e02083c900be0222b4ed69d2d4307bcb4fc1f51d7d5a766df81f11b4d38fe11a8e3eacb71cbcb2d4bfb8eb22fea942c0972509580e0239602acdb0b5461254838736520aa31c09728c546ee1cd91baa02f103480b53e1843a4f822f4c55d0bd148a60239228abff011caff55d1808e5742909c1092cd90416082921299eb01fc67a4d4580fe3512594c419165130de2f98c36a41f025c907513b812244ea376c0330dd91f5ea6c87d6a46f0fc491b513f844644fab4dc6e907ed5a663de87b123ad4ffe3ce87aa9f8307bc01891d71f821ecc00693feabeb57d49f050d78a32435ab4bc1410f9d5a563538454ad271e8c87552e180a20fec875905325c15a4602b873d083a46c6321863d04aa15d48d844278802109aa85c39b2a153e9e00080051f4d5a3e2b49454a1430f54850518b806a462aae4c5552b915a3602295fa8bd306542c685e8ad1702ac067568984be4b7a92ec03524ba4c72b43c82f003257ea3e7c0330a32044c3e752578bb6495c91156858d0215cab41c2470c1d5a064838268acff18f44838884acfb050425c567b808a50d2989c5db262555ae12f8fde9f6b01dc7da956aacf31a043378454acef08fc2ed9536aceb015c82c567387a2433231ac635290149162069244aa8b08b4aa25671877659be98d9174acdb13bc8ba4f2584723c929ccc151273159ae3608c2eacd300e404e56678d82146c3b25665a782446cb31c5770bb6101430e434d869a0712b30c62f2cbf0e0c3a44f318ea63cc2b2ec6852165596e7fb965b18df1d64637565b8ea2301a637c75f18dd2fee3a8875717f5596615c868508c94f369e680b09f4305bc8b08fa12499567697c81512b39595e02894390c6b20ec3d690ea8a8318d40f38540acab51541e4805f0cee58b2213c513084e4a2488954338a1e121ca19484f909e10b2b29c54926c959469b294570c16134a8e2d3650c1a11348e2564fa45e3fb2b26c53d0ae5592e20e86470c821cf433251938472096c8c956498c1e57e43065647893e025c457564584924d1a3e7c44f0f9d590e7d28fc6ac834a941fb563f900e09fab1ec01900d246041d3563b8d3a1b42b1cc17b0a0958de0499329145b28b496b5635849258ce38b9338ac63149498c562fa16a4d92b16d455229650bab15c3ff260558a601880a0ac4f05649e4547380b251ca2a1c1e30a86165a897c09f0f6e1ed42838fd3225e17eaa89c21d2a2548ce34e9232ac4b0ba434d87870d9d536e3af94da8fdf0a643f781f6a0a316cc36590510cde0abc2ca56238b763f824f3c56f28a50c5e4f383172c4627f418589feac470c741888a0a8bd317a42a35165820604b48b25621a45e515281bc49322c640dc4135489a91237e2278c4f109d60fdab0fc56f008e0712b0ec7152671111e223810501c1509e02594268fb71a7436741298fb61fec094558581221f4c3fa95851079586e01c823f24fa0f7ca3d561380ca106c1df561183de584a051c2b7055658440518565040d5866967884b28f61fd4b0bc0051129585620e8e1e81470a44146824723be028c0e456138096478498e561185220a3402182470381583e94c9396ac1b0a5c555560b844234a29edc09505220a4c9ed56098bce4b5ab03c25b1a29581612d8d2aac070adc15582072bfd551e01c9546ac0300dc82a55ff85220a342b781c6a53f035c94f55fd88aa4d92afdc563078e0e9a037c00d00dd57e638b824aabef2254afac25d2be7427c13e55e98462088468a407f80fe108c06895e92b4b0254ad255f1808e071aaf7c25b193941e642588490f623e9483c55ed84463272af5ccad044234aaaeed5dd04ba097c65c55e98846) (q (ReplayFast.packedGroup 6 0x7ac15581b5199a31d421d88e707261382473c243192657747ed910e89c3334c666867f0ce61c9465e838b0df22eb46078757181506d612f840d279900be0f58cf50cae23942df85c70cb622f40ff84e10876176c15b82b504e20ae4035867f0e9257740f5827d10021ec482685f9005e024c0219074805f00bc0da8aad161a239c83a4b0d8ea21d4c5c94aad99624264648402f85220a340e48b0d162200bc3a8809d196122f615b82ab28a60802358c2b7056a0aac15c8d5b1a3a334469e92811a5913866668aad1a7502ce2db867880ab021c103400987fe176c44188430d6222343b48fa504be405c7e380b304fe4fbc1b3800909c2015436d88bc99cf00fca6c4cc38a6a21cc437855299131524b684ab58bbe176c6964aad80ae101c12f93cc93bb0a3c1468aad051e0a34187832115412396b6f88e4921b00d469296111985239648688e52c9a0adc15589dd1a8a5b546a98653040e32240fa8d3b156a346c6a280c31a5600d4b088ccc956b357c15b82b505560a44146804303824f6c695824304d2333412d83931dc60e2c54849ddac9a339c4ee8aa980fe3502543cfb1209e4e5a4eecce7121a593447282ab056e081c148828d13ba010cb6881c10a92029c121927f2baa01240fa828d15521e94543904d1f623482554c03300e92a1e3d287ab209a201c2fe828306420c9c4e849dd85560adc10386830ce60a3c14696d30ae65754024927f00fe34642a78fcf150e2aa455a87a50f56029c826880713ba17f414183130dea0e1c1ac8edaa4ff01fc6424ce7921a593447286830ce6194c21c8ce70ae63fb2673c2ab056a0e5c15b82070cfe19cc148828d0086070405382430e4a344c147828d24fe339c37c95e517a60c4c5d9527f8716339a7efc75f1dcd342e1e28fec99130eb415b82b9018601acaea490d921a33d2624c1f12799243606388e5a4fe342c472807f19852396b268d0b18923224968825b00fe35044728d3500ae101c8bf93cd0f7a24343d887f51a8a56a497e48e5ac9a49fc6858c4919124b4403f82b7056a09a44724cd99f3e4d02472cd4104b60a3c7ef8d19007e451404b88db11ca336417a8edb048a3514b73854928a94b466858d251a163224844d2792649322603f8ca09893342c93f82b7056a0aac15c8c89194231cc64995ef18913226685927f2c9a322403f96d51a8255147ee4c899a1649fcb268c891a8255147ee8c849913593493f90891912332c01884012c094226b26927f05560adc103908918ea5b94b745089a21e00c484487b728f65b8c28392d09f4f1524a294d0b8c9a49fc68594af03d6325466f8cb304b609f440087ff0f621fd47d28fa6a95f1934a578d0b05220a34b75803f038e152464a8cdf2dae3ec2b75d64d0c9a52bc33986830ae6514ab03d6e71a5158168c98d28a95f193493f964d295e32b46a996d5199a58147ee54af85560adc1039607295e31cc63a96e999025b9e7d88883111a3e947eb90bb1f4f3e9c97e54afa95e324c88787b70a0e3ec465c54afa95e32ac88787b70a0e3ec469454af83ea52bc66f5283a79a09f41ef9283100152be12d8fb1295e09f2b03d6e32c0e5b962a482b7056a0aac15c8c8b0a9e5b8463f56e38a92332c2a796e1196d581e68285490a9e5b8464c96071fb95b8602394d8a4ff49fcb6fc64d19e95b7640096db8fea455a486c07f05220a340f581f11a3200fc48681c0a4ff49fcad280d0a4ff593415582b72b4a081c93f80472da6093c21c8a82a4ff5694685964d27b65b6c93f85df190234a464d8b031a455b6e21c83a6a4ff5934ad285492db6322493f8caaadb715249ed95a52db632545818cecadb731ccb6cc5f72daf223485d90a8adab01fc642864d19195b4eb5082b7056a0aac15c8c8b03e231fab68c04329b148a69148cb6ac9b194467a55459986096c692528184b64a048bf552b905e00641e391550bde0e941d3843f21f5204e1b780f7102547f62b591fca8f313d4442541b98b61d4462e52e3946a4b8c52450138bfe59327a2c375072d3cb61bc874a8eef0de43bb839695c352848098df483f300fc0fc4a538466506a4efcf451e5927663c4866481eb00dc07a44af895a2e6a255c4af13bd12a62558a53095a12a44ec44ab95c22bcc25589e4a8df1d743a98b64a837088c7004a5394a6276a8ecc3f500593e461f9802c9577506c6f5420b9576082c54f4e35893212540704e13807a4d1a0fcc1f91f21315601e80a882973a94782814b1bf1290e0a381431c6928f66e7851f1b8128a6a3794790a0903d60a892f923b203d24efca43145212a45184859919e00b22d1c5a310b229022d1c5a313ba16744ef45a38b42168c51e41f785b207440fb4a518eba1d4c5284c419dc6087c7094a218932133245dc8bb144130ee289906e895f12bc25584ad188112be61d84af18a9294e56d84af15e528ee1bb818694731d5c5294a37946e28e43a88a3aaa0301a420c9500949b292c3a88a4ca5c71d745254f9183260712633c40d0bb655120a4c1491db52bdeaae83bd08322af2522c6b70d721e2a2b2c5650bad28be5248a4513c127360b5952b02c1271e3a88af49177275c2d18a2490b3291c2cf89e28c8b2bdc7c88c6689c70dcc18044dd8c8a137451584e31475137626f84dd145d19164e489c709b627320eed209054107660ee81d886db) (ReplayFast.packedGroup 6 0x9c67fd88610eaa1d7c3b08c6083ef00c4a9940b381660ad415c82b70556564a059c0b3192a00bc67a80c518f207dc0178cf5056a239415b826b0cfe1a0c2f88415221e1ebc68782b50116025415c83f7090a124c24c950b030e441c67641f7805e33d421c88e5056e031455a82ab19fa07dc689865b0cf2081cb0982710f6e141c2fb96e50062343c682953319d909c684c8c7883ef1bdc83e803118f102ce67a80c3005d02b621c8ace805f0adc15a88e504e233d433982ab057202b4059859b2bba00bc0fb84e11ab507de01788e519ea02b405981f727620b64aee859b056e0ad41388673055648d469d86590d9a0f4c03e402f91ca33d401780ad016607dc9d882d92bba171c06382d31106223442196432176598c000809d193d171e15b82b504e2171c6738549018e32bcb738d2c8b8f17cc2cd86830ce615cc68e81f10a9e2a5a16cccf5015a07dc9d880b3005e0adc15a88e504e232fcaee88e519a215dc54c8b0903e232dc67385490c0e3334b31922d112107de05680b30b3600bc15b82b511ca09c467a867f0ce60aac0fb82d9199a31d432c81f50e921b3466995dd153e01f454d84350eae2a5216cc1f7015a02cc2cd82b7056a23941388cf50ce60aac15c85c703ea012c0da8d5b0cb21b34aee82d88b8f07dc05680b30b360adc15a88e504e233d433982ab191e323412f84e18cb21b3416cc43900f907de05680b30b3600bc47281f705b2138464796e518e616ee2ed85f7110622347d290bb1f8e000404e44e183ea012c0da8caf2bba3f7216cccd118ea5b8c64982cdab8e42620fbc0ad0166239401782b7056a09c467a82b903ee5b4402185492bba55c4aea8243009201ac1e282cd18ea07d454942cd859a323c6408c83081a49c483688830ffe54942fe42cd83ea4a0a0fbc59b11ca5b4c0fb82cd0a9e347499f81b4859b23942f9859b0ce61a0c2b996d32bba2a5a0fbc5f30b3619cc341857319a231d465b92cb1a1632fa056c02f056a239467a867f0cf216d42d985ab0cb6195c3a480ad19a63334a298c751fda33442ed8c930062426483e87b7100e48a40f793dd0eaa1d7c58040ad99ea239433c85ab28a633d447286790cae196c2d585b5015a323c6488c8d04be16ec7f68c72815b0ad433f88e519ea19e432d87490cae00bc15b82ab05720b346ad8d6103ee32bc84c87af1f4a1edc28395dd156a44240569143081605b416c41f78cf216ac2da8fec816700bc67a88e5056e0ad415582b9016607dc32d86591aaa332c6458d5304be103489c804b279a1ef43e096d30f624134403827f213232acb6880430a9234a4ab885fd20da090c1878d3083ef33d421c81f6859b012c12f81b509c209fc0f782cc8b77176ca2085ba859b44e43de87c10f62413444b909919b60b342ed90170b8e32c485a96d08b8f1d54a4242cd9abe32b41c580431dc6090cab841f7856a19fc472874901660adc1388cf505560ae40fb8d551996322c6ab825f22721f04403827f08762e320fbc1f7059916ee63f803920fa59a43db8807112e09fc3aa901683ef33d415a88e5005e0adc13895dd18f2195c15a867f11ca1d24270827f04fa0e1c0f781f722721ef43d8904d08762de46af8d1f2446322455641f784fe0e1c15a867f11ca1d240fb8d6089c3012c15a867f0e920adc15582b910021ffc8268fa5227202b40588d5b1ac205b41ef840b22860b666a893d91a9d0b3615a82ab072e334c4728cf5056a19fc3a482b704e257740fbc43b16f102ce67a93b101660b340fb42d39f4e488a166ccf50cae4ec447286b111ca577467a86570cb64ec415b82b504e20b346668cd3196e32fc65c85db080a4f847eb87f528a6220c44885490b76558487890f50bfa331c664852116190b3647295dd19ea195c32d93b1081a0b3468b8d231a7634fc9f092710fea220c3ff9453112209fc2a490f10eaa17f2166c8e52bba0ad433f8cf50cb61d2432b82b704e23ea43e0880704fe10ec063824f16222c1c3ad8d5f1a3e4a0469741f791ca35546658d391d7e34a49f087f90f824102059ccf500da00bc472803f19ce55c430380b31a0a066c15b82b504e219fc33982ab051e0a3432d85bb07261c940fb82d315222dac5b98b7d16fe0b3434a85c685a70a3c14682d905a617245b88b77173a2e5c184868f09c11726169828f051a17245ca8b7516de075418786950fdd1726147828d0ebe536c773830f16d10b665478a9b29b62a720fbc1f704ee2774699825f197907de15a867f0e920a3c14681f7181a2ed46078bd518062b2416c868b0b8f0c54270c1d50fdd07de27081f71802302c21d861917f635820fbc1d1051e0a340fb8bb117a20b3434a83150fdd07de34581f70ea21fc4454899089c30a3c1468aa3155e2b14563831511e902ce0178ce7007e55c4303854919ea090ca208ccb1aa6581c655407d970a2c145c486070b3a2e0a017c02f11ca0aac15b820704060ad413880b3036e239414995dd11b601f40dc40b399ea00bc15582b728a6081a017c8e503d633d433f8673056e0ad415582b90b7e171c32d86570e9222f40ff802f1ab6358464780b307261c94699838b0df210ec6078bfb181502ce0598caf21321edc40395dd04f902ce021824321b100be4728cf5016616fc2e385c90cb6195c45e828d005e103c1df92ed009207fc15a867f0e92))))) (q (q (q (ReplayFast.packedGroup 6 0x3602567c8291d2e137c7528acf1c762dfca168d8096ff2b3c71d840109be3a944148e9703e22dac9e6827d001a000402b88011d3a1f9c8a09454959f2b3c74c882910fa03046c0809309be3a9474b81f1031e50ecafb8ea71d5258242898ea296f30974901487d89be3a946f188291d2e475c3d8884b118a3a7485b803919ae3354b0d954728f64b3c7538e3b07fa3aa4a2a8fcd24b63a8a414c8291bc621f4b008e9c90fb20a443e8ea7216e2de441490a91bc52de63db87b10a0e212c21483df216a515243ec82910fa3a748c890b690fb20a4b008de2905321f46c0882923222de474e48938aee0974449482996fe20a471d4b7f90fa03046c04b7788422a8a414cea7080210a44148e9890fb137c7528b7707f20ff41ff83fb08023a8c7548e9d1c7621f47508b7d8a322dce5b9842e90fb01940fa809319ae335488196ad08ba11443a083c326ca1eac2ba854910f92dde26f8ea503ea4a3c2144b7383ea4a3a26fc4df1d2e510474f8b771b022dcc9708e9c96f303041fd8e3b27a62dd25bbc4df156a3a5a5bad17f1d312dce26f95c11d2d2c4644c889494c7030c71d44df94c63a9c8e984df1d522c4474f841314c63a9c2f386492cf6158ca1a83d12bce50dc06483a3003612f47e68b718d462dbe220845496d7096c74c4b1196d62c446f191d70072298c753929b23a63602588cb1116d73a7426f8ea914c65a1c7534b1194c63a9c26f8ea90bce19241fd91d30ac6579c6c09365006a07bc02880751d32414ca15884d1c764c0c7e684c11d41137e58881ef1b023a649f087f90f6e137c71d91d70182378a26fce9927c21fe43e084df22fe3a7226fcb1103de36041e7840d27c21fd444887f910a2178412e92030c3e15d49d893af1d3e105c75190e309be10ba588d5f51d312c1eaf993e0960b012c98e88f31f8d1da695488888013097c441888d0a0e0024421876910a2405c13f875b271d298e5318e9d160e360401a81ef160a4e9c74f4b0594c63a745838d81160a378c02881ef006a030c03a8e3b23c23a62584c0c71d3d2c1e5828de3160e030471d4b0794c62c1c74e4a63960a378c1e38fed0a92298c6c080c725d23a7cad08ea894c72c146f183c71fda4ca404981ef16123aa453193d51c75298eb09945b0b56298a586c04900ca06d471d4b09878e335c66a8fd12a56455420c806707ee10fc87d849d08c92c1601c8b051b0242640f787b320a62c247548075038601244178e9c96132c146c090990f6e1fe49f08e98960b2c2475483d516092c2601c92e91d3a2c2482a8e9e96134ba474e80c51c762c1e9408e98960b475c3db85072446152482f4acf8a323a82564c0ff022d2ad61ea943e90d7177c115886a955b044c4c74aa38992130c26590d2953f4614952957a9537031c6c04a99847e426254bc45328892a56a29853b2c592a4ea24807491c71b044714a919f623a62547c3d1074d2776110961727112646a97868691eb179c295853311cf10743258e1e91cb0a141b28faf0fe122f617486cc91530de444247ffac12564427847f18d2a0c8414c41d980820764389469f86a22272171c69f05c60a92085c10b26611ac621f926a8d07087c9754673a3be15bc8c292a509963e1230cc44d2ca516d620783cd0879089e1308039044e3e22270c48b261d0a4e1478293093e4db216cc0d72a3d0b4e34284548523012c82c420b8aee480a0e0c6850ce61152056c67317ad00be056802f041601fc0e0821d1a52195c69241c1841601fc0e080ad1d7e195c68c420b838200bc105823304463452105c1c1005e138468d41c1805e0b640e080a300fe082c32b8ca104423492105c0ad005e582c65541c1805e070404c820a83830b64169802f04360adc15a82ab05220ae414681c10b7e16d40e441c1805e086c15b82b505560a4415c828d038216d602195ed19590b4e017821b056e0aac10382d285b300bc10d803f2ae207fc056802f00fe582c6a080c7195502b6017821b05b202b4ae895e885b302b404c802f041708e4af540ad8b360adc15a82ab057202b410582d9193a16d42e4c07f1a4916d6017821b056e0aac063820705a6345216cc2d9044600ba16cc02f04360adc1558d451a3632b416980c7040d082e05682d90416345464d80c70145082e2cd80ad05b2193433c85b5195e082c9d880c5193e324c2e3c4050aee015c88f911b294d082e2cd80ad05b219342da8caf04ba326432c8cb1055619cc36682b50cfe1d24017821b056e09ac147828d040e31cc00f81f50c0a082c54d8751153916d62cd82ab0ce6196436682b50c9a0adc13580c7040e028c68e8d1f2da609743608a9a85b301fc65095df1a3102b6017807f05b202b410e8d2485b32e9c01740ad85560b6432c82b5005e086c147828d072e0d5c302859b05b2193433c82ab056e066c10186730cb21b3405642d9805e0b64270c21d1a550b66119802e85a70a441468047038102ce20d806526ba16d41e1407da3863e7c8be402f99ea00bc06288e500fa33d405986571aaa19646b082ab0ce61b3415a867f0e9219e415b8c8f040e07d416984350d822a2c5808af10c121d4c43042d385a62b3a03eccf50166195c68282ab056e33d40598657005e03141038439056a19641cb86730d9a239433c828f051a2b3c303860506ae2c7c1358d2104ba01f2169c6071505) (ReplayFast.packedGroup 6 0xcd45d48fb713020d1c43742858dd21bac1bc8779072e4114a8284fd07ed07464528347066a0de43bc839303a20a1416d886f17510b6e1749048850b1de4452833506f23edc0e889810da625da0e8c3790ef23edc16d87490c5259843a588a506920d1c19a830707260e5c16482e50cce074480f868e83a31abc1428aa114ca27f45d58b69174a2e8c07b868b03a20dbc2d084ad0eba19a492a86c2850b1abc14280e5142e28444e28a0f13a627e40eb85a10eba204c450923a8ccf18a430b8971123e260c463896312fa24ec0e885a10d1e25ec256875d0cce48ec43a857e8d1f18942784553a15a033216dc8a5066a0de43bc83930aa60b4416d89708aa70de43bc85530876407c29985310e861ffc33045538dd21bac36a867b114a0d241a38335060e0de43bc8393115e0e5c15782e50aa621cc256868f142112b623f84ad12f922be475847f118d1a3e36a88a506920d1c19a830706f21de41c98873095a11fc48f44ad88fe24ec4b889830b421a3c3ae84ad27761b0a439c8a5068e0cd41bc8779072621ca452c779072921ce5d18a0f01ca25ea437c0e5142920364928473124d075e0ea81d7139d16665398aed171e23bc51945538c5230a44578598850f075435988a510ee0a1c07b80f912e62294439886f0a6a167c0ce86970aa50a664528873101a0a644978a6908fe299a14cc697033a0a6418989c9139611fc48c48ef83a223ba1c9c2dd06860e4a691c6bb03ce0b1a690c8b92949347e31e81e70c8534762b7860e9a3700e49a64d178a8600b268ac5e70c9218f2689c23904b6464c2ef800500024572529cf2514a52d9e02083a496cb2d9c5b24ced8a3a545c8ac4ce78bce108498f90e71f99335e99a8fcc99ab1edc8eb4cd1848a1852666d5312445332e62c8c5b0ebe2fda663d42f08a2114ca2a805f079201041f583f3092e32ac8a286770d0d32fe11c947a997b3f84a2583aa996f415c97e4cb180820f549c083a50aae159c22890e70e3e1342007cfa50bb620540078fc6995f1144656d0e7295132ae35e86bb0775327e917860c993b195c20783cb0879324e102893c99234a94af34c63892a125c87d83a308a6318a647c2311f81318e1f583f121ce16142a38025077d2ff66308c630ebe2ff2646c58d29e9156602391030ad215641d58c8ba1ce426a5b3cb6716661d445984b678eb21d545b14b6596ce2cd43af8b649913496c96a4c838926148c81b84cc81e708f414b803b244644f40794c69875a15dc2c98c6899030b7417281c698ff177c11485f69807050c3f14c01adba09f25bcc21d16f12f5e0f780351609207697790a28c430aec156820689ef13dc9bc436986d60be40b883691039139639890f50c420f9c2ba84e508ae55725d6c5e70c9a5b1a5d3c50f090e4a5a5cec49f02712e5e130822924552e5604996549727176c93e45bb847216ea5c6c23303de4f525c2c50b2d5d214e42992ce9707111427a84a496ff4f949264b7588220fda55dcf25157637b25b5c11d26c92c361068ee3043e3b4a106c1251bf6086c769821d1d82010c10687e302b202a2106c1251bf63b4c10e8ec127da3c1c10d820d1caa030c77e9457018205043e78d9e841b3b4c10d81251bf60874760820d1dfa4fb478384010916515c0a084291096217486b4b09815601b4067420d9da6096c0928dfb043a3b049f68f070122031c6cf804b01ae00cca208f1503ea4c743d287a30fa63e9489180b1041a0f6c00b4b0382ba4ac2092c221047204947694a9f88ba0f0a43ec41109360fda092c221024a08c42b78eb2824b08d41108231043621f47668125256a3b2a548d2351da1049675989e71b223b3454881251da12a46a208eb2922b127c3f1487d99be3acc7638ce3153d1f8e74c84df04360884111821d043e378c7538e971d36477c021934702823a843f18e9f10fa1f3c6c0487d8fc63a7c26f821d1d2e08846f182231d4e030471d825b2666464474e47e389be08846f182231d4e1f8cb3d8ea48fc7137c1118ea70442378c0638d810066087474b80c31c7607d43f18e9d10530f148da47e3a63a23cc5ba44df90523a7c43e8de30fc63a9c48a88291d3e2c0c1e2887d1bc61f8c75384df1d4a36045488cc51d2e153c0898fc0952321f46f187e31d4e443c3db85070a922a42581c8291d3e21f46f184df1d4a1f8c7538e9d1606360448ac0c51c76514c2a496e71d311f8e43e8de310523a7c26f8ea50fc603146c0891523423a7248ac8291d3e1f8c48a8fcd09be3a940628d8103ea10541e2935d236a5afc222820509d23e2c9de491590523a7c3f180c509be21f46f18d811d4a3aa40fb8e9d078a46d4102841503ea2c341df8ad3150610ec32c8609159a3aac56b875d20a22b523f1c87d1bc620a474f84df1d4a1f8c6c0945313ce152474b81f1122a3a6254dc7af23ad1f8e43e87e294c71b0457d487d90523a7c5318b6b1d3a2c246c080511536101c43e4b0990522c2254dc8291d3e137c75281f515352dae02288291d3e137c75283c526ee3fb40618e3b018e36040fa8b7f16d6012c26f8ea503ea20a474f8653036a3aa25bfcd8109be3a940fa8eab28961b0456a8fd9167d2dae59e8fd915a501a60348591077d2b3e326864290fb2dac9e6482989be3a944148e9703e22b3c2178851100e09f4426905310fa2dac71d80c10e82)) (q (ReplayFast.packedGroup 6 0x158caf3824926ca3b24351942b1c9610847e692ef090a110426087270d0e3bac2c185190c7a471439e8fd3109e3bb269cd0a50716425256bc75d15ad34cea158ec89a630cbc75b8ef3160e3b225e3c12528f51bb6a148ec8865f01b421180d1178e3bc40368423065e3bbc1ec81f51fda15243a08d310f490cbe5e38ef1065e3bac28c842f10964134b4b93c90dda3b6203ac2230bbe212c428884d209a201c829886b228609f4141807900ea096416a804e9a634134697cfb11d912f1e678867323be5a5c7754bc5848e46d495383d88ddb21ac764432f8ad2011c67883ab089a2f146f893ed0ce63b647788ec90456044c211832f0852212c426904d0f761fd482994f10dda43ac18d9506978b01b421193c4960f09740f7821d160d219e0e2801f032a1aac343480590ce2012145d0650f250a26144828b0f2d2ebe5d78bc50eb22f1a16fc6ab05bd34b61a7941e9a571f24a5c4d29a29a417a68cc0970946491a3b3c6a70ecd330693793b128a62844a2d90012d45315e1e38bebac2616149e14be597d62f9c2398be498a71324263835e83d342bc06641e383c607a40164c45910a5a6c3a54c3787f64d5a615cc271ffe30aa614c03718060282600c39b090e43f25eccdd303e236b25d5d45308d628425d4c3c926b92e9627c88849747103c1e283bd2c7a0eea5c7d14b074d2dd621c865e96d344144194af78bb600242fb4aed82ca058c0538356868f0d1cae54ad185623302567c4df02c12a86a158f4094f30d241ca4a7780fe3462539c2690c8129c68708eda94d305645f04a67855e0aec1c84a6585ea499a52dc2b328e9295e11b8b0c948f0acc15f839086c3345c31e42f786c244d417b4a4185620b0410346d9a166042428242f78db20d8418782f6847700ec11d4a3d87e24b024e4c2b9139128ce10f951c8ce7577c3394a1f80be2bda18cc325063127163a789c4942f1044b65477785d21dda50ac4132d7d1df634c877c94230f4c5b344f7888a13da034c41900d1283e2118c36940f4c847a940e38fd2038a4fcc4072d2101be000806e93c708a4ad749cf8122544a11dc23b1f31272e01b953693930ac48f849c588463dba4d6c523206d26ae1cd9508930705bc3f14435886a14ca4b9c2bb12e517162e2944a9303167c75f42df85be0a924bec3752aed25ee21d853292f304843f1497786ea09a24b9c2af072d1f461ba87d11e8925c615f839692c70abc7f847f185961fc22dec5bd05ca3d14323493b8d36183249ac4071a2524b64968dd4925f1aac153492d83ea07c46d7492b8d760afc16186b920fd249e008819e924b11ec23e8af0923f107c04a81bb893a5b3a0d6c1ad037600b248cc2b1207d20de41b848291df010424d905f2d2a0e92475ca1f06120c8450b411985720aac08c48c78ce2568a45ec48b028e435a457c5e708262b3a454d299259d229615782a327392286110825d1fb921d620988739a3e3ffc31e486f8d761adc615481388064dfa3bec77d1179203624d93948fff12749ca47ef846a3b9a3dccb5d16c21d5c5a8426f8eda4034156826e8da70aec2cb89068d8732241d346af80be07a42cb46978816121c89f468fa872446441d4669847206d412f80012a4d199e1e391548cc3413442e851d0dee55448a14625880a44722dec2e52091036ea4a80db02a637d22d0cefb1e2a3b44a148e528b33401c23d847f169113f61118dec89d73b2c1168efc81b752546f7405b812e016c06d44df893e107cb1c44ad87aa0f242cb446bacf2452a219c5df18010e4e157918085b70b741a183908593124c26842998f72027a143c04b08024f3a142d24b27e5075e90080be83a30a143bc88a505b6024c12484330cc2074483084eb115107463bc88a505b6092410d837907260d1c0e8828508661994330862d0c4a18bc314861701260e5c17482e505923edc183846b0b7a12b483088a9093e4b5c26b81d7019e02fc88380490532137c27e8519050d13f6143851b1e01137e77b8033022601cc27e87a320a620c4426842f2116137c1fd83b30cce166227ec80d12550a661438a3d0a32146c6e441d78b3601b4143829903ae137c2d08a76853311fc239880d09be24ca143c4fd053219a41438ae3128611dc578466998a626ac23b8c44853329c414c8a5689bf048426f4667853224b22d0ca5b053229e22ccca7708fe24d227ecc570b3226b2235c7790cc2024c1bc846b095b51e4830446b8ef20de41cb82e91f6e262a219c09306f21de41cb82e905623edc21c843b086611ac27e87490cfa1bac37484ad0a0113f61bc87791f6e0e5c15882e9012610e421d846b20c213d44c5446b8ef222a479695050cfa1ba487f846b13150b6e1bc8779072e0b947db82db087213f42d088a920c254122d0c3790ef23edc1cb82e505d20b6c21c84fd0b4213d421d898a8b432b445ba44fd8042006c0449020895b5ae485942db86f21de41cb82af050a034406682db2a0a09aca3942db8c5e42b2142c28506f21de41cb904505620b6c3a584f920c1075e52389e31482075c5038697033a1fba16dc62d0c4a1d0c9c68186850b0de43bc82850e91074616d81d106f21de41cb82b11f6e229419a84ad0dd213f40c58187017a4e3227ec1d10e860a12256c74b09e613ec256897b08e625e2256c47708fe2f6216dc8a506f21de41cb82e90726) (q (ReplayFast.packedGroup 6 0x391a67dc8f519d73b547698af799ba2bda47acd3d1619002610783e319f623d46758ef31db2002477848f5841e23d467dd48f1c92395c72a8429219253a25eec00b041e108c0678bdd0bce47ac8e98cfb1db23bac7258eed1dde143c216884b10a221744038dd31d6e08bc0f88e9ba16209f267dc20f23d6474c67d88c510923e948bf842699f7179c7278e491ca2394c243850f118a212c428885d0fce201c6e98e4510e233ea6e9c2470ade232a67dc5e703e234e41418e590c9647142a481a1063e0c8425a4bdd841e108c06791d319f6374c7798eeb2c562f7476c4dd399f6083c454c8a9152133eea47820f1c96395c7298577259e214444b94a71c8d2f7642588490fea3e947e3800d29de3b22454ce97115245fa47ac20f0b0645fc2aa45839f4a2124a2643e3a91e160c775400b841e108c06783e300161f8c10788f509162f7476c8ef11c96053437e84011ba52f763f183fb17ba33ec74d814d0916015c1fd839b011e108c4629333186e5784425884904aa15d441e903b0bb2592c7674e9b829a122c1ea9329089a38ee28c90d5289933ee3f183fb17ba015c2458ee3227e3b1a5eec48b1c923a6c72a48f59d4a002e3f1820f19f6002c7508ed890473224776400b8fc6002c41188f504b645fc10f82f51c7523d60a6848b118a3a9c4248ed720763a7c7674823abc23b1a005c8c51096208c3e988490fc639240a684231c8e507410f93a10662503c0058e5904aa30dc32588f50aea18fc28c906517b933ee1078cfb1dd53aa6af08ecc9d3f179c74f4ea78df61474868934e9d4b083c7278ea39e0e50a47664ea19c961004214884b10921f4c7d294051d913a7e32589f899f70fec72795d91d990f8e1078423019e0f8c67d4e9d8a924e0267dd48f041e33ec6758ef31db23bac7788e4b001353a411b800899f71f8c047839b19f6122c74e93e91c924b0c72a4e9d89163b9478d8e9b829a1bf46e9c429109614649fa4cfb99f6393c7848edd1e0e378c11b93810a922bda1f1d48f0fc6083c21180cf1ba6474c74c8ef31db23bac2f0825d043e40e424583e3002244ea74cc08f0736378c2458e970bc209748dd91290f7a15dc8bf8e529d2f578472b4e3b8f7a1f4c3fa93a11c3f00441094de39c9e3c2491a8f049523391c76a8a911d91374e107855493c739249f38ee490e339241178e448b07393c9f38f088aab523c7238ed527ce3b22107c0450aaa1084049804d00fe108c0608c7d1b2a0e6c1fd820f07d2367c214884b209a21c46c985830fc612649f583f7049a17642f685ef22064a848354871a09a31f4049815f1b22492ca7884850dea434c54b84d28b0701340608d9507f6083c211807f0aaa31f41f48d9f0852212c82688491b2201346ca839b008a177ca788fb110e21be42a48d9b1b4626b41d543e99f9a160c24a8497245e497a107c04d018236541fd839b008a15542108d99041e1f8c1f48d932c4e05646c88d8f17c2367c2ef809108522e9c4258d9b0fea127c0bd89e287d301340608d951b320fa46cf8d9107f656ec43543e9809a15540608d95041e1f8c6cc8c7d008a01fc7e691eb0942128c6cd922f075611340a99432841f0fa46c88d9909160fec1cd820f1b3e0846925930c841f3664245808f07f60e6c022963517c2374ca4881411b3a10ac425885126164a5c3e98807089a448c8c28211041e4cdc6c743e99b2636446cc814d07f60e6c210821f07d20bd46cf85e7118a212c42487d3104620c4a0793a1066209540058da30766192c8e34dd38bce36642b186491b5a4c248e24dad8a3236626c0c6f10605224e111889291232244a5349cf8f761f9c8a44555a91e01340608da10aaa36440268d9f1b2a34ec4e78d991b02363c9f68d93141f09742ed92cf141e212c82687f52b7a52124e7c39b139e363c967884b10924134a72886b0fc6589c6c949cf84ba4f844e787f5090a122c24387e31b3605ec20f93f08aab01340608da11b2a523c2aa8d8f1b22360642993e09ac319548ca45558736030463e807f0846091c6c8809104ba178433991851b322e9c9678d9b1096214420f91bb112e1214245861d0c3e1f8c2bb872f09be05ec6ce85330a1210fc2aa4cafa206108404a83a7074a157c427cb77152e32ba2c1c5e71f9a192421080932c12213c99a85830c1a4654b648d14884f109c7674d5f8d7655526add59b1be9069e11281a69aaf520c3f14d419c8e35047244d55a3ea14223b8c3790ee24b6a6a9c73d10e5354690a81d69a9f125422893749a83177c11585f69a7f124c95b4d3d844653fa69dc223161934c612592bc99df4f846f64cd987160a0a66bc12520a9232e9b2844d28ae184c0a095b2809b4b84026484f8bce108404a8cd7234d0cbe37e85f90b9e545a131c26119b244da03ac16d02f645843f1404d80da108c068884f1de23b246758cef065e3adc6988617009a3bac01a81ef2752392c210809319e201b403f80910bbe1fb42a4936508a22a5c2298115218e5ab408983f71dda01e424283fd0a261e8c4658814809b00d40f793a9046614642178851109a01d4403905304fa0a0c8c5807906c60b540268262909f024c1978eb703de33c4036807f084634c4022884f040a0f649948fed0d86033c56986a70ab63bb47e6864b21ce144c2978acc909f179c049832f1d6e33c403f8649254e) (ReplayFast.packedGroup 6 0x108404a8df9192e01fc2118dff072a512c1c5851f0d821bb45fc45a18b0600246f585a11bda00240268d6323a637e40f883fb043a17942f38009009a358c8e98df9192e01fc04a84211f9a121436f88231bfe1c5c32588709047427436088510f3a16a42a4808720bd1be60438b3e8dbf002424285e7009a358c8e98041192e01fc36f86f910461c5c438d323191221cc6fb872f0a26116481848239bf237fcb638a628df337e464b807f0846192c3038dff0756147c360944b15e21bb654b85328dbf179c6fc916f1512192c6ff86cb26cd16860048deb1bde08bc0268d6323a637e40f883fb1bda16842f2cdd700ae4f3a2d0c009009a358c8e98df90b0637ac0f88def045e092c2d08041192e01fc04a8087074a1b0c6fb881f2a7516866f78a890c9637fc1ca838b1501160e004804d1ac6474c6fc8dfd0aee0fec6f69563294d15566eb94291bd9120624f92f11739109e0c6802c87c7212c3fa8cee85a3089489b427f806e2f1a131c03719ad083e3248fcd266a34c2105c1e30b2d06d6130820a8343096c0b740f982b6037c8f4400b88a6159c9b240098012083c21180cf007a024c00593ed2c8a057c9a3821b01f21bb472540f980fe0fec0d080f9036a098c94084270852338c20e849325ae212c4248f8f0bb2413454b946084c7015c769825b22fe1ef43df87f5106a455c8e085d925ae3c3a0dac05704c65a2476a41a187f6391472a8e470bca453a005c009041e108c067800b03423bc4764820f2852392a0d0c20f1c963b64678809323a619cc7778eb703e208bc0d08ef32c123bb4289842f10a2201c74d41a19db233c43398eb7045e07c41078e4b036a0034afb8ec8801700241078423019e002c0d082d12206428421180cf04fe015c049807f11ea1684752942916fe23142138c3719c605b442592d72c6e209c82685d9010e1b2c332888f0bed0b461078423019e002400581a104fe00f4211824d11ea03e4a2b93eb02821f8c16883e30b4207c4462829701ae273c42543e385a223d41ea93810ace0a9ca6942d19d8e4a04771427f807a179c8e9827f048e459c8ef427f8126582402b83fb04fe0b4411783e303e2015c1fd93cd04b6109a1f1ced1050a3c32168ceb31d7a0a16aa1917e84ff3ad47638ee1043a096c62441a180160fec004820f0846033c0d08e550852212c424884d209a20c4422827f1c8a4284729820f1c920fec7238d4129e2152437c93651cb211344d68e5108b2144c1d7859d090109fe2f28d408343392465a80932c12474c3398e511ca63914438851303e210bc425885110921f9c4038831050647041c5800d000239640cf961d0e2a192c190831f014e292a005c00b0012083c21180cf04da068447a828504b645fc3de87c104c61fd4403889704fe03e4850865f1616029c4fd82d1061a499c3418f1a85a33b9477196631dc1098e02b928104c63c6a142ca911d3a33ea0d0c20f23a62a440d086731a1248d468841a1a2fe1efc41a87bd0fea06849f08e9683433b0c9e08ebe8017002410784230016033a0b7c2f5092205bc8e887bd0fa61fd470f812a81f33b04a148eb280170fec4f18e570016295c72a8a0f0aa9002e72b83fb0852212c3fa89e3007a391c51993e10fc6391412393ea801300241078423019e002c1f1828501f23bac7788ec90a325b1207ccea90b063aa420080571da60c1c6708cdd0dbe1f8c0ac962728ae3acc10d88231da22dfc4629289266630dc2bc854f03e20dbc425885101f233b43f388070f3a068414185a905a22afc612482399c6100403f93812cb615242ab856719da3b5c3278057080210a496f884904aa3e94418924d260a05b42ba8139027618fc06f90088dbf122c41190a10dbe08cc759482380ae0e6c200808d08462dfc4629333186e05bc42582550aea3b3c41e85d92c951b7e2458401270215246768ed70c9e015c1cd8401011a10a44258849107a3e942ec919b13f23b3a142c20f1c96393c72a83fb050a1f8cb138e471c8a179428c93828bcb15242a785e4850b39541fd839b09160a1472345e5a702394a2c1c58322fd0f8e005948f07c6179436f8ef31de24cec9388ec88dbf0f8c2f2820f0dbe1f8c0ac962728ae086c4118549270222a2411c05719d645fc3de904d1f623c6c1318ec08dbf0f8c2f2948f0916023436f90410f7a46ec4d58ed28dbf122c02b8f1b227e3b522f2c20f1c96395c72a85db0bca1f8c0ac962728ae391c722821b04ba224c8ab8e531fae4e0444194ce8bcb0e6ca7293e287c7083c1f1400b860e00f4107809300fe09245f0814102b21f8c5ee85e72c6a002c2f28cf11c963bd4200851d0856212c424885d2076208c46545e58916185c2f98dd307f610a41cd848b011e212c42487d3107a3e94418912322c245fc982836b0dbe14dc88b85e49ba70fec72c851d089e4c2a005c20f1dd6393c785800b21392f768e9803d17c205643f1820f17ba374c77992cf1096217445e4dd3841e474ca4787e31d322a425eecde31dd5002e4248fa522fe3b32004c00b17ba00247518dd31d4e1004214884b10ba41347508a570dfa52f42fe83e70bb215248a89365089a12c4287906e9d4f1004778842910923e948bf8ed29d473a8c6e9c20f1c96374c72746ed8dda3bc2752d33304b63b4a750d4291d8d374e7248e5507f610a4425904d10d6)))) (q (q (ReplayFast.packedGroup 6 0x58c442873d094a11046b196a113ae10dc2544885910a322414682ab19370e5c1ac4c73a3d648c46399657195131d696e871728d232248f5828d051e0aac0b1839706a931962b78b6fa30a27965b8860c93a731942cb49d193ca274c18a89d09617036c4fa484f9d4637ca406c73d0a4a14123ebc21f045e3c8a0f4c421012a18bc622838503d11b967e6891f1019163e10d83ad0b1e1f5c0368c750dca37847488e891cc62dbca2b8b0b0f4a05643dd82d91c851b962f3821b1ace024ca2b804522de033c209864d1f920fdc98f92dd10ea3e7c2ad86e5187e213c34394691ad931d663a8ea31936030c4ef4c9b957631d675183ad18ea030c64c821d1d9532667518eb898eb179c21080950436283c3268fc9263e4b7443a8f9f18ea08bc10e8e0919363224a344c7599323804644821f28d2380a3ebc58f1d460eb43eb8c751bc235f40638e8298eb086c75183ad0bce359c0498dd9082619347e480c707ee4c7c96e88751f3e35c463a925b28d208bc6ba4dd99cba08747344dc781264b540dd849b19121a1cb3c93649acf376c6ec47d78fae2aec06080c31b8d1f5e6b380c101861f5a6b3c5e70842025410d8a0f0c9a3f2406292dd10ea15ac2ad8f9f1aca31cc427822f28d2359a507ce05043a38323ebcda9043a36ca2c7c21b141e01b42c787d7019d163e10d858f0faf3e64586458f80da3a8c1d6858f178a2c322c7c21b084202540238ca31c563284706856f230a179c8b783f7043e184c2208edb25de1f5c3438a410c4206542a3858f16aa07227cfc2bb1ffe241a381c5e723be192c99c87032c6a4c7c30793951adb12840b24a0f84363a8c1d68a0f1ada3e7c7cc8d7c9f3f279c0638de09adb086c6ef8d771d063d4ca2b91b50ade179c043953f1f09283e10d8a0f018603146b68f998ade3f22507c21b1f1635a45078dc69f17539c753c047230a179c8b78ea69ea739a410f8eda9e8b179c1228d1c9e4b053c8c64ed9848a45ca755c0ed03ad224644889dd8f621fd44ee4ea984425862612c19518493a9e22a84411f993a960a8918c9d470eb40044cd18e423342750c74f0a613a6e20e84931a7e148c38c86bd21a5178e2f3864b0c79123e048848f0bc534c61228d3093c7192c4f14e99a206011c1d594f525413a5e3a191b09c77143caa94e1f88a246126f7c4932c81298e00e93548bd717ac5314de3888a118a6edc21d1bb5374e20e850907e2191a6a9c8172d2535063d8910c9a63192c9b74d11870a5a92684c7030f190bde18782f699f71aac22a4cefa09a217437e94bd02a6575a675c4530aae322a65fc037197d239e2f388e693274d2c4c94ce18f82096cb1f4cdda2fe096c10f927681bf037c09f4cd78e8a190a666c4870a1e43442164c4983c612b261bc2331f2d30962f6854697bb124c20e908f14592f1e3cb9692904708cc4114ba78aee2de25cec5e72b2a3f325cbc1530f9d249e01d8153045e0a5c493822f052e45225bfc6a926c91e6e0a280d7011e063c17a879b0faa44825bdd17f031e51725b7cd7d23ca398a585c233045e3b8a55fc41d1aa52a460a68e3a8cc341348ac91470cc12a0637e9551297906ee20e81ba94c712741fb4a5f883e56da525c27316f503c608e869e800b1eec3fa883d000a03c2507ca0f2369060e16282bf03064242447c24f16a1083e21085e70c923f3498f820f266a223a32ac6550a6128ce658871f05fa14c439b8a5e915322a48bf4a0f81820f624f1c5e72329273e7fe95ab135526b621180ce9357024c462c493083e0fda454c21d04b65b6c3de46b5823a59e42f883f68d671acc35a83ae90f31074990908e907b097492145e38bc620f2427c41d25de085213fc56b16dd085620e931f009b3f2c1fb4009801208546f88125009a4224725404d801208546f88125009a3654678807f012a213c43c8ef111523bacb0d8eb7220609fc46283df07fa3bb4b56845126a61524b6c48c5842a01346ca827f001237c4020812519e201fc214947b1096001c2138ec890f3085404a80091be204944548eeb04fe58247e68eed09320ff4ac5829884ff002410a8df1291e09fa427c095009a08546ca8cf100fe3bbc02083d510f210844548eeb20be0e942b38557109d22a610a80091be21464b66821500124bec6f84879809a08546ca8eef10f20f5477880091be20494779943f20be3adc2a48ccc911f1c843064879842a01348e98d9490e305143f148238bbe3e5a376c16313e91b7e179813f0fc5160e5cb8dec8aab1aec35b85d287f74bbc2524263926a3b5210ac2630012160c10a855487c74a046f6421587c601340048d630b06010464b83fb073601fc462884b042a37b4213d04d084202549258fb129e212142a486f507562a5c8694215801237d46f68009009a358c2c183e309fa231442587f5209a108402c809500820fec1cd84230122177c9258ba7228612142458df71bfe1f8c39e817b215a142412a8105084e08522f2c549270510ce119843287c7160c0048dfd07c637e44498dec87c701340048d63156a0f8a2d0c8790b4d0f8e0048deb1bfa0f8c9674583801237ec2c18009009a358c1fd85a10bca375c02b95191bee3a7c6ff909d2c1e37b22f2c56f230a179c8e980411f9a11042f2824522de55ec22a45e5a30a3f34220856f0bce17943259323232a1c3c22a45e59bde) (ReplayFast.packedGroup 6 0x179c32495e70e423b6c953821b029e3a4487546f9a3064e2234fcea31dee1d9434f86f91d4605448c696751b651d9634f92f90f661f2475186f90f8e1d9471e82d91aed1d9634f92f90f6a3f4c0a88133084202543b247c78d3e3a8c3e391eb2b3a39fa3e3c69f0842025c97c87b51fa6054409987658c92179caf383f70dea121483b42158376085234fc69f2d161be68e981328d3f04cc32485e71d461a7c71287651cf91a7e751869f10d21be45ac8b5b1cba35dc3e38e3c96b704cc32485e70ecb3f342b1936508821d925acc6f910d21a7c7518e051ad2379c3e3c1ef01ae044ca8f87c700f1281e0608e4c90d31be442791eb1d4621a46bb96571cfd21a609986490bce3f3425087658ac6579c9b893648df33a8ca558e4c8d3f04cc32485e71d4647246ef809508420fdcaf38b7123091386aa1919a895b179c8b7860f0c26192c6544133940e31cc27084ad02663a8c64c869f1db61f5c37c469f808a179c124916f0d3e1be67518e031d951a7e751821b0fae515c76d81591d7208746938d251b8e1be2270c1330eca3a8c752959d089e3d0474f91eb1e8e3abc28d84e0895b04cc05585e7236a15bc8c284ad23be091c7c28d1d0c96033c043811d0d3e007a37ccea31d5e3e847a044ad82663a8c3b284ad1db608d40aa918d013e1edc3d788691f4a20c47d4924d26a24c1412a816d08ae15d48898f411d3e374c7a3872f0df6599a256d1b5075a0f640998765230a15bc2f38ea3048a58cc309944b0dea359c0fc8ea32cf212b47528f470d821be45ac8b5b0b3e2a2a6b3d185089a08847a3851b02a23f5497c4a079d463bda099c5f31d460eb409980991d12359c7408c651d7e475c3d987b520a63f4c5038dc5110a070a503cfcd090a3dc42f38a0726a6183c306844d04961bd438b84b10a363df26b3ce890be604cc04c85e71d46370473e8d671cba00e411881f123ae46843db8d770fd6376472e8e6903461524b244dd99d0e5b1c3608c2f010e2bea6b3c5e70ade46147a28d1d0c1a113476d821b0dea055404f87b51fa6454c6b384b69b833a242f981331d4631947318dc1075a3a8c2f981331d12319404c85e7140e183c306824b0e2e3e2c77b4a07ab4a01640208fcd012a156c7918a071bb13e2e29996c71e02146c9d94c658bce31947e64dc19f1646846e04f8b8bce3a8c73191a11b52475c3db87eb1b5200e44428205013236cc0d185490c1e1834125835302a22782791c5e708423f34ad2931f10e61bac92d923109493a4685396289d13192c2f981331d463a242f981331d463bdc3258f010842179c04a83f7090a146c98b4e899cfa3a1c28d959d262e359e73f848b1acd3a0e12283949cc708c41108f2289f318bc27c94729c87096c10e93cc99bb33747654e09a4a23e42703c4a50a8a3766224802c9acb3d148b6918499c302ac0644cd9ad4207c46b24c2b9ffe30fa5e2c2031855283e042889e900b13c462247658eca3a8c7148d6903ea00cc5e247659d461d94714476b87161bec28d86c119b220143b547659d46283c3b28edb19c23832493c7bb0fce249a670c057080e4e5c3df88351d463384889838b1bb11d965078ea30eca38147068e0383e2015c6b6c407279d1d961228764941f3a8c6b6821b1d46283c3b2cea32c6638b42f3804122de389402b8407015646d42b791850c2607e422a96791c1a1bd4220843f095a146c36093970f821efc43488350eca444c3978e27083a14248178646978b4c745e287a29bb338b474f8e2699c3015c2038ce1272d35b676d821f1c1930feb408640978b3e948bf8e0c826704cc72a8bc5026635b406380450bce024c20983f7075a30fc326931f1bb209247018d7d0bce024c20983f7018e12141cd8e451c92391c6b787e3007601443cd4e0381260fdc700c4a1147e4d946edd3710c19376620985e70c9a4c7c0498fc928ae4b7443a8c89147e3e7ca3481649afb091c7cc4d6d9d4639326b3d1eb1c7931d662c8437185d2f160998dd6947f025c91883f6826704cc51f80c31bf528fe7518efc93a3543c76d4885ad42359c6e2458f838e150c32241338b1e22140618ea3075a28fc5e281331d463bec7e680c1040a3a8c2f38d6713a227964f2936493a30eb463a84210bce4c7c7518edb008a3f342b5860b10e60a9c83280a71ada29c44e84d6da50a48c26b3d6a103e236a2654d2ef0e4d31d621085e7263e3f34a2b860f02ca48c415b95d51ffe02e432041339f9a03047518edb0bce0eb432581330c0e497a099c04522de515c153839502ca128c0998727163d2f161238f8b178931ce7518efa947f092406083ad178a081451f96a107b22a0a51fcea31b2d274e2a2802d08920382442c5e70b1e213c3268fcd18ca22147e4824b0c9a10842f380c51f9a3194442860d1f920d3c1a98a3f067e0eb44e988af0c7a09542ba8ae123d6358c02880332d423ef43d287a30fea20c41d983df0806381c8ab8e10947f081451f96a113c128fe51f8d6493a71c5c210809525de179c32680c51f9a27d463982bb0e8a274c4834c738e2e1c742f3946928f221f427881150d96115444f49f5a3d61d2c0bc96a5004604da442c4210bce193498f80c51f9a319404a83ad1f3e22140b580db049627d2442c64d075a179c43a86eb18e60c146fa864d075a179c43a86eb18ca081463a860b15c2)) (q (ReplayFast.packedGroup 6 0x179c4958d81191212b410d84f51b9a36f46c38d791b6a063c12d82f51042427c10944f581260114256821b26ca113410284f50b2207c41868d390c9636345488d7e8b2335ec5488d8a89eb35d44e9909328990ede32587ea862709fc639809323ba19048f5806517060814a4b849b037603b420c807f0bce011464486c326ca12b4189868713ca0edc34e86ab022a192c1e1839505e21642189c21b1b26024c8ee91eb00ca2e0c20c85e70b1a4cbc27a84e90c7a178c30485c5072a36740f8831304e2373a189cd391b450c365448ab7014e2784189830d06362aac5618afd05ba34b20f2c09323ba10642f391110c9207924e9cd752d3a20846d841978126477425084a30832179c3248587263e59fc81381970c191906320893a93934194a088300832f1c3c0cb91a88c8331cc03280ed0126477420c827f13922e0c102804516f619b437592ef0a5630ec320873f2d3e5a741ca86cb13a62ff437d8bfb18bd274e0f88dd48c8314ac61d873f072a19046d1473f8bce192c39f90ce939331cca4b809323ba106403f827f0bce12842958c3b026e08140228547147e192c9b284ad022a11544ed86ab13925a7c0a9969c93932a9c4a141378126477425084a3292e10642f391110c92161c8138267257a183468a8301014e27d404991dd014e192c2f3860b0e1e04da1dbc419076e0ed427a84471c12191a49dc27f019d1fae20c85e7263e024c8ee849b0376239c39e863d1a3e1634134868706ea1c3c49d878c80df1fac3e4806e8c83336456040ed84fe03b40674545883201a488585450216274a0f2c5871706079461f40ed84fe31cc04991dd0c8201945c18205292e106403f85e7008a3494a608c8909364d943eb8455022a192c355869d072a0bc42c883c3139213d422380ed0c8d1646a609497083216443158d509a4b31cc02280650c82024c8ee8b7b1a4a2dac3038d2b82ca515a692cc73012647743208065008a2dec20c92ef0dd619b45c185e71a3e18342a289d305624d0c085935d073a14aca5d4b7b88322dea5c1c4190b0e34541e186eb170528c6307901b2931280e05389e08c8309fc32080ce93b7181c9b28f6f0a52115435580a713b628c40ce8a028c8331cc022827f1a4a1924102864b01264774250849f083201fc2f39497147e14bc9b284ad014e3dbc217884d20a6190422a86ab2d4201e4553c0e5154d3496639807f0a8f10642f3931f012638048ee4197883216342a38197187d1906b5089da826f106498f84a30e4e46a439f858d0a8e1b9c320802b017604da66ed1a923b93366579875515e932a63d99053263932861c58517212d321e2f38649263e0fdc9c3933513c5321627d83c298e7034413fcc8504fe321c6394c9987fa49ea13fc421012a179c1fb8cc704fd321e004807f190a025464c8041190d32660048c8525d2108404a85e7285e0f241fb8ba900d2110453f4c8599ea30a40668093007a3214643c419079232ac3614c858bce024c87f92e900be50bc1e484411542442a13fc4190bce50bca2a827f07ed31ce00b8ee89853005c5cec0091dd12dee70384a5088a54025b8c4f707852d6e125861496b34c9c7b24aa180d229fe80096a304060ac42324821843a4f2a3ebc5e7263e0fdc64487d6829b096c17a814c8663212c42e8e3a829b087c0a683312a722082503c2f514fd22ae66c8d6a909f041c16345118a224e623ebc49b1bb60eaa11dc2971a3608ec69587b28e370534455469f848a51c2233d2ef11390cce1f591e70c1904ce24c8fcc802f005c19995df1d4633e400b833323be47240998043048e4d1cb0e8ea313a23b6c2338e4d1f9a4e2c5ce44679d463372199c333109d005e00b869e850b56143d2416f8376409c8b940179d46005c0b784991f9a3932107c2a70d561c6c269416f9d463ae40b78333002e083c14283e9808a5912142c7e3075a3a8c0b78333002e083c0678edb050a014476580351f9a12141cd879a850b321c64283e8841f3a8c1cd8ddf1c0a35a46508de700a200d4107808f1c52119c3d2929f1c1905be00b83331d46281c75183ad0bce377c6518ca1012a10847e6820f25ae125424b8e291c4e48bc231935313c6116454b944b237e38b200bc3331d4605bc8f580170fae0a1475196571b65005e751884f1d7200f49f5821b02b6005a0b7c0ab02de033a3ebcdc315423caa0b7c3331d462d6401e96451db62d6c3eb8ecb04b605bc3f14b5b9d460ccc5ac85e701264b5c77c4b5980ae101c7518e0523a638a40f88e431c19005e01d8057011a3a8c1cd8b59249a1ef4765818f04b6005cb5d80d325652d6602b808d1d460e6c0b6872d1d96034c5bd4acb84924ff2515c03727ad138602b84e091af1ebc6144869a22640cc765433381320334199869f1f9a125c24c84950bce025496b84211d460eb42318cf919ea3be422c8041245e0eac4f18b77152e3c0428a8c0314551d964f1864b0aba15b467343338eca066c34f80991d460eb42f388690666081444283d911ae4b5c0658dc31f9a116424a846315950cce11880390bce19242b195e71ac21bd43908dc91db6053c1c58297014242f41994869a3661d9675187650d3e36a46428c87075a43e42b78ed9235e36cc76d8f251aed1f1e08584688ecb1a7c75183ad0bce1d941ec90f9040a2214b2b88d725ae3caa3b2c0511d46) (q (ReplayFast.packedGroup 6 0x2f7c1888bc08c93087c76b46439db63b7c6668edc8357106402f827f007e022488581ab021607ea18bc3171db5190620c805f04fe025c8a285908b8b1b443c645c1803a53122c8c09719b9119e3048467003d15866c981f51dc10c4e27a831287c32c8c58c8309165909d65f3827517010cb6223802c863724841f08a1c862b0c541968ba106362ee22a3c0d10a8b4644008451d9436278413b89fa862b289c5068315140113d647589fd14120c3c4ff443590c2271c57843e9870a31121dbc91b2afe27ba198ca370633294451c8a4e86273b6c773851f050d0c3620c862928f20f0a185c4190c52321216ec1792d490a1e5fe8bfb18be1d545fc427f8d7a521a117c419292e24aa0f2cbb106222f420d2cd1f04d2190a0cbc3850702190a09cd1a9027105be62e8c590eb22fda09bc9e12a5a2922076c0ed163e0c645d9831117a503b61c3830b163d004607680171dd231cc04985e7083247740089609092a05bc32485871a2a241c09b8c8682df31cc008809323ba125c2f3946302de09240af87212af6065c1828197055a0dcc805835e832f0d741ad82dd201505be49d8c73008a03b476d827f00222214102809323ba125424b85e728c6525c9ed922f1b02278c9b289d1072a2ddc22982a720090046639809323ba106413f85e7002219242c38d15120e065c124963522e60c4ca3c88050ac205bc24d915508aa04642e0889e832f31cc008809323ba065c5c1806503c9065e32484190bce161c483809323ba127c2508197026f0ae415b8b2880230044076827f1b2d004613f80cf026e31cc008963501da09fc44282050126477403295d50b2213d4297831f073a04547b78fe11286249456d413780220a1c639401181da3ae46398137045e03b413f8885040a024c8ee84191b0200440dd849b0bce24ac6398045006a03b476d890d0d86086c186931d0f4a1f9c0d289271e7d069601a94f6802331cc04991dd045e360413f813701da2214102831f0a9200d476d8331076e4c743d287d30fce004414b81a4876f3b6c71e8e691ea6281a198c03504360c3498e925d0f4a1f4c008431f96d643a49b2430d814e0c32008c011031e3cfc757871b1e810c3673e8e3d2d6a39a209bc22f00ca31ccaea80ed04fe221410281370c820594538830c826f31cc0228c7300ca024c8ee841901da2dec29586eb25de1cfc09b430d93a20e544ea422f845e24ea138c04b08164c7447980b0845f31cc04991dd0942128c24f80ed04fe22141028065292e57542a3964f0c9610d409bc9d1072a3dbc56040ed801231cc04980ed2c1201fc2f3841923ba125409b864906264c7cae489e2826f31cc07683e9127604dc13f8d8f026e31cc04991dd0bce03b4a4b806504fe01fc1028495092e5824b508045245e0eac4f1853108a61304a25839521ce18349978a1904e23b1209bcc7301da0fa463980ed04fe04dc1028d9d012658242f3946303e247746c08d93045e0c34325831f1942368a18fcd891b6e374417a838b072a2aba09bcc7301da0fa449d8c73012647742f380ed28c63604a4b806504fe01fc1028495092e5824022922f0756278c2988b7708a61304a2583950152439c153860d0436163499784f71432441c12a813703e6168c1388ee7200a0c7c930827c826f07bc1ca8ee11da21f8c78c82f507162aba076c00918e604dcb1a824900fe024c8ee80ed02de0c4a076c93b01da09fc6c780ed1d7601fc09b859106610db638e8612866331cc09b96350a5e03b413f820500ca5a842a282872c6a14741248a8515de10bc428879d1096217475f809323ba0c1c2f38617008a232c5bd85490c0a0e7437586f10b522bcc56d8af515661a343a8836c850f01145344137826e00220a6c6f1060104de03f8c73066247ac0a6813703c90536639833100fe03b413f85c5050e36ac6d38d7123d6360c1db8da5029a36ba143c5c501da09fc143969f2756397a143c0ed0b8a31cc19882870126477403f849b037610642f3892b0d850a1e04991dd093606ec8f58485083201fc2f3821b12560edcb50922f26ca11341438d391cca2a4475642879cb60a1c79045c581da31cc03f833123d6024c8ee827f1b0219041ca85c51b5e36ac6d38d831b4a1bec1c582f5043e2f4c5908609179d171603f83310c8231cc04991dd292e126c0dd841901da1714361c093008a48bc256451d8a3a3b122e2c5c51d75190663980930832192c02287d68b8b086cb508eb51a723b12198c33101da09fc6c7433198e601fc1988197826e065c0f2413781264774032813717050cc60768ebb01da0cc4b5094308663143c75e40ed801201fc0768591066105be2f38093083a0fdc24d8649263e05ba2c8cc730bce024c20e83f7093606ec124827f008a45bc0679497245e57f2198c00904fe0cc46cc827f18e603b4b1a809323ba0c4c1028331292609242f3804528ae45bc0a0852f022a1b2c6cd94331b3a07c4492894286630cc400445458a5e522c566433198e603b4b1a809304fe477418982050a5e3dbc1988dcd28610cc6b1a809323ba0c4c24282490bce0cc227ac065008a29a4049854523b90cc60f7948b28ae0504022916f159a4da43658943085e212c42e892509650c4e20c85e70c92161cb3f4213866210b2076c009062631cc32080ed04fe01148f581e501264774242841900fe) (ReplayFast.packedGroup 6 0x7242a185bc81e300448da856f008e013400b8043014600fc0d081690e42582448981bf01e105a60b48010834300448da856f008e461400b8043014600fc026877d0bce06b4384872109963cb448981bf003e18240d08590837f258c02ac2e500a906861fc86410b1e06847ab82991c3906b600b8043002215bc02680a3007e06b430481e903f20e5430491b50ade06fc1a28055003d07a62b780471226007c0e482e502aa29043109204835b35947a2867b0dc2258c2cb8642834b182400f834508cd03c601481c6809b03c400b8043014600fc008804d012a247cb048d650c123a9a026c01101e247ac8c291b52896011c18880170086028c01f81a521f21c84b0484c7200606b43048087009906b64788eb11e7a3b9c17a88ec834b00440788169883a005c02191b5008e0c44051803f02d21824026808703d105a62f38d650cf61b8436981a4809b10742f3801f038a1a944958029032a17ac026415585660b0c10340f1802203c402191b5010e43e2078c311002e010c051803f0022179c0b48609003e4614b0f8543035a055407891de835b1c243908a5b1d31055600880170086028c01f81690c12587c0148311008e007c3d081ad095a19040aa862d0a523dbcac441ad802e010c00880a3007e05a4304961f00524614188801f0f421a942f38351067614a47b78455088204f483083f70c6206b44f98b531fea09d20d6d4cd14962b020b4c311002e010c051803f0022179c8c28f4502d202542108fcd25de13046b241699a3a086cb4186e72d064614a258d1d04361a8c02381690982132c263830d11e20fdc0d09475055a4b6c0b79587029e145a0d0d68314c6163c19981a11ea105a639385291ede1b840b740a380fe34d201fc0430022005c2f380a3083a05a40d6864b11ce1cf44be825510e6347c31e8f8513c634c430a85430b2e086c33d830121be0b6c0e3816b007e0f6418a85e8835b05a400885e7035a00440f481690146157402c86e5296a0acc1cb41ad9d06184a0b4c0a3083a010c2f381690c961cf4439860c82d3028c00885e703d20c447c2856d035a025402c9609296a14cc0b48fe923d6184c48f8fcd060a09140d984f902ce436c1894169814606b404a960903d20164a5a80110bce0c447c2803f0086005c8f58613123e3f34182824509364614a25857d02d106b600885e706223e140664169835a345c86d816909ea168c7a8457d99f6298a2b6c5e7062218322aec0a3019a004420e8043002e179c04983f719e20f820f4c04307b246d400840a38bce07a432580a30c190db653186ad063354bc90e40a380220db401f831903d2192c02185e70aba15b40d780a3012a108402c87651f9a00b498f857d10e5028e00880a3063115f637591a9089212921b6c3190022091c0684319a67207a602180171dea005c021836d002207a412393ed072a0c64ac3868d07163b2410f86c286330db400881e9048e179c7c293ed0ada15741ca853125ba1a3434f41e986da00442be803f0c92091406681331f9a1bec8c28cbd0976179c3068043002e0e540f48ef5050e561c28b8161029e0c6237dc55d0ada181c67346e79eb2388c73d8f3d04b641e45ac41a1829e386c7058ddd03423792361cb330eba2cc234fc189050e1ae487390608d1b179c7f0861286db1a3400885e706d91a360218011002e179c1888649048a03342978f6f072a461430681e928960a1c0aa46498622179c30946418c82385c1108f328c8725dc31f4641843e08d470541559c461fbc0aa45179c36145c70c41559eb23d747118f651dce05541fe82988bd33d4470b8fdd1b7515f600885e7062219022a2d46f168114d6231889e80875a1c02140a3848e0332021c5450022010c05180d08087010c00885e90832179c2be85352086469229ac0110086179c29a86419f0a034229ac0110afa17a42b690e70a6916464be81a48afb0afc20c85e70586525c134932a8a6b47747e685348aa32d1c4ab45479306393229ac0930199010e2a280428617045c44f422f82f61202065d41b18b1010e00880430a6a34c429980cb0022010c12285e90bce14d43078613005e1c74385830b045e1a1a185c41908ba126c28090ff09fe008418545358196034400895df019e525c37243e189361ffa0dfc2e50d3d06c614d81b1037e213a1b6c56f1f090c7643087530eba2c02065c36d0022010c12285e70622184c385831d0bce43fc7e6809301950db60088043048a17a42f3809723ba08bc25084a32c0646a49ca836c863b12942209184862315bc008430d946a29243b18a1a8613290423242759486300c6f441e598ba316c3aa8bf6808700442a391df008647ac0b240438a8e00440f2947f23be024c8ee8043048e17a420c85e70e0605941ca852f0c82128c2b68a311f0a119c04393af1ede18ac13a41e5802207942b6854723be17a4aef80cf292e16440b241e58a8e024c8ee8011048e477c20c85e71f0a183c37a92ef0c96119c393889d0c423fa434492ed0dce0c340f2427584ea2ce20f2c5e70c1e192c1ca80110282066c00b85f30c2e033c0b2813122a2441c297862b0c8607941f085350c922ebc18e8bf483cb07947b987630eae2cd45da831117a90796184864907160792184cb31164e0c2458e453587c21a3436185350b3a1544436857c8d872f6c1888bbc8d1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21348298d99210e3c12356c90907fa10ac42690531096121c925869fab820bae6c890871da1095e02e8009019a034404a8257079201045f5965484af034434f805d06e20bac066968f079201fc020949704ae37d2175c0cd0a1e129c1e483fd085a214442488071082139c12a84fd0792584c5d48095008209f40f596a30a5640045a882eb035e0ee234fc3710d3e0172273d35d09ce441a352c47718311a7e1fe8cbe8cdb5a844554649878e3fb42ab86a48c5b017c221843f143e00b22a3c2a90199017602e8efc895b07d48bc962880d701ac01640e781ce25121d7c1f509590c5e338968481cf2b740748aaa80bb0dc402e83170a8e3bec6cb81f50c5a039c2288453022a044c4a2898f040a188452092f727da11944dd8edb134611cc69e89af12b613243244315822a044c4a240e79df6365c0fa866d27da3b6c08a82370226039c1d783148cdb3bec6cb81f5040a3ae4119811501cd18b677d8d9703ea14ac77b850d15de290408d8113135d1806800862c8a8f0c5c02e83710d3e0304a2a8549172a151c2958e4d1dee102c243850d121219b22a3d45501820f2402f8045012618042a381af036e00b4b5190111592557488583928d3f0c5c1b880c1173a21a472645918a9e4cf22a3d3eb0a8e061453040e795ba251454480e714050c5e18b80d089f314ac1e48c1c862f017418b8591019a50bc22883c920be1a9c66380952b4a525c92384f88b230c5c1e483710a56164218bc31701a10ebe1028fd906450c5e02e8371062e37cc40f8efb173a100c22c8c19073a021c6258ae70b3e0ebc6a08832862f0c5c6f94669a59a473a18bc23900820eac2a490a92a1a1eda170c355062d017602e86690d3e0b82352c0cf2b820f1c9e1469f878e3fb42ab95c1008a4f0c067468d890e495a345d3d1272d12c6243850d0dfa12c2170c05d05c20dc2334c05d01a10b866cb9657173901761b882e10cd21a2c1ea90a108164ba402e955d0aea3ae477f8b791d9501761ea932900be3fb4850805c8d17017c97480c107aa428472e8e8508121a2caae857516f239a2345d3291fda0176049804120224004016805d2ac919b692c8eca8cd30b8485080c11c9a2e7475c92811d95180610d82371c263b6a11dc14f047517762058d128b5b0f542ee96a3285e4004aae85ad270117762e1938085c32ad417045919dee143460e42e1819a0f540208601074a0dc4154881f07aa01041d2805905be1644ad2845120be159c2ab8549094e166c3348c2f0cda228c43d8b3d04a60c1c1708e191c5a328c22c87190d0e2eec62686d5282d0b8601b92fd0f6e141c2fb85fd0bba0b84380466da4762eda334c3d50082016404a905f0aae170c04482ef022e2b24160819885c31a543458bca85bf0b8416f80888c03180477b464b849e2d72300c3710a1a1644295888e8b2308cc11c8e0484af32bc309411184b2095c088912a8b1f114464590c719190dc67878ef90b1e0dc42c886008c873fb499496130a76452a2c8c5910c86366c0fa8b7318764fb476f82371dbe366c08a8113062a251405386210c9306cc86f89748c87366c75e943b1d9d1906896805f0d4e442c68c863180be4004223862d83725a8a2c8c0c10b2118061b88f0c8b1f034477c83710b1e1804309c0cd09f30f2402080951752106c27c96128c033a8c70d88811ec63aa479c458f8012033420c805f07920efc2c6827f008201fc3008ebd195e163a300c041033634a22f4c3c70b0e1064b3786668b7b01141e393db1fda4ca49ae85570b47047413a4599a472075a1b8cf0f06e23be42c8ce5128523b3a2c7c52b187630721b8cef906e215b6004855d88360f1c03283bf0b0a570402293c28aa308ccb5742a987aa0104154437181a2033477c804100120f54154d68f17d5014e11c85db04be10342dd86691f8e405c820924527de18740ea939100a60dc4154407b80f640041e04529a43612da28bc1eb069913e69dc83b889cb07d412d84ad84fa45dc40144678e563eb4880431595123fcc4ad41e58e9e316c18a81e50ea23fbc62c445f8ad61832150c56f05410c563a78c5d2a0a408c18a406f806a01ba0f2c74f03ca0c5618a8cca87f3097411089dd21710fb60ad849918aa419c067872d02f202f490743ebad821d1c37583f683f321444248897108207e2112c25d06a101be14b822509221e6c17a814522421f6403787d486a317849f088990c3d0cee2cc855082df05bc19d87630eb631b219dc16f18121d5c6024333949a292217fcc2f18661d44618414d829a0bfc04b83f6862b1d343a382ad0cda1b32189d44b23090c46210826719ad010e0218c28861b0facb3f42db8082312207cc49501f10b2eb508bd88533124c47742758d7a1d9a008cbad002109a624d920a802f126c00b41f9881213920f4c0472d79003e046800e83b3185c63440e38076038a0e4c5f314a506fe16588e4835b0fc430041a58022592a0b4c3c718c5017602e81d881472a549d8404d87da418a01fc2c3057e09a46af401781ba117a008c0170086028c01f804d0e2a192c0088c6502d106860ed863e82d30044026864b0622179cb4180cc81e33b7ca198eda809b005c02180a3007e004402680f123be0d2c1ca40f1809a005c02180a3007e00442f39185008e15bc078809508423f3497784c11aca45b40d28609068a) (ReplayFast.packedGroup 6 0x9f41408325245e3f8c54f4325a8ae050405d8255094e5a34022841b012a17ac26b804300ca525c9b2844d2cf24bd41e1845d0d0e4dc4344916f0c2a1764331861f0e9e1cbc1b38a290a1612cc25c86db0e6a0c9437f486987fe086ca6a486187fe3aa2427c25509cd20de9f584468dc71b8c0228c56906700cc582482ba3e6529a3d0c5190f4120161308dec8fff117469f47ef8cbe001c3a78cbd07d614c41ca816e8dc726ac0228065012a0f1c7f693292c264d742ab8451244e09d4230802d0dc61bbc21880e08fd7525c20d80652206011c04a91851c3e4a948de83f72a5e166671a82b1057a040c2cc47dd801a43aa2f4c82f0cce0f1c00c80210d7a0e9451685e88483090451547d79726363a3d0c5131b951e6e5e1894c8efb3604a8190fe8ecf0a9c2298b7e8d4b30bc352898e88634ca40ad94ad059249cc9589213004610c23b2cc0321ed1d6622c88368eab441c16094d08df7587c4338abd153d09a622e86fb04d11d1eafd95cf003659021b8c6bd06e11cae956872a84ff134cadc827f21cd1cfe2898f0e8e5b260ca13472b98064452393d035065117d62fa842e8e371884862442dab3a366a1c6c42d10961ec41c6470d917a1f8a152c357055a0a92381c1531b251bee01183c2844f178411346cd8dde1b32197c56b065d053618086ef029917d686485f48dd7143c47e93068dcf4dc4af340f381ae03ca197d1cd147d08f637e8153047a0cba372ce79008639da370ce550086395a369c3c71fda155c99480930cce17a40dd82748d9b1bc41fb46c38fb6262a0d2c2550aea0692356c3c900be5574358942e8d3f16fca2a46818f8655ba33bc6fd0f6e1ed42838fd32bae52f2029c053221908ee01b823a87270ff41c946699cda0974749466580721be2324d4bf19a919060f886688c2700b434081988bcb08e4029809c8b9f230c71f8c408b5b1cc411245618cca010c33140538f6e014c3d7455d83e24a52212c38b07f10f9e386871f04ea1aecaae432f865e173c1f390d1084907e612f81f88aa3054437b912713961ed41f3955e865b0ef49dc832c8a8f0aec8c044f9813e1edc28394f0896b4f3413e800d22b62002213c04123a60f24a17945500be15ac22a843f0c5a0fbc1de43c1858229fa1c9c4012b0104ae12f840d0bc208844ee8f890f7a04aa109c42d1096413442e850f090e12d41098141089a515c9b2821b21dd0e362ef800328ed0dc635d83c085fb0fbc29d908085ef029c5a84053900e225c7d280528517138c14541b385720adc61c4157950e220c00694e0825700047e340cf8f2a0de43c5405d82b60e4c17e924905bd001e06780071a8a0dc402e81b3008a0bdc02f83c90182417ca17815721424ba41c685130b5a0b7c095439382b60bf4a5692b106b2040c5a7412b983a1324a2b824d098e1144183826d084e04ac2cd8d5d1e9e43ec12d8392884f166c6678e951cde43ec12e83938daa2db45cc957d17350e361e482572991055e1e4905f285e1a9c02f804501260e345ca867727da055c0ad80a70c622294aae910b0b29055e0498045285e0f24316905f0182017ca2b81af036e055c01696a320222b241c9955c871b024c022942f079218b4b4a905e85ef06cc0228649000e01741b8851305ed0d8ea3185ed0832126404993ed2206491c64580f885ef367c165c42f109a414c8438f14836703442a381b301a2001c6a28613285e11441e4905f0d4e331c20c8cab019a025492342578a1e3c1a0d9c0071e0e017406883710a1e13e2095c25f170d001e00380cf80120172003c00704ae0dc402e94550a92033c0958ab525d20ff428993831d66154476a412ba85e11440228093228a59549f683fd0a2651542a493830255055ea179455079200fc320412ba8aa1524a1783c919c634f432096af1da9033e003805d187613e2003c05d019e0022001c003000e4c1a067c257008a19242ae81b304ae01140ab855d04ae06cc1b8805d0a2608141fe80cf049a515c5448b510992109c2f29364819f0dc402e82570366157428983fd0856214444b884b0fea033c20d949705ee01fc049815f0256109c49693830e3215249b28363152e0b2c9f08981294d0d8e48484d1090a0842095c37100ba095c0d9855d008a144c1fe842b10a2201c42580cf040a2bbc298812b022a251217bc37100ba095c0d9855d008a144c10283fd2d4210ac577884b10a221340678531100e414c03c812b8256055e10d9347268904ae3e988d9094e0264544827d0506029c126825506c60b544f083070e32441c1c68afd02da20ac3ee81570922035c095924b05ed0c861938321140915760678257036601741b8855d040a30ec295890512122bbcb4f84270bbe4c1a213d6a11b7207c46d241b38366033a175d5150c322a020d9c2570d5a0dc402e83fd0a2610ac426905310a2225c425904d008a4fb420d93db292e570447a84270d3e0bac9c194f10a924d9422684c928ae15840d981eb0d86367478b811300091b0e2cf81f5294e36820d9d097064e0c844f081b3140915866c985610e811a7e8818093152e4d942a4855f0bee439ca79442788562134829884b209a4fb4ae0890916a2029c51a84270d3e492c95794f08d3f3b1c6c88ed11daa07d4a428327212d109e484804527b6525c213869e8d5b017461d83710a561ab4ae083fd0856)) (q (ReplayFast.packedGroup 6 0x34f402781f50156044476e8ecd0e820ebc3d287ab20a6095482687d3100e213488394f105064c9c214816d064e3c0c81e90848223067c02780e71a7a01140fa851929da425c4258851109a21748268661100e414c175827d00f2339467481111d8d067e0cf96270fc64f240a0804f03ea039c12c8ecd0446177c3a0811301ae1e9411e904d089a58ba12cc19f2d2e4f2211ec0331ec201e20cfc04f01ce2df475d943b1d99013ea4b8065035a024c0e080e72baa013c0cf910327da0d8c11e8ee11da21f8c17a8259264e42747868f190ffe5ab212cc0e70bbe212c42687f520a61f7410c419f8382067c7828b971dc108f611b82231e69067e02793c9028207043e78f04809f06b40e080e72d423afc01a804f033e0704768419f80ca5754a4b8419012610cc3f682550a92441c9b2845308a2322c92384f7265d013e07381c11d7e013c0cf8f050a3208f20cfc1c11dc1013e0e08ebf2d420114183803501ce08cc0e08f051a0e3b44681851929da063c2198259212e212c42687e70cc2414c0cf807923160b3c02741ad801226b4a4b841b00ca06b404981c101ce17cc21180452baa0c940cd93ed0fde26ac2ec8321259e212c428884d209a1fd444b9053210e0ffc0e08ea30cc6039a259d613065a3f8c52f4321822a4fb421180e70be6070432f81131e2e07d44a280790f4a1eac829904d100e21342178ee50a1608dc96285f90506256c8c480a706410c960e096a10972039c2f981c10846197c10280652baa06b478b8ec30b22273c003948d0db506b64d68325096606b425c8f08835b070419284b303363a8c07381f51f0e0ffc967884b10a241343fa8897035a3d22259c61f0336070475180e703ea53b44258851209a1fd444b84b307fe198e0d68ed08967070478b43258846039c2f981c10cbe0814b5083250a5630ec577432589660c9478444b381ce0704b5080650cc608cc25983df07fe3c5ca7690c91f2d12ce07382330852535442582550fa612ca331cec3259e070407396a1084617cc32f820511b23b0c94887e310a2201c331821b046e515c0ac8eb48cc7039c46c827d04aa297c76192910fc517a633396590bd116660f793cc8383070485b45819ede2d420e0c1c1135915b617a8128838315b40e090b6878f044c49c41c1801207044d682a3ab8201149ed86e28383002415180450da60f1c0e083a48547002407385f3008a0f1c1d385670aae0e9404984170503047422a85f108820fda0d6cfb129e21a4441e94a70322330c2c040e7801226b40d680e71b3d06b685b80650836039c03f842300860114b4682810fd606b498a859907864044331845108ca48e4ae241ad8846010ca4b841b05021fac02296450ece5a3403280950bd6124c4d581ad254a142c29193652ca20e542a491fd2d6646ac0ad842f08ba0c0c42883c301da1e742ba8dbf2d3a169a140c42300860114b4680650836525c344856f230a477c12382a3236a4614032841b292e02542f582808d13108c0218da12d1a1a2428c842f10961fd437d46ff917a361237dcd9127c2363a344cdab2d3e36d4334c18f043a57da18ac1f510650b2e16586e081cf039c4d643098cd2097c12d8f4c8597097472340e780ca039c18a882f06121cfc1654309a16e0c2418a807f292e1bec1b1809527da1df48818065105e039c21196ad0226045422e8d3f0ac21a2237dc0e7216e0c240328315105e106ca4b96a10df61cfca1846fb840a5a8404a807f084626ac2498a2d0bda4d9491090d30a46044c08a856112890c5685b80450612039c20d809500fe108c18a873f0db657049f687ee8db7108c37196a1040a197c0038ea115dd0c5685b830901ce019420d8423062a57049f6865f0226045478a81f5128a188438d814d14be1a263f9897e862b42dc18480e700fe108c37196a1040a197c18a430981ce0c24ae081131e2a07d49af86888613039c0328309105e5a849478689a9da3c1a184cec11da62c1c78d40e780ca106ca4b807f0846010c07390b7008a5a3434486730ade461412382a396d659e415183c3087e0c2443346898846010c022968d262a019420d9497012a1a242cc83c32022198c952845107ee119427b9239017d198e0228065012a00b420d949726ca198c8d686db2ac91666a4b804500ca106c04a9227005a1bec9b292a50b320fda37dc0452d1a4c5420d9497012a46b47f191810db7056c3aa4689ad1a0814b5084230a5630ec08a811312850a8e55e8f8d0b2a071c0e282af0d56091415146638756494c016461f8a3250c225cd28f259d039e211804300ca106ca4b809500fe17ac85b80452d1a039c3399185236a477c123828185022904310871b220e297c8b283052a5e44c47c6805516aa0f0c576845d26e10a068c2856f083602542f58065292e1bea073d0b72d1a011421180430836525c03f96a1040a0a0425c8f09135659140d692a50ece0454291866301cd12e6b5080450846010c04a83251356124cb2281ad254a1d9c29193650cc632f41ca91ab270a2bec5558ac315fa0cac7ef43259d9a2c1c75d4281a16e5a34b50828129da212c42887d3100e0c9413e8255096701d488343258846010c76a821d1d850a0685b8281220e4b3c42587d300e90a061ff968d2d42106c04a85eb0846010c032949700fe0954434962b1096214442e8807112e) (q (ReplayFast.packedGroup 6 0x96602782591d460a0c06080151cae0964200804f2702152400a8f1b01e23b52141c423009e00540018e21039307240664259809e069c00442579e5208ec7aa424da85e5154b51855f00f507e62cd8015009e069c0fc4209834e3d9a0fccf6b1c42586c79441c1a3960a9c2299352802b0054080c00900fe013c8e980030082108c1e4805f198e50bca2a919101520dc4228855b2c420334079807b2d46516caae83c10d5901ee1e48041038201eca128101055e1654356407b80be55741de918107de01ea00ac0090846013c03f800300820f2402f8cc7285e51541b8845308a2005455a912d0cbe02a406693ed01e6001c3a783950d9614c40b782090e9a151caae40f38126105c977832d07ee1bbc21840a9812a106c2599314802b013c001942f28aa108c03f81a70392033407984510792017c1b890fb00820b7c0d68ee3049a02a426584c903ca1cfc00a8b51177e0cac62d41ad809e000ca179455084601fc0d381c9019a11441e4805f06e243ec2ab815f07ce32c40f28015035a14c20f2c093198e017c1e48041082e42041de83f7244e1bbc8ec8431088d0726a2a8cc700be0f24020809508362ea4b0982a907ee1184913945b0b164764b518447022e209452f40f3809e000c0d381c9009e01fc1e4805f06e251542a481a703ca0304a17844d0082093405493eb02821f8c0fc8e4501e639220fcc04f28aa15241ff81f90466214c89b8af683f303c475941e5809e384c0af821b170a32c20e4c04f28aa50bc22883c900be0dc4211807f21f615246638041019a025420d8ba92c260aa41fb922703921ba48ec96af088e142c26f41c1a77249b450f41a7a8aa595417e962c833f0b443fb81a680070024001804f2322474c0cf8f091e0a3aec1098ecc8007067c0018f06833f067c02783c90082108c0e0809903ca474c98a80cc83cb07040cf80031e1e3c6c12b81e48383067c02783c9008207e48e99315009e07e48c891d3033e000c211839303821b847888ec31e2e143c0f8842b10a2201c4108ed48383013c0fc8423019a0f2482f81c1000609640a094570c0e182c1368283095e2e42141c25f059509660fc804f285e474c0cf844d232250cc7868ebd1d9e084e0f8866883f3067c001804f0792108c7878dfb1e36095c0608015085e001c0fc8e54838357340cfc003033e3c1c0cf800303823c6c28c81e5885e212c4ee8ed28383067c02781572106105c8408575000638e41ff94c7085d069675e82271d9d067e213804e80f70abc56440038846000c0668003034a067c1c985f3009e0f242118fed265200542a4844d000e1d3c4e2852f08565abc03d884b04664134aac86f503ca428475d41a58006108c0d280cc835b1d3c00341a5833e000c1c985f3009e0f242118fed265215242268015000e27149c18f4b00f733b437b92c70436212ca2b885d2cf9005602783c926523fb402f84230cbe1a7c2d5807b0e25000e02780c1033e000c1ff9597034a3e0a001c04f0792067c0608015000606b44308ecc835b067c02783c9018200547848003834a176c4308ecf0a1e000c65b41a59daa0e347884015ac2615d400a8e331c1e356c415938e802b584c2ba959b085621444248897108200542ed94a70c3a213c708401588562124420884b0fea385471b80910bbe4c1c00a84e6833f013c1e4805f082e0ef422e905f2d2a50ba0abc3c900be105c1de845d1fda5a54994401584aa0052073c5050a06126c0cf404f81ce3a8c0278d9481e3096c0ab8fb081cf26b421181ad034a034402780e7050603c410981c1085e212c82682590a923ec46c84259a2060194aea9497083602542c793648427013c2898d9a8383039c032841b012a013c217884b10a24134403879d03823694119854f03e2096413e85a70bb209542ba83f716e2441a0e0c04f01ce208c6c740f1809e1e84217884b209a217407384230a5603c46db8db504261bd40e0819b054507062cd85f3040a190c6d282330a9e07c45758a85073a029c25440f1884614ac02787a1085e212c826828301ce088c7d888230a924d9422681c1050a3664435870301e10a169b2841b00ca02549e4962705ee0c7c87f86270c46441c9bd83c28383013c6c741a5835a42dca4b8065012a013c07385f32baa0a0c0d292d7145a17649b285490382142c21785f510961bd482695830bee3ec40af82371b61070604a949700ca575451693650926106c86984cf0d42057c0e041a58506013c0738285085e212c428885d209a201c3ce81a51b32363c1758d932c4e1c32151c04f01ce0bac15186ff2c4e36c2151c04f1b4906962cd80e7084608cc2a781f104b2169c13e85d903490a160278dac8507013c6d08d9101ce4b3c4288897109641341ff82231f620974a53859f29a9096661b80e6835b108c068804f1b3a0a8c2de419f893a1c9a027d0b70012013c4d64111822a2ab2027c04f03ea4a3c0d6949700ca5754088819f06c61f8c07393ed1a7a440c02781f5012617cc993842f0852142c1ed83dd07be07047678edf05ea051414287408383106424996ad21a6117469f88c6833f067c08a804f03ea070410280e70be64d1412683c6833f044403295d5009e045402293470436070410281f5035a024c07384230e82044c3d29053128a41344268561264e10a474d83df1f2e3af2088c0e7033e) (ReplayFast.packedGroup 6 0xf3e8e980c886a3103c1df967100324dda130c2611f8a5aaa170c3eb18650b2620783c5198a011c5d193770abe10fc23282118582165498d41e598de03b477341b587a256c203bc03500ed06b632d8527188d067e29082c880ff103411481b480bb169496493c0807b002c01e83b31c9e031ca108d98807b37d4005c21100fe0b8401e800b018e35bca208e45160e391a005c03d081a0f2c20790c3018e478ca20800b04be01746cf8b0d1d82012c2cc405d84be10342ed805d171a368c6cd873106a2364202ecd8f1d7a3b14025955a80170f2c7f6855726521144005944123c6103c65590c3018e024c29096a9035a00bc87d8cad25de1bbc0af80a7072a1d9c0768ee31d6a2e346c9403d8a8e0a0c1e7803d19ea10bc8f190a126523fb40b48423059611442ab823321f607941f7819f095e0f9c190805d1306438a0cfcfed0a92067a0f2d0a10126105c97781e4879f0f3c2a3419f833e0c82170c07f0a9a0b8472580c71ade15ec2a680c707a2160a2bdd6571ca10b862bd854d018e0b840638583822a5aa401784112186024c24983f70a42423c9948fed08a2588c87d898b0dd240d408493d885c350846ca82e11b3515ee1e8854d973a15342a391e30846176c141825f00ae18942bd82e120824e6c3de87c10f7e4134403883526a2116c246848321423fb41658549046617f44cb93ef282a0d9c892454d87aa151e141942105bd01fe6eb85471bf6474c03f454788c2185c2a3807f0a970f44a298cc1276214842d596a68a8f37c423094410b0637aa170d5432081000e00182e08a3f000c442451980062742289c00314e113ae00184ea8293000c0a4450f8006277a273c0032aad12e6001949e8967000c6a344af80063b6a254c0031c55126e0018efe891f000c6a4448d800633ca241c00319ed11860018df2888f000c7064433800638b2218c0031a9510be0018cf88857000c7bd442980063dfa211c0031df910060018e2487ff000c71343fd80063de21f7c0031df10f7e0018f7687b7000c7c043c180063c021d9c0031ded0e4e0018d26871b000c7ba437180063bea1b1c0031ef90cae0018d42864f000c7a1432580063d1a190c0031d950c7e0018f2685fb000c7ab42f780063862177c0031a6d0bae0018f5885bf000c6cb42d180063caa167c0031e5d0b2e0018eb88553000c71442a78006328a151c0031d090a0e0018e4c84b3116428a8c148423084412c8df5018e366478283151c9d0966108828304b2185c142c40f0126342c0228ba3078a4ddc35386bd2772114408584650a4206b4b5485ff202614f4017865d27da44b491b87390e0a056c9ec88b91a421b443c7428385060a147778e531b3a015cb2b90eb2a9e3c32142c283050a392c1268d6e850b48d418a8d948507031c12ccdd704b201fe6b1804b081a43ac03f87a284b3375c6fc8617246a37c403dd3b1285e5154a2d853b00f65a8a12bc25d075d093602886348423000c77b80031be6000c77d8e4d04220c546cb421180063bec7269235173a185c0fc8eb900be00f40499455079209342af81b703723e3441b955c83f3000c1098eca8393318448583ea835b105c24983f6834f342c5d1804526ee050eb3c85a280ef1b040f9854f00ee4ffc2d440b182563b4203fcfa5100a02c2004c4990011013e22795ac8013056c268400380064ad400440038286108c027800300863a8c0d381ad00fd069e75180030286108c0278043034e06b60608dfa80ff050c0fc8423009e01fc00180430c2e37840d586e4834f050c0fc80030c2e108c0d686e48013050c0fc8423009e01fc00180431caa00240d38f068287084495a84230006010c02781c902860024108823900fe069c64c8f028287050c95a82108287084411c9279085e013c0018423008601fc00481c9034e142c02f83c9221611841b88069296a0b1c10880c125d2147c7828f0b0e7a586c26f8ebb0fc607ec0a196a302c60bbc76695bf117508461088423009e00240e480c10006010c03f81a7210609641e4842f109a211412b852b1bee37b447c85df0dd50846211804f001207240608003008601fc0d3908304b24ba41e48ca5194e38c4217884b109a413442282831c5e14ac70783fd183a23f41119383091e53c41088561167215342a5848d0e9e0944183866a8507030402f83c92216115c1b894b508c207ecb51810f090611349c985491f62383a12cc04f000600249748423083242042ba81c90182010c03f81a7210637e46f581f10a9e215c217425780be0f24885845706e252d423081fb277e5a8a0d3c05f07920dc49748041195e069a104c42102f6355494341ab883242042c6805f0792442c974804101263fb499482750c5a06ec80093f9035507e605581c98846013c00481ad00be0f24001910b0392404406680931fda180499441c98012013c02f83c90006442c22e81ad06e2108c03f8299019a024c7f68571248d06b6001804f083242042c692e90792108c02180411a510406879956501fd03ce41a83b2802b4ba40d340038202000c00a81ad0011005600a80038012000c0278ab5084601fc02083c900be331ca179455049a02a41b88451036e516c066912d27d6557404980f30c610056211804f002a000c0208259013207e41ea9381074a15242268ea30392095a0fcc099009e005475181f90411)))) (q (q (ReplayFast.packedGroup 6 0x28441e98aa124dd1af635e88728db70a3414782ab056a326a2c7c8cf0b1e234a35ec74b061a0aec7ff418b85720ad40c595d288bf4dc422f8454815b01048e985e70086025c20983f7093216444f383d30d7a0aac15b80ad228a2f146a646bd8bce010c2098591263e28fca294689822a160a340c44d14210a06b3c828089c71a2403d44478c465ae2221c1b711b90c7e11c8223088d0bf617e81f1063d0cd619a84e2816b011404984130926031c290908f022a02d2095c443088204f4aba920e80e3012c01981ef23c201c205ac081016a28b4b1b90d326ca0f44350809325ae17b40dd85210926198c79d86810e4902d601781b3078a5aa2040c093082612645e683f7016a17b495d857d0d7a1adc01f898b0ca6194480c407d80fa284404b808102551ab6290807c8d03194c69088b90da2537a333d0cd016b104c21b843b016a4ca207cc49907ee17b42be80f9218d198e0af93ed2442134a2e3d36502b64aeca58852324424f240e545bb926e24c42378932835706ac9749654896b4bbc233440d8e7a1494206446b808a342c235937688331bdc3608c3512024bbc812440d93f2458c1f8883b0d0214121ebcc6b1222033212fc5ef1d2d055e9378663014504ae50884130ca201f405ac03f152d01fe97480a280fb0f5c866405d8dee17ea029c3c900be10641de942f087e491a007c0530156003c01e809900ba01f44f380ab001e1b8401e407da8420b7c02980ab001e00f404c805d236a51041e284b480a75084055800f007a0264029866700ba185ca2994410a9201ec2dd8f15246a3bc2007c12b00fa031c190807d001e129c21391d3173a171c1b8407da842097c16f800f0256129c30b82d32cf61b92007c07d0256031c03e812b08460c8403f822302564284007837111262e7203fc3210846088c16593e11fae003c441807f1d3a31fa03ed4211b3e01f405a400f894e055ca2a83ef0a92121c911800f110501f6a10825f05be129c30b807d28823654b328d9c816b50846cf825f05be31e409584a7081a02346c78233008a1ab46ca839b2cca36741e88a8f265215242ab811d2446495c13a8883090a121c7d288431b3602d480b841124211ab60228d0b081e0f140a185490776488c2ba88831086546a095c0ab00ba1ab409589e70dc504ae35680ab00ba50846b1812b05bd1ab6a1086670d5a1b6a029cd6318ee31ec0298d9e8dcb36549da8d9c8257508409589e71b211b8e23086e182560c8236dcdfb1bda50846b18667081a514c2a480f08d5b04ac6c88ed31f4e16ea333c4230cce1182198c43b06611a7e34f84370876304a34fcc3d08723042169c045286a342c0d393770ad60b4a348c285034d1a26020926f0a96050a335c4111f8519a604c80c88cc70f1422e866282870f149bb8143074d199e01b8c670641198e8968cc48cc319844c78437135d198621c898c8c9b104443e91fc80ff0b2c190842300fe2e7203ed44100fa0b22321c04f10c621aa03fc07f06e118d68b891528c5b53a437e89a686db53641b64467808e119a30fc03325390d461e28350835751fc0d5430d87e20c3230ec40529ad180606380428bff35f402145fd8b223d122f1c58b0bc517e62c592648beb12849ba45e5915e010a2d5cfc90085165650a80428b231934021458f812e300c8164319a0ea0c620d8c28d036115f62298c8a87cf100c6004271a9b2219a130c41f1aa1089e0238cae801f103400741a5888615f2066d2ef0e4502c6a258fe1064501f6a2083e680274c0442d885f243e1f2400980ee80bb033402e807d044e567420681a480fb01f405883cf1bf502c62ca805d00fa00f46f580b11ac6012c6f6840d04c102c66fb8487081a023430b91d3198237ec6f885db0736211c3fd80b080fb01742ca80cd04e2163c2c885e50b1e01f42c8c617198255ac2c88eee8b1f3aec2d58ebd1d7e185c1e98cc128a628442c78eb684e301742ca8deb1bee37e42fa8d63006a07cc40282708beb37dc6fc861707a63304a298a111be2163e2c9858e844f04ac766405d80ba0f3c066859500ba17d42fc85fd142e103403e82271da6103411380392cee3b5a2fec5f9142e3aec7628ec11b1e176c37b8031157641f22fcd45323a615242dd812b1da517d62ca805d007a0f3c6f58a171bfe37ec2ed86f71bda2aec55c96aa81635aac6f6405d816201722f2c40d044e0a446c8407d9b3201f476645ab8522363a058c5ab2ad602c22d5c12b1d6501762ca80cd1bd6097c02e8bd71ac501766fc83d328a615242d593731bfe1b0402e84271be116ae6fc8dfb014659946f845a5a04e3efa2d1c43d11f6308497790250e461a8c1d14599a872113c089850d0eb1165606682cb076611849d683208b235a6482044b59b3a48d46ca40cd819a032218ad2ad1a350336253800b019a0c5430b91d328a6152c2a484b50b763bc482087bd0fea470c76944b58b763b0218ac037090612342f291d30845033606683151d7e2f5c6ce4315862a129c00580cd2ad6363a066c5910c2e03341b8807b04be3bbc7d487bd0fea4f8476840cd894e002c01c840d019a514c2a4825f03e2049425a45919d7e185c165807b246a3ada2c7c81f182d162e20980428b0724a421c89228af7042c232454d92d610e44b2423d81ae08f22a3c405174d0f9e0238ba3078a4ddc22e96951989) (ReplayFast.packedGroup 6 0x514c20980ab084e152430089e702ae24ac50885910bce00ec0718ec91d66205c54d40e38a9203c466d8eb7147e51f48c6403b8b22179c2268c951bda37c46f58a3f0736015c8bf881703e21f8c57087bf0f8a00ec07191ee82af37d47668f051d7603c60f8928c80a702b406380ad28a6152400a8053157601fc07881ab02ae05140c58ed31de21994760418b815a062c49a8eb325a61edc28391591dae285cace8ece835718146fc418b9d6e19247644185a97e1eda0a2cecd1e0e24d477540f1815a014c2cd80151755014e05680152882014c6fc8d05030a1812029c0ad07a6514c209801500a6194c0a2818b01e208ec00a80ad0826514c1e98653142211342a481ab126a3b5c28d86f70876168a0d5cec91dea344c7d8851b0dee0f743b440f1815a00bc020801501e1062eb118dfb083237fa0a2c0ad0ca6514cb1183d3082600546fa8ecd1e0e3c2c12d89350d823bac5c4862b2101014e05694530abe510450886a70a920f4c0208413002a02ac0a28053024a062c11e8873035608ec209843d007e15248ac8b3d11fe3ec476b81af07ee13c466f91a90d5d08f609285d9035617dc11dced31de200dc37c41aba89e22320c5c3d30082061447f9144830b0104078c14324dd014e1e980ab007e514c50886a70a92010464a8ded1bf613f40788b3d11fe101c0d780531be10516055803f28a6284435383d3008233f46fa8ecd1e0e08e449a8eeb167a23fc0d78053828a014a0c1c1130479051693785b509d21b8a079d42b1d7502d60898da2815b02b48f6804319ea0c843698b9d080e015c05a868b05bd02d621183210bbe428445482ca815b010c1b8832104b634ec05683af05bd02b602183211a76096c211837123da024c0d58b9d080e015c040d17f01e24f343df859f01e501c6242956f031e493c3cb92ff0916034c36f4069a49e44ca00ac00f002a01a424d80c71b42044c0388069001e005424d8081018e368408980ab1e2e0a1405690c0810301a40078f11002a343c24d80ab0102368408980330d1e3bcc3488071a8823b0c0388ed4810301a40078183093501a600a809300d24b5c2f6841d0376582405580b519ea10bc1908081145a044c0368115028a1564a1582ca828b4d9419084230926171c33187e3095e540c17a822b028a1e6a040c09325ae17b424981bb2c120b7c67a842f08460c840d59637145a2e741ea93650b8e198c3f18a65095d01a600a80ab047606140368015008a024c055830d00d217a41e881b30ccd01a6055818500da045418680150102012c034818b1dda101c87587a31f4a576c767418b809643ac479872c80d3104c03683c5195601a40c582ab005e34141039070861b2c240c2c0150156061411dc6e50619061600a8045012608ec0c28413018e0f445478c7918fa33ac994423b802a02ac0c280c718f231f46cd811501021f8c0c584e11b29062e209804501260f1468593772a823f84228857d152e262c29f857a830b005404982df07de06ac5ce805708b24d4441d87c307de102c9cb83208307031c00a40adaa9e3bca00acce1001e005424d8dfd1a1e02b4a2983d309c63b54779918d126a05041dc8f1a815b003c00a849b1e223304779800f222620ec3e1917f1da900560558015019101f6b2b8df0802b02ac00a91d3156a4ba403e87e3015a1ab455d8157006e062c02b809d0f5e1be47d2919b1d9d055e6fd8deb07c637c2056c7e308c20b2c5ce8c0301ae0e6c02b9187064101f602083d5074a114422693810ace155c2a48ab5012e01f467a8461085e0b2cb5686870afa08ec257815d1465005605586ef015a47b4209945307a628442a486a72a821144a258015092614840c196a90b2a00bcb56818508861d0c8968157049e2aec47186048887412c40841859e3a1d9476b401587a6284420980ab030a00542f38595097613242c783f6802b02ac0c283d32a822844a2584130fc6005440f818b08863c346808cff1e26300c3608a2512022a8a221c98314d5062e776812523a900561e98a1128a6010400a805f24de40043188089024a110a056c6ef094e025c24c80ad23da104c1e98a1103161484b54908f005e28b20c5c6e90bda025c055818b0afa338c68685dd1a011bbe2308c97192a37e4209945307a62844353954108a2512c6ff90c70d821ba4377890125ad1bbe2308413192a325c05581851bee260c28a88d5152e29d2374c09709320fda35ececf09c23b22302cf151da224d477745358bce010c2098591263e409c43a416789aa059a013c021004e216226ac5910bce16ac1a9860c8773067c30296a8861b01143008115008659ec2ff85e70826024c1fb859109aa0c340089227077214d4375852d113d14d6021967b002201142f3841301260fdc2c884970a6a183435e83c526ee12ec2ca44d5a8ae180408a85e70086104c04983f70b22135437586e90c164d92374c043008a4ddc5f0967b082616442f3860d0ad61ba436882af18551bae220845e8dd301149949377086e1e5444f8ad108d1135602189e30e2a149caa0839d09a91b962f380430826024c1fb8591098a029c96e43fb87f60fda357c41307ee1b8c4398f9f0e6e1294224802d13d61abc53946e3a4de0ee49d845358086104c2f383f7097a1b8c24a84c10a691b8e02184130b22179c1fb84bd061a1304aa685948dc3)) (q (ReplayFast.packedGroup 6 0x118424d80c1095e087c0a9844f05be044c0198241173a014487587a50642178412e825a843f087c190424185be5a341b88257064108d625784b9046a12bc211844f0cee0902142c49b29d2108a11ac4af013212e414280d1046a027c3db889704c50a1621393c484c7126c5ce832123a618741b8425f812a3aaa12dc7bb0fea48f4077423d83de00d482987e924c508ee1ea945883e754a4163417d893e05f20eac41d093e423c8fc406988460c8427580688357179c98f8a3e8353367c63e8c790bce28fa0cec1f11b1d062e11c85508307177c11689ca82e300dc0a88634828b1c842609185049504ae375889e8247010c20985910bce158c07ac8731f3e3112079c043082616442f3863d120e51a2078d00f06f61792071d5031b020fda06ac48b089e14a416c40af844212b203bc11300ed02b600e81430209029e226861e811b05442278fd5224d02068818d4f0d0d01ee21d8af080e3161c1a8405da8963f849884057887600ea029c5df045a41f2025c54f03e608a47da4049849e02aa01dc51521d900565778fe918b1003e007803b0096126c0248dfd00a6005416980571de5014e007803b093601c4024c03b001e0124007803b0096126ca2989e723a615247618f1701e23b52025c00f0076126c78d80531e2e0f44a208ec300f6368401a804b1bfa3fb42a481ef1daa08cc0c7959f0fee4902025c03b001e01ec6d080531e2e126ca208ec31e362a643d987c920a61edc283823f009600547848113089e59d4ad380f505b206a47798f11033a1f8c50b96471e3e176402e407b801e00ec24d8071001e00ec78d80531e2e126ca208ec3002a08cca2985491e1200e497e87b70a0e456478f8a172b4e3c42038c0c71bf9014e007803b00a636840718ed480af00ec0078da100960054784849b022a044cb2b90eb0cc23c443d287a30a1610443dd8f8f05b22452029c00f0076126c063800f00763c6c6fe8053014e3682029c00f00763c6c6fe859b00a6098c7794053801e00ec03d849a8093368401d800f002a0a44784403b802a02b4209803b0092179c2c8805700a617fcb3d8ebf1b3a00d40f7804b00e22a4c77740578092014c0568057009616442f38413002a01c40408fcf0f46205c6994081802a02b4024805300ae17fc038804b0b22179c2098d531d6d015e01d8d9100a600ec02485ff1b1e02b40f8801500e2365402b84071c8501c62f3841301260fdc02285910dd64dda024c049007602b4040808d00e23b4c78a944128563b02038c0ad007601240388081011a012c0228015015e035407981231d663b448c58233151e1e943d18549209a20c48ac94391dae285c76741238bbe1a5c69d917f25023af43de8ebf142e41348a18ec481e73b247778eb7151e07bc12d80350a925484acf40d581e63b32057c0ad00760124040808d00960054a208eef1da23c1434b8d3b22fe177c78687bd028a41348a18f18811b36446cf8d9d1b2a510405740818102023476980491de2101c02581f5161a4f3a046c081009600ec02480ad08260354046812b01c63acc2a78fcf04661e943d1904d0bee45642ec8ed70ca6205a046c015015a0124038808101aa024c209812303ea038c0b8808d1d8e34f425a876b1dae194c0a28c311d9e10dc2868c5a811b4f24b138141011a1f8a0b8c071009202b437b86fd1dae3b1c0a296270d7a1f8a0a2c6530315048e0718ecc81ab038c7644081807602046c840afa502363a040c03b0092365402b8d9f080e096c69d8080814f00c488781f519510236227818280e3012401d801500e23c1c6fd8d9f2cea3bc2038c14503562aec024803b002a003c04680710096029c01890990f5e1ecc7d2883120a602bc1cd84071f524934a1c86b303860a249bf83b126b20dbc0ea82d708b620643cc88770fc215fc0b885390a6e1e5c0918814815f42643d987c90f5e3e943db87f9009602b400a8eeb1d923bbc75b83d1219a063c28592ff089e0c540a895a7262e0b6430f83dd091203541b480ae814f0054056803b009206ac55d814500e2104c0468df51be237e46f683d10ca243342ef80a7142e097c6ff86f7022a113c0898993131101c60468d991ac636446c78d9500720e6c203805725a61edc3d787f91f4a01c492741ab809202b4a2081ab028b012401d81451bf606ec6cf41458076012400a823b047a0a440a2423d809637c46f684fd03ea35b211dcd631b2224d46ca41bb961a4684778418b882610320abc6c11375029e6f8883f1bed01260568053002a012468583c526521a9c23584550d0a1b4a024c0ad00a6342c1e293290d4e024c024803b002a51046ce8ed11e2a3c1402586971e1a58c40dd8c2d014e1c8c6184049815a00542cd8053009211aa095c0151d9a03cc6cc4049815a014c00a8049014f00bc68583c526521a9c0228093082611540a18441088e0eea024c0ad08260f1421e850b00a6342c99486a70b3600ec00a811508aa055c02496311fc2029c69d8d9102261982024c03b015a0f14029815708264ca400a8d0b0d4e115421f83bd009204545568d911b3e1a5c6cd40a7887e045405580a7048604ac51181470fc5055e00a8ecd1b32038e69d84e481572cdc4a88477167d014e670803b815a010400a80530c0250d44f38427007637e475f8ed10cca3bba01dc015015a014c2f38041286a) (q (ReplayFast.packedGroup 6 0x4bc3c1817902a610843238087010a1764ac18141025a09e410d842313521182096d42f025905e615691850c0e563a0a4d42f0a4611a4075871901d20e3c3a78283060e0ab402083a507aa4d4c02c96a502a615ac3688117039a04b620681d881d703a415682bb00820e941ea942f26a60a0c02c80eb025a148c23481792d4a054c8c2856b04061b440c383870292181c0de41498e2a0afcad293530ab615ac87384d3055a01041d283d50da2095c6a78148830f0ab402083a507aa4d4c096852301d60a0c02c81792d4a054c2b586d1057646141018715285e3ffc0c381e106ea030405f824b28c9078629181ed05fa0e620c3c041074a0f54075812d0a4605e4156935305060164b5281530ad61b4415d9185040650bc3c4839903c20bf20bcc12d0a4603ac257942f00820e941ea935305763ffc156828302f20ddc1c0838506fa04bc3bf818702a61084060864702c2560a0c3c77f05420aa2097c0070e2a15ac2e2412d878203ae02083a507aa04b2074c041074a0f5407480eb025b1d3c1ca85190ac232f45f78c05010a11f44c340eb81d212bca1793530506569404a83c101d6097c2348187093217d414d812d230a1c542ad856b0382134c09782a905a2180c05e83f685a351940768a4723790aa6303878901d904b614180590932030412f84af00820e941ea9353012a054c003842113b21dfc0a6825109a603b4096920903810a6e14180590932030402093530a92569404a8a21099e1c143888715028204b4b618687072612cc87b82a684bf05ec2498523099e0526060816081d70f04a17935305060254075841f0926209c291928b052256ac1fb40eba85e2e74a178469078203a402083a507aa4d4c2a4828301d605241b883ef04be001c060878304a2021c0dec08504f105262578041074a0f549a98549050601641b883ef04be054c0038a571f2a03040de40eb895e01041d283d526a61524a17828306e20fbc206825f0292295c06080eb04a22caa12fc043230a126c32082ca83db07b422c8bf083db0e341ef857717fd07868c28041074a0f543c48783010e02141cc81d908b20e340f882d083b32fcc4c2847d17d905261ea828300b202540a9800708423e5406089d90f06189c37483f7010a052425f831a837b09443178a5c81d742fcacc839081d303a407583c10e325144453818681d703ac02083a507aa1b041b840eba85e01041d283d5050603043a78cbd08c215849a98c43008232f41418561018215245ce8371024a07645ae849b0086108c0f08321037a177c5e580eb1351078655d864a81d301041d283d526a61524a1782832b4a016404a81ed083e124ca3980c1010e021484883f70bb214f41b28105005a097c0f0826b0332010c74d8627053602c4178822f08060c9407482a9064e43dc21540e98d8226ec5e580e918850c961928433085208844d44403980611821b2c41f012a124c1fb92bf0a12148c31b82890e9107b602083a507aa4d4ca1782832b4a016404a846900d207b450742d582de054a0f6c6b7197a1a6c38c84cd1c6a5b0c873406985060304298871928a201041d283d5285e11845ce83710fc6049460183ef0922100c1cd803701421ebc41891cf0936010c03441cd810e129c206840b039a29bc23e8a6c839b0b541b2966d01ee12342418b9d06e220b43cc81cd03da15e47ff8ae48817021c0428279133a16ec4a089950d260d9413b89670816530a206cb9d08b20fba205c60716ea18bc30b8c1b133d09e6205840d08e211bc4a3827912b910362068477169209e456f440d927e09e44a9440b8816103423e8ad904f22d12206cae904f22d32205c94104f22552203c321173a0dc4165854709350a0e007828287c7003c021801287bb2bb4a0984af0a2613d21dcd31b0422042cae09226876311a46118463103e0ac433886cf2b190dbe48183eb189d098e11c826286d3003c8e98e5286cf1044290854b20be2844228829121f50d461108b110c390cb60078e4e862b196c36485d685a70b4c1fb430d8bce16443068595073a1332169ca3d051213fa148c67d093a0a2436c84fe85131274b4d42859ac637c4a408df884c7027c7ce931284af48bc39d8d0884831b9c0da42358a421b8210fc6070879054e32f8006809f0d9c36b86950fe2202c3cf88b7116a5054399870108121a32009c2830766013c0a9801300b2126c21185db00820304230821f024a054401b89a90142569c2a487b70f5e0fbc3fc8fa300ea127c52f8255274a07ac190918f112a4bac165818d05e60d3409d421f8fc6035c0a3848b011e0104227849b00b202542308163024a00dc05095a70f5e1ecc1f7950b0f92107c5ce80ef07924204087832d011216dc5114013809e126c16f80d10642004c3f19627043d004e0a9804f0936108c16f80d1064234ec04880450066044c22780950916051c16c80130f9a1f141f785070ff23e8ca8580751f6222549f08b9d220e15240c682cb00ca16f438d802d048646da10fcb070595054e027815308c201140608a6905be1f8c08982d90f961ea486083710b7a4aac5ce4153824a449c3db8897278a109c131404f843e08d425784610936108c14288831112113c0a98fa31062210c7e9862d0962013c1ee848b07de142c3f1807509be0304943872f05be115c8788255220e0ec45ce421f846a) (ReplayFast.packedGroup 6 0x12aca04836c805b47fc2fa808303f608ec8c2802d14c646dca008251069e0d0c3c740838ae2432a016c5f503f647fc020802d2a5e0b6c0c982c701061b1c8654083ad9e54bc8c2912d06322d5c14e82510e0e0db2027c28300b20b740fd85610e7a297c0bd820909be021490c90b3020a1e0c4ec867d027e54a41804007a85e01a4000823b230a0104065800701120eaa003c069019600048c282830e9e001c39e8b67285e005c001804107e217b41d580dd0a16013c04282830e9e001c39e8059296a1084ad2809501061e3437a84b501a6297c0bd808704ca42440f940d382c62b8406982a703f6147407d95291a45034e21184eb225d020e141842101d2034c08291f7041205b404180f589d60c7c25440e980b252d4210809505b606e431f80fb017604fc117814c809f0a0c0018017000208ec034942f16ce4614065874f000e1cf402083ab0ae203742f785ed07e20164a5a84210336569404a86b728025894368877b055e165c31f80bb23ee041401681af01ce04e40b5830708460c7c59788e116c2237c58d804f16bd039e18283dc81bb1084ad2809510f203a4a7580e6819750bc14180690842000411d91850006025429980dd000e3dbc62885711fc2033407a8ccb019617bc79640dd8506000c5b38533285e01a421080010476005cad28059012a52d443c81fb01ba02c407480fb14be18dc26f40fb82c62b8451740e98bda0fc431982db020a13fa06ec04105060254ad2800100d20eac2b8855f042902263a78abf000d020e2308b150fc501a600780030025000602080010749016e02092e70d36268404440018006016c14183d5079201a40bd800080d3003c141800307aa016c009804301822aec12783c90082021403482af01ba0cec27780e880d3003c1418003002e004c02180c11576093c1e4804100b20254034808281d303a44aa8b4d08fa2d12074c0e912a611dc5a440e988e211bc4ae40838806058c4f889ef08e211bc48d957913ed0006007801300860a0c060842306420b2c2ef8091000215741b84001800200e420082f707ce0ffa02dc00f0006004c020805b075501a608286132165016e14180c10086093c55d80591f2a099400b800300820254ab2802d16ce0f541e48085020a0c5c02d86270c5e01a48a880e080d314ac52e83ee80b7010c02d8283084202548fb83f110e62afc2788fe10675016e003874f0a5e160200bc00f00d20a0c06080030026010c00b824f1576020c160804126a6559402d840302c60eda034c283002e0ac402080690082170c04383a880d301a41ea80dd8da21a6c1d54083810a020c034c2c505820af415895a50082025408083a8802f003c001801300d20a0cad282c5002e01041d5891f225901a614184210476461416282c10562000cad28041012a50bc1d58fff0ae214ac368806907e247fc6f180dd0e9e001c07487810ef2191c07580fb035e03fc44f40fb85062b44158823b00820eac2b886d1000614ac06081630506016404a835d241203ec44f40eb8de20dea074c23b285e01041d582832b4a46142b880030a560ac4368806907e2037416291ff08420af402c809501d241a43c78f950182243c0838163020606bc1ad40e9ab4a0b148ff83f100820eac8c282bd00b2025497784b507f60c14224802d241206bc1aa80c102c503761418421012a158407a40698506108416282bd0562016404a83f7218e037422581091f2a189c31d80070e9e0e5c0b7400385065694020809526a650bc1d283d501d20ac415e82c50006158465e839700d2440c8c2855f21ce03ac21083f7218e005c09640eb85620a0c15e83970ac203ac3a6853105a903ae16282c1057a0ac4075406985620a0c15e8397008232f42b082c1058a1524ad2806901d615843a6853102de0bac1b183fd059e19041ed406985620a0c15e83970582010402c8095008610840348f952aca042c1b2812d800e14c4622816e80d30b0404a9565020d000e03480430e9e03a416282c1057a0ac402083a507aa4d4c14195a500b2025400180c10e32514474d8007025a04bc7fe8abb049e0c1404283570f121e1419d412f88420b1416082bd05620254881855f21ce0fdc31385ef218e3e5406e946d063104b621080950d52402c2af81b121ce3e5431383f6800703a415e828300d210840a680430e9e4d4c08180030c4e18dc003817f2155000e14180e905620af41c8842100860b14ad2809507ee1ba424b84950652030412981c102c2000a081c28305620af41c8804300b202547ca80c102ee040c128816103ba000a034c74f01d20b141608041074a0f549a982832b4a04b42918153230a1c542ad856b21ce134c0cc805b018201a40b0412d8e9e03a416282c1057a0ac402083a507aa4d4c14195a502f2054c075d23904c103a602083a507aa50bc9a982832b4a016407482bf025a03ac097874f0292054c0bcc71526f90526a178041074a0f549a982bb1ffe016421082dd04ce3444060864707e2559c95c412f80820e941ea8cbd050603aca17805926a603a40968469055a0c2a075c28300b201049a9942f01d204b40758530825b0aec04a841f296a124ca33818107ee142429e8105216600b433e9565230a17c2075c28301d60304a178041074a0f549a980e905763ffc15685490e9e1c641c7852308d205241c0838506fa))))) (q (q (q (ReplayFast.packedGroup 6 0x485c6c841cd841e10b20bcc2df0332030c6b18179085a36620bcc2df0332030c6b181251b36185c20a81791b46149c26c8d9d1726363c1648d9516d2473a0bcc2df0332030c6b18d9b0812185c39881cd1b3a2e4c6c78179059215dc6ca41cd85be51040e64221ab4e366a107c15101160b7c092809f0f6e1ebc2838897244615241078d95142e0f146ce8cc50fad083e16f85250bb60664202950b09161f8c26f872f0c3615dc50b8d9c83b3176c09289ca82f310240bc41cd9b1e08946c8415b85be066420a80c31ac636843a7840902b63654b09857502f322446c8415b89ae0eb422c83b106dd021e110808682774c8c7e640ed8d024c3a072c02d034e03fa054c1c1018a0f149ae80a9008e024c071c227028502a63368c9281270f14032804701523312037c03700a500260a48307005a024c03780430006039401780e30182056c1f6849903b218243039651039a26ac004865524bd038e03780430006038c217867281c701bc021800301c60394017802d0292126c1658321085e1f8c95293a313560fba072c06f0086000c072813b01da091c07184cb098600b40498cf5039a010c2178c91080d03b6037804300060394071845308a204ec2658149060e024c30a86110ab6158c2b791cb2a0605e416840e380de010c001802d008a0524183809326ca00041d291850ab615ac2b191cb07b2106ca4b93db01c6439c1fb91ab0c0603b41ca8ad114ce54449458a3b220d04ee0378043000601140169457018204ec9b283a50ab615ac2b1860b07b201949ed827e827700b406091df00de0524183892f022a0b7c1658113052e21c448e40e5805a01bc021800302920c1c049815b07da12645e69651039a03942b181d907ee18344d58d61017a1c242638a79204604ec18082ad1f7205bc1e041d980de010c001815b093259445e6842f2549073620d94972c8103960378043000600b4060815b23be147c1028149060e1264107811507b203920a4c02d008a0524124934701860f8a0bcc48f14ee2aa410985c8829305240164165870631120a4c0c3095d03964eb893d01ca2a9209cc37b060a0df405f40d38b7e0812037c0c3005b07342c580930bce0fdc03784a10dd2164422f8045039a162c04985e707ee01bc25084a30b224c7c0bc802d01a64d949bb80f3836648ba037c0f3039a162c04985e70b2201bc96b85eb02ca27240a481d9001e284a037c0f3039a162c04985e707ee16440bc824d0b565a0c09c8d8100dd093607981cd0b16024c2f383f70b2205e412686e5092e477c8e589c900df06643f18149020e0224097800f00de0a5c474424d839a162c04985e707ee164412692ef0de24b74123829c849b03cc0e6858b0bce164412692dd048e272414ec0f302f204540cc87e30292041c044812f001e044c464806e849b03cc3058d2a81e707342c580930bce0fdc2c8931f005a034c1248acb25ba16ac38580f300260932079c1cd0b22092496e871d0b56162c04985e707ee4c7c8a89269235214ec079424d8c9a43a40e682490b5658d401680d3012601149bb8122839b00b40c04179805a031c06941398b22179c1248247232e472c30640d3808605e201ec4a7007902960498095038100b613c8199014a00b40978213011100b6052802d04f20a0c30b826d2cf60814b50830902723afc10e8a7c814b0a0c052967b019502961268283105203a2016c279053a0294141967b0506185c04982a301a607340168139006a54cc096840f1a162e8c1e293770ab65acc1dc91748547084c065429d848e02220d3c283053a129c13c85f30c2e024c0d3819905460224a2096270196052411b94e903ea1bf44418831290203a42078d0b096a09b4097825d161e3f6454e42a384f20664583812e834f1f8c151829d0916032c047827903324a4c0748013094e185c0d342178466085a151d44104f20a860cc8089025e011454781ef006a15243f6429d813200f214dc0e9025e18740654279818e0a0a132d2ef2695098635180cc84bf10e421d8c1e84af118c234867105621b42129c591101d08eea259419241908d6267834b099908be04b8214842f488c11e88868147284493780a3079a417c2ad8275087e331c38484e3046a0c3210ac57d0bda1ba20fdc5df042e490c179818d296607ec0e341f3a92e0bba0f6c0951189078601c93fa83bb08e404f87b70ff248fc0c685071f624e942a48516801f003ca0e41d9801e23020e6c00f197507060078dd6837b003c6644173801e05ca0bac00f02e906e60078e768363003c72a419b801e39020ccc00f1add064e0078e58830f003c7474181801e395a0bcc00f0545054e0078e708293003c7244139801e39b2097c00f1c8d04b60078e668217003c7394107801e3942081c00f1cd504060078e8a81ff003c74640fb801e39d2074c00f1c9503760078e7a81a7003c6b940cb801e394a044c00f1c89021e0078e6e810b003c7304069801e32d2027c00f19a500b60078cb88027003c6594007881216b2001c00f0025000614180c1000208ec1b88041000615241d540038006001c1d940178bbe26a2003c001230a000c211831f000e2b8423090f70641001e000918500d2001c2178283047615845b3942f0842005c00195a50082016404a82dd23fe07ec027852b08d217d4041802d0ee618a43b7873716ae) (ReplayFast.packedGroup 6 0x596464f40819f9a179c2c880950012048c2d581450c1901be01680c880730b7c04083d10072368416f808100de366c6ce83c51b2a473c41c88970c3a3642048c15d0299020604f806f1b3600e46d080811b461cc404882591b29027e16f80810876027a040c2df010200e46d08199082a1964061843d1ac6149c0ce8d9881230b7c04080391b42066420a80c30122358c32c819d087a149c6cc409180de366c01c8da11b461cc40488d9d0332584c16f84150d82145404f843b20a2072204fc0391b42368c0378d9b0e620b7c0cc8415012a0b82048c08100de366c01c8da103320b7c64e86570186358c0ce8d990a4e368c398815a810300e46d0806f02f2367a037c2df007236840cc80c31ac606746cc852103da105463e8c7900de367c95294371b2246146ce82131b1d01be16f80391b4206640618d63033a36646c88081033e1bd4037408185be066401c8da10186358c1fc825d024a0504131918f013e363c3db804703ba1fe46c9830f0d0500e616f8199018600e2029c415093e05ec4064039807236646b180531b3a03c46cf8d910446177c048819905be51047dd8d8f1b2a475c3db87af0a0e50f48a18d9b142e368a01ccd6300a636740788d9f1b22088c01c82df0332105404a8c7d18f208541e883a3215215240c2405381e2367c01c8d9105be066420a809518fa31e402982150102483444586f502820482040c03905be066420a80530dd217b42f7859b01e2367c6c88223012a31f463c8215006e15746c78081044e011c19183c5022a1f1c12b8437035e0cea029c0f11b3e364411185df1b3249f46c780531b36449c0788d9f1b22088c2ef809105be1edc3d78507287a17dc6ca8549078a3312029c0f11b3e00e46c882df0332105424f817b02a2048437b880d1b4500e60298d8f024e358c01c81331b4603c46cf8d910452177c0a78d99205654d20a7c0f11b3e049c6b18d9100a6363c01c814f0f6e51da0a7c0f11b3e049c6b18d9100a6363c01c855d1b3a0b7c0cc8415012a31f463c94bf0a9259cc1e88a97074504ce16f81990186014c6c780f11b3e36446b18039029e40ac0999476829f03c46cf8d6305be194c6c880531b1e08a40f08133049e1bb2099c7e31b22014c6c7818f01e2367c11485df0f6e1fe410c82f51b261ebc01c8719026615746ce412785be030c0cc40538fc6066416f80c31ac6014c0a7902b1b32122c6c880f11b3e0b7c0cc80c31ac608b420a9441006e049c05086f70f5e368c7d186532b4e457c6cd816d2c62059c292873d0a0a0f1433783f12d61059e6ce8d9901e2367c16f8199082a059c6d185250e7a1e2c57c879082cf1d3c37b86c10d960f5a0a7c2df00a6066404a8c79029e48342908bdc829f1f8c0a78d9101e2367c16f81990bbe31f463c8d9b290636541e28226829f36440788d9f05be06640618d63045a235a099c2df2a8236440788d9f0bbe0f2c6ca8c832906366a029c2df0332030c6b180f11b3e364437a805305be066406180371ac5049e6c880f11b3e08b42ef9072824308b427c40f19b2206642c885e71f9a03c40b681330242049c2fe8d92824f066416f80c31ac61f8c24282f5029e049c7d1885b230a15bc226860d0dea130425b8d988243066416f80c302660b7c0cc84150bce16440788197012a048497783051b22363c10e87e31f9a358c0b38d9304960bd40a795e313d1048609985e70b220484306416785be066420a85e70b2203c40cb8fcd0e2e2e9405d85f882670b7c0cc85e70b223f3424291eb0266059c6cd8d990c1a183c37a821b03b206d412487170352358a0ecc5910bce066409981d91f9906d6061824a81e316442f380f1033204cc7e681b503b331f463c86eb23fd06d62c885e701e2059c307821b0c1a1bd40cc81331b3247ac6cd8fcd090a00246b1824b0e2e06a62888da282cf06642f982df082a06a2078c0f10ade04862b181991f9a364463e8c791b1e08740c781211b32125c24a922e824336746c781f10a92129c0048d63205600e47cd40f182ce1f8c0cc85e70b22364416f8415012a183497781d91b4603c409087211b260e5417a838b179d048616f8199082a02542c885e70c1a4bbc0b381d901e2183c3f18fcd094a43a47f58245036a04820ecc2df033207640618d6283b316442f3860d0e2e06647e682df082a02549778167232a43a430780990646092a0b3c7e30bce16446c882df0332105404a8c7925ae17ac43e8d9903b2086c0b393730a4a1cf4b0a80c30c7a140c12a8d63076a054429a809f02761ebc38b95391b25059e0ec8199012a0b7c20a85eb0bce1644188830525ae1f8c7e68d9118fa31e46d1820f048e09141f08d6302ce364c1ca87fd05ea0e2c505420f8bce0b7c0cc809525ae21f42c8820f048204866c785911b22367410281f114b22adc17a81211b2613544f0420f8332025463e8c79191107660cc80950bce0b7c43e84150bd63f342c88d9118fa31e42d585a507c236741028d8f03e2087454441cd86a20034312419d824a08840a882df039a368c0ec8d9f033a10e48da820e833b0b7c0e68da303b2367c0a8819d2882083e6c7918f1b2106766d1851b1b3a1b040ce91b51b1e08140f88afb089e512c56e419d9b46367436082df086e31d400a83130339073616f8151024a027c0e68a171b3e36749b983c51b2a)) (q (ReplayFast.packedGroup 6 0x7040a8844f0b22179c14184130042086c96e8d1d0c1e1bd4af480d5035605c40cd402182a2569c25681008027003c01c80330226113c141801307a20f14010810b020603fc0808051009602148cf81c103ea3cdc3d287bb19de0b6476f96270335008601c859901d1004e0078039002614340898283022a2632009c00f0072004c01982830826042c08180ff00e204042ef81bd000e0a0c111855d03ea02140238cc5028615241dd85f70aea1682009c03302260a0c0288599020603fc0098101288202143d3807303821eac7f6801b8a9252fa009c599020603fc2ef80510066044c025801328860212009c10301fe088c0fa85f71f663cda007c283000e2844a2983d30d4e152422a84410026003c081801b018e03fc87b81c08037104c2f3859507ee4074467400f801e00b40ee400f8506031c0e0800f2b4d005e00b8187034e004c00d80ff01ca070414194530a92082a00dc01305060f4c8da8085020603948c781c0802f0a0c0d38133034e143424380ed0505004e14181510265002e11c9222800f001c00b800b05060f44b3986510026284499480c880270a0c209803f00262a5a005c283000e005cb3983d10016006c846807f0749005e0038283009e00e41e99541002e002c508881f00760084a29805b014a025c014801b1806009c26584c91316064c8238188809f013c01d80a5012e015a027c03b014a025c00b80fb025a300c057403b819600ec00b804e80af0144395404f8506514c01c800b01d2595c083403b80ba001c141803b0a4e3f8402f804f142200e40348fe1002e011c1d0800b050601dc08580dd00ae019a03bc0510112064c03b81b080d30a0c01d85271fc2013c21b83a480cf03740898156809f0a0c00385270826131c0278069152d013e14180070826002c15582b5005e013c1cb821880bf104c08a8a112ae62a5c15c82ab022d00ee00b805f0506001c32996230076021c093403b8016041c14184390075017e02e80170016001c1418413087a0f4c1ce83a10366017c1f885ed099a4da4910806701060b1435b8b1280cf001c02f85ed00ba0a0c209843d073a0fc4266922100164ae49b485ef07a600e41d0801700ce023c0e58235010e05bc62282bd29c5021e04380dc811f0a0c0038413087a0f4c01c83a1073a002c38c828b113e1f1c912818d035e0cec047965700d6066a047c153037208ac096406b81ae023c019839b00a22f1a033d2210b8632f4a0082570e32112c9b085c080bf0a0c0038413087a0f4c00b83a103660e7402e931f0dd20fdc24a84970652017c34d85730da214fc15882af01c201aa02fc00b002e378c1418007082610f41e9839d26d5017600b8283000e104c00585e70b224c7c1fb8495092e01741e9803900be019c1d080f280cf0a0c00384130bce1ba401681c10b22278c3068011098a13046019185040a04da02fc017001603ecb2b810080bb104c2f383f72a82165409184bb0745005e0038017005a01748ee8cc70191017614183c5000e005c2098829005a002c01083bd2cb2028c0644017802e019c0524017802e0a0c1e28cc50abe011c9bb800b000e550402e8413195600f42be805f005e0464b2c86a480cf0a0c00b804726ee0f14662855f0016001caa0805d082632ac01083bd077e59648ba82750212019c03fc4c90b1d019e04b8451000e0a0caa08413087a18a403384cb0e3e245c71f8c031199019e1fa83f30506104c26886f3029e20440c9401785060f1400580070826019c994801680cf019c1df803d0b1a006c5c740678032019c1d39175229616341dd403d99560ef41df96590b1a15f200bc283000e01fc0644007830200f400580070506330433440078016001c083801701d1001e074800b0506284440f83d328a60604003859b0b26305c0834007850604cc0c0828328a6152450884510016041c22c80070a161454034801306d2032c0c990fb0362510438284970bb6022426882312a95001e14181810016041c0659441011206b40c98007025d021e00596571e25005eb2b8038801f08e4043400b850610442908493211e129c0098221002e02940e0800b07ee00b40c085ed0bde06c451696370b8e04bc445822302be0c0c00784391649005e04c8125044a0324141812f00261484508945307a6114422985490b2a07540d88c03002d089611080cb0506004c0d3818109c604bc0da80e884430a0c00984110a42124c84784a72ce65104a1b83d1034e060404481b1018e0d9c005823f049e04bc136825d11b50866637889b1889084634c86d0841f09dc569420ba1ee040a0f0c2830326285c06541a7834e03220eed59d0381069e0c081a7005a06c20ecc2b3058608042ea40df82f6037a0e4c6c10391073635083aa8393097c63a41b58bc209742bb81cc8353025420a83f6833f1a9440f958c833b0254335854114bd066677988a11d9101be253806f084e03a20cbc73d0ca622c4459863f07ea17b4082820a82eb03dc0ba418589261044847888b087e48da0bcc43f012a041481a82b900c226420b3c2952b850576089892882b700bc20b862304d2431a0a7c373066e053205ac06d016905162cb863e8267031c0e04127878200e40628192809b105404a83f1009a0a242844121827657e42d540f1a62210fc23296790421027e1e2935d088a105404a8497097a) (q (ReplayFast.packedGroup 6 0x802055c5e71576093c08a80aa81bf02bc06e85e70ca6028c21b94530a4e33141278abb040a27b406d9489184e1e1c171877b06bd037600380af0a4e194c0d48441086e117c9b884550d561a74662865328a603742e685d7049e2aec2c4820105ca0d7c58540dd822a00e41028c2729120572068c121000d032e4dc89bb0b3a26da057c43b015e032621b83a2815f003c0038415015e19d433f867b0afa0472057c007001e03240519453082a14b422980af07a251040ec8a9705560adc100956c815f003c065944b01722a5c146828f05560ad41cb8c45056e081cb7080ae81730acc0aa89710171032e00782648193001c7e685e709761baa063c3d11fda00a2051c0a30a42016a062c2ab040e536205cc6bb0d7219146378d58815f4d2c127835903c9028ea29967301460c8c9b281150052003c011888b241a58240b0871928320d4c55d833a8147003c00380a3078a10541cf805b17ba124c15c965d20ea02dc28040ad800e003c20a86530e7a065c05c80bb0a0a140c1f8810506c1029e2d585910bce0d2430640a5950a2a343ae8a8a8147001c0078fed07462d2c0178bdd0051026eb5b90c4812f0a1c04b875d0eae1d8c6074097812e1d6c3b08c70812f302c3a98c0c812b151459c409196762c5c5a18b41166e2ce426d8f30811f003c36681352ad21a1a044d23922e9021e0ef85b920b90216003800f082a148424982d28107011c0b3407f8bda051203bc6fd0bbe0bd4094888d10ca17ec30c84b680e70ac4903406f87660c840c1842280d3332c03487610eba3012034cc070ec631aa033c3b30a1a0fba031ce1d1ebe569c7ad4061937225142cf89b680bf37d46fb85991be101762b785630409016e00380c30051015e0c881be80a711b44a0404f928e11e44a1402b83ea37e2014c0070052031401c8113022a058c57085828053001c0078029083e05ec149849f004603140d48027007204542ec8021015a4edc09f814102d60ce436682fb06820cdc19e8dfd1bea113c6f6825d005600b410e8deb236a15bc21c86148057044c019895f129e252c4a9825b129259e491982750f4a43144ae895921822e7c49c4029800e0264027817b0526127c01180c50056009c01c811500a602b40898125005204fc256816b067a3c141e8895080a7001c027802b018a00e4018809b0f66113c0898ff6809f001c02780c50071013e08987e32942013c06b81252c5212b43d98f050f92029ca208ebb07a20e8c2a48c8e809f52843f1803123b60b62015c0070046009c1498141015a4eda014c007018a1a22013c007093e06a40bd841f250e1424026852506fe526a011c027004600ac014403fad4224e2015c00f000e127c0159613086e18ec26f402b800e0194a03819c8053003c003802304ce009c06291eb093e05ec20f81a90c76013426f8105276e04fc0a68159067a00b421b81150072044c4a84023800e05ec20f80bf00464edc01380c3005605ac003841f293a05ec05f8023276e009c06191eb067a00a4016803e8097044c01c403f800e009c943843b086e2cf2014c00702f60a4c20f849f2122527417d81d7004e02fc01193b7067a06a42f680c300c6009400c910723d600a426f8437087618fc2cb81fd15762cf2014c00f000e05ec20f80bf00c2441c8598671206a0a4c24f9091293a0bec0eb8023276e0cf401380c3004a0064062805323d613b4830802903fa2aec08a80390226256a014c6cb005200b6106823909f900ae0078007093e0a4c0bd841f0a424f6496b9287115a18ec2f6949d01220612013c00f000e107c24f817b21220a4c0138215000200ac0688045296252b436e93ea8057001c0bd841f215a52dc05f4027800e127c0bd841f041200b4022802b1f7604149db813f02b2053483282bd04ce05f481a85332652193c013402b800e00b4060849f041205ec20f802b017e441c03083d9206a4ca2015c00f000e127c20f91eb005a0fdc2f6891f02f642441498267007e086ca2b8159095e053411b80df027e143c01581e8807f0dc40038255005a03041d78038805b1184003849f041247ac20f817b21220a4c04c90ad04aa099c01680d1013203d40208001087e108c19083710766177c93e907b059612bc08e8455225a0a7c8938fab03f500eea25803a805b001c24f8209005a48cc01dc00101a100b6003817b215a127c1048fbb020a4edc09f803b005a137c299864f0f1a12040b5403b8682468a016c007001e127c0bd863b215900a608a833a804f18fc2d783aa8043030c0034017818a001a007c095000d002e11c82cc800f005c141800f0822008400580cb000e0f4c5089453087a1a9c28585250d9607240c940078042032c141800b0072044c08a844f000e07d44a28999131e508cb3c839d078a26ec4db90290b3a26e2005c2830016069c329819300720454089851b0cc1002e010800b005a16440e0818100de04941d691270f6e225c14d400b8506009c3299453018e15240e092f90f6e141c0d8800b0301009e1419453142200bc010800f000e0474b3c82751422512c1e98299082210ec32e898b09fe140407e90608043008401391d30361009e01381c10042003c2cd828314220784226818a804f09e4010c0c9050600b4a2082a10361005e003832c8027044401c400f800e0cb400b800f0072004c01683cf005a) (ReplayFast.packedGroup 6 0x4732029c00f000e10543668139011e0df40a68053087654f2025c04b072a4054581807280972d9403f401f801e1adc8dc87db05da0ba415882ab055a01cc8ba86e9254a2aec127801f16064ac440e84c90121007e08a814d18a6012c4a7895512c2255c3ad801e804b001c20a8011010a0f441d1852d25b20094003800f07a20214296841507464b640088a8f0032018405f9453022a030c04a808902c604c435a4095800e14b4570817722ea262a044c00f000e10541e883a3010a14b496c8087169600441f59453022a00e419880b51245021600380c3010a00a2043c00f04c102160038a8f0032105403080bf02fe514c08a83d10746510406180110072021429096a903da13ec81a86b125b200bc2c285b3030a2aec12784cb012a01fe05a895080c3001c00783d10022105405d8061218601fc9ec82892cbd01fe003800f082a0f4403090c3074601fc0438089087612ecab480528113001c03f9453022a0f441d1881f082a0184861801129ba1b0a043c007082a0f4403090c3074600447c98053005e195c21d8087055e076c3ed85d2810f001c007841507a2018486183a308a6114405d8a8f003a5104061801128a602043438cad0d9a4bbc4e6824f0fa20a941354081856608042aa407f802248e405c4061800e0f441d194410022514cb3c80c700c210ec296807f1f26079c9ae80b924660ac410085d680ff17442e681db0d920802030c007018e0f441d194410022514c20a92d916960184012c69d004901860039679011202cc7c9809b0ba5014e2e885cd05da1f6a01ec03d1285012623d847515b100f6029893e804b003c140401f89b63c4a008c0490146514c01c801126320f1400f803d004a018408a8113009e24fa030c039103e045401fc1131282251c2398942804b001c0078025007a007c024801126320f1432980212ce6514c01c8415040a29040aa811b008e0c8c01f8c2500aa15f4089807901961e946fc94892331015615b80c4807f001c98c8653205203742f6879503521304b3c402580420094016403d804a008401e802d805a173a01ec1eb0092004498c83c5004259cc0519453007200f401f805500e100fe02881f500c500f600381eb004a007c024801126320f1432980212ce6514c20a803d0cda011c19196e100aa0694030807f148a033c01f8df880ff003c9778467069249d2030c00f03d619b419187950f264dc422083f70c6619146fc4055800e003cb708323003e00443298049082a440c22880550f2a552426090ca80ab011c01280110042015438c891321b90156007800706461144b708047004a007c00886530042012420a8a450f1615f439b819504e2502c0e3403f8c8a150c640800f000e078c8bd8d16807b416c01c40258022008406880070022194c2f38fcd13c62dba00fc0070092004498c83c5004259cca00801f02761c3c3b6899b0bc603442a195f0803f028c024801126320f14b3994010ca60084a298039022a044c01286991336007c12783230d32266c108876d04ae50041cf825106a61c6419f81c708aa150c09e806100e6052c26e8f0c803f007c55d803e804b514c02496730042500401e8ff900aa007c0124055801e004402486532ce600f4b1d82e90f221cdc155869d1ff24c641cf945300720084089811528021adc1278a6323f654bc34384410c76261c4a282770a9900f6a2980492ce60084191824f004b081406f401180420124b399453007200947f280b11fd200440574025800e0124051945300fe00f40128fcd0b22179c0408de3022a04aa012c07f007a036c012808728a600e408a80b5015500f6003800f082a4bbc02480a300ca0f14988803d0b2a4d22012c00700aa01fc01080492ce6028ca298415004a10e406d4025801e001c977816f0d720fa48078165188a02fc15a82ad0c42006401283ab014e071c0e2834f04a202048b640a7800e00641d580a7049e3f342f380810dd5029e00786a30b5620740668aa311ed015603f8021009259cc051839512320d1405383490ee225cc05c80db087201543dc801f157502e600383c5262245d49ae407f800e012405180c900fe0f14b09931126ba2d2c31491751232025a03fc00f000e03241298021009259cc0519453082a036c21c8069017225cc02a807f188a039455d824f0f710396007897300fe0e5c15589192a46011c1918c81003e06542a193f70afa1914a44833280ff0dd41bc807f12f903760ef805481b7012405194530746207c08a898a8193094c024967328a600e408a80b5010e02ac6628c928157028c7898021009259cca298039078a10e403c87a50f461ec441880ab019615d44098e23221a3db2055d4391ed1021e024967328a600e40fa8f188093001c061804880e35a8401c40498156012426480c88093001ca2981150156028c296816b02c6194c26a80db07a25104547807103b20e8c127801d0032207c16e80490bae174418a87870d8a1dec171858908aa51ac342810c8093207c2968115010e2aec02440dba8a6036c06e820481bf2aec08a8039009600fa06ec4371989036ea298115015605ac26a803901b610dc1d340db808e02be1278abb022600fa055c0c901ba179c05785270ca6028ca2980df07a25104038824f157602ac2eb89ed0f0e0b8c3bd835f01b502ae40f80ab010f021c17687750342)))) (q (q (ReplayFast.packedGroup 6 0x114881805f00e60174b1b804f075600041b8806326b6044c0fa8012801b0124010802d00ce440c9f6842f19ea0c841f78031095e017402a85df0fc621c41b8849105ea15b4a7e883b0fb21f543fc905325fe00348e08b9d210e018a033c021009200b419083b30a56019c32184af0486007c9ad8fe68093008421140138ce201b41ce845d0092004c4ad8091128900ce12e803304fa200440187f520a6439441e402d805a00845868223064102460db85b10109023e5c3820f17d10226044800b27bd022600b846080db01b41ec408580da081201cc1ff0071020e1ea803880c70f2401c4041808200e200fc01f007100ae0158038806300c4031401184560042024c04902b502060a380d480ff00c411740018002020a02ec03100b901f6024807c808f011cb014071803a01c2014c02925e5006601487e28027004c00c83c280fb00640b48746802f005c01c4079824a118203bc2550069003e00783e8800f07cc003404d809a001a03ac1a9000d01ce0f6800680e3003c1444065801e0332031c00f01f1018600783ea80bf003c516405d801e156202cc00f18890156113800680a701d4003404f801e5ab2025c00f09e10126a4b8006808f528c003403f801e41d201ec00f143100d605f800680631084003402b80b2001a014c17b000d009e05d8006804b02f4003401f8182001a00ec41f000d006620d8006802b1054003401380ca001a008c48b00ed002e00380170072002c00880c300260f441e283a1073a10dc21c8df9005637c400c8285287237f46fb80ad1bfe3f84360801515f6310c520811b08f626ea00cc017007200442a4883910761e743d685a900f211f423f869e8027001c00980170072002c06180110a920064a208563273e37ac6fd8df1006a07bc119805123161e943f381a31bd9006600380c3002e00e400580110a9237e401580192c2615d42d394fb10fd006600380c3002e00e4005801d1bee37c400c9438803b001c06180170072002c6fc802b0026325464b80112c623f846ff966b0d8210ec60f8ad50a36034c1138df48033001c06180170072002c6fc802b002600442a4883910761e743d685a900f21afc360810f1bfe194cb18819e8027001c06180170072002c6fe8013000e030c00b8039001637f400885492882158c6f582171bf5004e00380170072002c06180330226045464a8c971bf200ac8b480a91be1002e00881250016006400983c5003a3c540fa806d022a044c4a88fd912790076003801100260f14a4b8019024a01b420a856f00ba5a8400e8a830c0e180c10f96a9013e06a200ec019002215bcb50806d00ba004c0928007002215ac1e2935d2c26525c20a8a830c0e180c10f81a909d213dc22296590a5a441c52a832f245e119431c80eb05622ac436889791a120d1c4eb4013803202640088549003a15bcb508013024a42648d0801f0f65007600c800b03763c5200cc007001600441e894410ac63b0400c939f23663bc200cc0110ac6002ca208ec103de049401885491e36511c769400b80221524887800b0f6e0064a5f8ed48033001c00c83d1003a04949cf80252b6a3ada012c00700320f449cf8011221e1ecc82987b70a9207bca5f81c31d91006600e910f0f66414c09280110a925a840e18019003f08f475b40198022152400c8ebf0226323a00ed441003a443c3d990530062009400f811326c63bba012c007008e525c1e2935d27b6038a00fd10f0f6e141c09280110a924684697401d8022152400581251e2e46847798019800e0f149ae80310022152404e87b71fba141c12a85f7220e176427b81a880273bbc6fc81c3024a4672008c0070026030c0089453022a0064226832307464c441028437003a007c0128257007a01242388ae2804b001c02d920d111608ec1378719159d007e492804e803b006422683230026514c0384019a8a60454009803900320c8c10296a1022624fa00cc007003e006400e8521082a124c8479453022a004c061801100720094013820500520ae4155965d2c7600fa014c00f1bde2aec12783c6804f001c007845308a2148420a82910926423c009801128a6011c02a81792546009c95f80b702fe0384a974025800e003c22984510522124c84781ed03d601c402396e104e205e46f792a304a228f40ca834d29f1007e0038019003a148420a8493211e07b4a2980130186004401c83c52c264c440498679254a081455d824f2d422a0a00ec0070026004400e8ba3262202e49bd9239220d007600394530026030c0088039003a007c0cc8eee803f00c4b2b8f0d2a663c4200ec03900fa37da00cc00728a6030c01c80290032017c00380c300520064009801128a600e400e948902a23c240fb8eea803b001ca2980390062030c01480190026007409281f500c6595c7864019800e004c0088415078a03c45d14013a8a60f4400c865b0025007609280a10f66414c0e18eed0c6a3baa00cc00f000e514c1e89441151e006420a8061017e045400e83a30186004404283eb004a007c9bd804b098e262a025c00f000e0f441d18a8f0032105403080bf010a514c0619441003a00441f58025003e114c228807f022a00e4039805300962aec32b861480a70a3c029407f85860202039c00707a20e8c012845308a251040619453082a093c12592d90cae579c26481d90db6) (ReplayFast.packedGroup 5 0x3e012874f09e6003a013c4370061006e3a7901505ce001c00d8113004e00a44d98969136209cc3a88957136a07444d74029804e00a44df896f0eae26f44e181d104e6257a014c7530eba26ec4b689c103a209cc4ae401b8e9e0e54183803300360524000401b800a1d3c1bb800700362e9401293df087201d401785e7005a02949fb92e300b201c419a802915c100ce0038ad515ae2b32018c00927bd001e01c800b0062002c0198007003300140b6801f0766006403c83e508c100e60058010806700e4019403b802200c2006c011001900e601c800b000a1ddc3a780032372010c01187450e860004073855280730014005874f00660044299850300020014919874f27be00ec0208083074900ce002800b0006002c021803180020036016800c80430084030402f80b201c43a44021800a016a00dc31d0869004e0028002802300141f1400980120002006c00507de1184ad383b2800f00049ef40058016001c9ef80050001001e0028001002e108c2308321006e51dc00280170082108c19087b7000e0dc4041801b074d001e3db85070f5e001400b84230642177c0008461006e01042178cf5005a15742fb82cb0a92440c1d383ab00c611445ce88930936013c03f8d5707dd00160058005002e00445ce80070b22126c0048089001a01042b18083074d004600b80070b22126c0088371002607e4165401380c646d2008c007005e01f2006c321036a0dc2003c00b000e0034165856f19a10036021849b000e0c8467a842f060e05242308721231e084c20183711922517a003c00b0012004400391b516b6158c1b880090022001c8da8b5b0ac6472c2578021236a00240088b5b0ac60034042802b008200fc1d292a504961842006c2b30586080c43740078012010c006803100260e4c153832b086206d400340318012003425780430ade472c1b8849b0596008414b808528b6018c5e48577173900861b882cb03e25832009c0110c1a2d6c0098322801b004400695e70ac61adc2e58b5b2bfe45aa009c0472549004638a800b002100360058009008600349ef846109ce126c190918f059600e42b24011895e002402183c108c2126c2128320801b002c00493df0105001600493de80030124010800106420b2c0c7801f160e126c0028b9d00d6595c3f1802307dd00161658b07093633d4369943b06e100060108001009200b400f83210936097400283af06e1001608980450ad2570414a8b9d089a014401990eb03d600143d2400180920084016800d00460c843f180010766051c00884af0486007c9ad811305b202043e586f70f520f0484383710c9e256a000ccf5085e)) (q (ReplayFast.packedGroup 4 0xfbc1d98011000201e423091270f5e3e8c02987b51fa61ecc3e487b70ff200dc0a884230906004c01185530fc60c8412a844f0916035c4d294cb247e12dca0180ef01ee015a006c011001a0004230400d800a56741d9400980121182003c00b000a0034003874f00221ca2006c00b001e0054183800d00750056002801f002e1184021806e801f00140058002801b001400e80070e9e4f7c0a4804500ca021c0e64007800a002c00381eb001e026400693df0766054403c801d0056006403b93a4801f00240444007800a001c00780170766005437b83e30845005600280170766007c230802b001a007400c8035004a0e241c5874f0a32054403c84d7002a1d8c0464015800a31ac5b18a4f14f6058c19e811f17c605cc3ef881b05f24b9436a966118e1003e00d8007001e00c400a802115fe1d8c579843b15f900863af876100f62bea00ac007158a2b1c3ae8ac308762b02007c0310036001c013800f0e9e0054010800500d210e40fa80270e9e1644328862f007a2f9413b8c2d1715003e002874f001e14cc2968437087613b4025804d011d009e04b8c6f087600c200dc00b070e006c0188025800a00ac00f801708c2003400e83b300f200d497c82551011006e00d8017003e0064006401b800a1d3c00d897b0036003c003802705fd) (q (ReplayFast.packedGroup 2 0x1e002803b0132000c0b14001800a00ec00087e30007008c00140018002001c002809900764f1c03c802b0766054401b80a10f5e3e8c02987b7100e007401a825504f60b5c241848d0782022c26b80d709164cb48af80d906d605d43f087e50f3222fc0e981cf281a1e5c001873d11a10006002800b001a) (ReplayFast.packedGroup 1 0x2c004800501320ecc03c8151006e02843d987c9000e000400188550fc5000e00280030075)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33953 : (runProg 6 (evenMask 217) (s33953,get4 s33953 0) p33953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h36 h38 h44 h56 h72 h74 h80 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s33953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1036 u88 88),(R Z5117 u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1962 37),Z5745,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2784,(R Z6946 u85 85),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z180 72),Z3809,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5316,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z5978 u85 85),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2942 121),Z7148,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4578 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1495 u85 85),Z5416,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2430,(R (R Z6332 u16 16) u80 80),Z2430,Z2430⟩,⟨Z3181,(R (R Z7467 u16 16) u80 80),Z3181,Z3181⟩⟩,⟨⟨Z770,Z4999,Z770,Z770⟩,⟨(R u91 Z1596 91),(R Z5544 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2618,(R (R Z6764 u16 16) u80 80),Z2618,Z2618⟩,⟨Z3305,Z7817,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3598,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1098 24),(R Z5151 u36 36),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u101 Z2000 101),(R Z5772 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2831 u56 56),Z7007,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z272 u38 38),Z3858,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1355,Z5340,Z1355,Z1355⟩,⟨(R u101 Z2320 101),Z6070,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2977 121),(R (R Z7301 u16 16) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z621,Z4910,Z621,Z621⟩,⟨Z1513,Z5443,Z1513,Z1513⟩,⟨Z2463,(R Z6406 u85 85),Z2463,Z2463⟩,⟨Z3204,(R Z7490 u85 85),Z3204,Z3204⟩⟩,⟨⟨Z905,Z5029,Z905,Z905⟩,⟨(R u98 Z1754 98),(R Z5588 u36 36),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2656,(R (R Z6791 u16 16) u80 80),Z2656,Z2656⟩,Z3341⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3665,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1115,Z5180,Z1115,Z1115⟩,⟨(R u121 Z2096 121),Z5805,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2855,Z7063,Z2855,Z2855⟩⟩,⟨⟨(R u72 Z380 72),Z3888,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1390 91),Z5366,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2361,Z6136,Z2361,Z2361⟩,⟨(R u44 Z3069 44),(R (R Z7408 u16 16) u80 80),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z671,Z4944,Z671,Z671⟩,⟨Z1536,(R Z5471 u36 36),Z1536,Z1536⟩,⟨(R u121 Z2525 121),Z6614,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3247,(R Z7607 u85 85),Z3247,Z3247⟩⟩,⟨⟨Z930,Z5055,Z930,Z930⟩,⟨(R Z1815 u97 97),Z5635,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2687,Z6857,Z2687,Z2687⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3746,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1164,(R Z5218 u56 56),Z1164,Z1164⟩,⟨Z2214,Z5851,Z2214,Z2214⟩,⟨(R Z2909 u88 88),Z7090,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4355 u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1423 91),Z5388,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2398,(R (R (R Z6299 u16 16) u80 80) u85 85),Z2398,Z2398⟩,⟨(R u121 Z3132 121),(R (R Z7440 u16 16) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4965,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u27 Z1554 27),(R Z5505 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2578,Z6710,Z2578,Z2578⟩,⟨Z3280,Z7788,Z3280,Z3280⟩⟩,⟨⟨(R u91 Z973 91),(R Z5084 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1881 37),Z5691,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2716 37),Z6898,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3551,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1041 u88 88),Z5125,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1972 37),(R Z5749 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2794,(R Z6960 u85 85),Z2794,Z2794⟩⟩,⟨⟨Z191,Z3814,Z191,Z191⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5323 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2284 37),Z6014,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2946,Z7160,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z557 91),(R Z4659 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,Z5426,Z1501,Z1501⟩,⟨Z2434,(R (R Z6336 u16 16) u80 80),Z2434,Z2434⟩,⟨Z3192,(R (R Z7477 u16 16) u80 80),Z3192,Z3192⟩⟩,⟨⟨(R Z774 u80 80),(R Z5012 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u24 Z1615 24),(R Z5548 u36 36),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2627,Z6774,Z2627,Z2627⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1102,Z5159,Z1102,Z1102⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5776 u36 36),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2837,Z7012,Z2837,Z2837⟩⟩,⟨⟨(R Z298 u102 102),Z3864,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u27 Z1377 27),Z5346,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,Z6082,Z2341,Z2341⟩,⟨(R u121 Z2981 121),(R (R Z7305 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z643,(R Z4917 u56 56),Z643,Z643⟩,⟨Z1517,Z5452,Z1517,Z1517⟩,⟨(R Z2482 u108 108),(R Z6434 u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3208,Z7537,Z3208,Z3208⟩⟩,⟨⟨Z909,Z5035,Z909,Z909⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5595,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6798,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3355⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨Z1141,(R Z5187 u56 56),Z1141,Z1141⟩,⟨(R u121 Z2109 121),Z5820,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2886,(R (R Z7071 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4075,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1394,Z5372,Z1394,Z1394⟩,⟨Z2368,Z6150,Z2368,Z2368⟩,⟨Z3096,(R (R (R Z7414 u16 16) u80 80) u85 85),Z3096,Z3096⟩⟩,⟨⟨Z679,Z4952,Z679,Z679⟩,⟨Z1541,Z5478,Z1541,Z1541⟩,⟨Z2541,Z6622,Z2541,Z2541⟩,⟨Z3259,(R Z7619 u85 85),Z3259,Z3259⟩⟩,⟨⟨Z934,Z5066,Z934,Z934⟩,⟨(R u98 Z1848 98),(R Z5643 u56 56),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2692,Z6862,Z2692,Z2692⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5244,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2221 u108 108),(R Z5863 u56 56),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2925 57),(R Z7099 u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u10 Z475 10),Z4423,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1427 91),Z5394,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2409,(R (R Z6307 u16 16) u80 80),Z2409,Z2409⟩,⟨(R u121 Z3142 121),(R (R Z7453 u16 16) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4972,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1564 27),Z5509,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 Z2583 98),Z6723,(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨(R Z3288 u56 56),Z7793,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u91 Z982 91),Z5090,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5713 u36 36) u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2732 101),Z6931,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1057,Z5133,Z1057,Z1057⟩,⟨(R u101 Z1986 101),(R Z5754 u36 36),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2803 u102 102),(R Z6966 u85 85),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3820,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5329,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2291 37),Z6026,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2951 57),Z7167,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4710 u56 56),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1505,Z5430,Z1505,Z1505⟩,⟨Z2438,(R (R Z6344 u16 16) u80 80),Z2438,Z2438⟩,⟨Z3196,(R (R Z7481 u16 16) u80 80),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z842 1),(R Z5018 u36 36),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5568 u56 56),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2639,(R (R (R Z6780 u16 16) u80 80) u85 85),Z2639,Z2639⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1107 24),Z5172,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u72 Z2046 72),(R (R Z5784 u36 36) u56 56),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2842,Z7023,Z2842,Z2842⟩⟩,⟨⟨(R Z323 u8 8),Z3874,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1381 91),(R Z5353 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2350 u38 38),Z6098,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7369,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z648,Z4928,Z648,Z648⟩,⟨Z1524,Z5461,Z1524,Z1524⟩,⟨(R (R Z2486 u80 80) u108 108),Z6518,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3219,Z7560,Z3219,Z3219⟩⟩,⟨⟨Z918,Z5039,Z918,Z918⟩,⟨(R Z1787 u36 36),Z5605,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2677,(R Z6807 u85 85),Z2677,Z2677⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5191,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u98 Z2148 98),(R Z5839 u56 56),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2891,(R (R Z7077 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4187,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u27 Z1398 27),(R Z5377 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2379 u102 102),Z6162,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3102 u108 108),(R (R (R Z7419 u16 16) u80 80) u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4956 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1545,(R Z5490 u56 56),Z1545,Z1545⟩,⟨Z2563,Z6682,Z2563,Z2563⟩,⟨Z3265,Z7701,Z3265,Z3265⟩⟩,⟨⟨(R u27 Z941 27),Z5075,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u98 Z1856 98),Z5660,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2696,Z6877,Z2696,Z2696⟩,Z3441⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3784,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1199 u88 88),Z5292,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2227 44),Z5872,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2933 121),Z7119,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z483 10),(R Z4538 u56 56),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1446,Z5400,Z1446,Z1446⟩,⟨Z2416,(R (R Z6316 u16 16) u80 80),Z2416,Z2416⟩,⟨(R u121 Z3150 121),(R (R Z7458 u16 16) u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4979,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1572 27),Z5519,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u98 Z2587 98),Z6734,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3294,Z7804,Z3294,Z3294⟩⟩,⟨⟨(R u24 Z1002 24),Z5094,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1901 101),(R Z5728 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2748 u85 85),(R (R Z6937 u16 16) u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1067,Z5140,Z1067,Z1067⟩,⟨(R u101 Z1996 101),(R (R Z5764 u36 36) u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2824,Z7001,Z2824,Z2824⟩⟩,⟨⟨Z247,Z3825,Z247,Z247⟩,⟨Z1329,Z5335,Z1329,Z1329⟩,⟨(R u101 Z2311 101),Z6046,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2973 121),(R (R (R Z7294 u16 16) u80 80) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4904,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1509,Z5436,Z1509,Z1509⟩,⟨(R u44 Z2446 44),Z6370,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3200,(R (R Z7485 u16 16) u80 80),Z3200,Z3200⟩⟩,⟨⟨(R Z878 u85 85),(R Z5025 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5581 u56 56),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2646,(R (R Z6787 u16 16) u80 80),Z2646,Z2646⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1111 24),Z5176,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u72 Z2056 72),Z5793,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2850,Z7034,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z332 72),Z3881,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1385 91),Z5361,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2355 u38 38),(R Z6118 u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7403 u16 16) u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z666,Z4937,Z666,Z666⟩,⟨Z1532,(R Z5466 u36 36),Z1532,Z1532⟩,⟨(R u57 Z2503 57),Z6586,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3240,(R Z7600 u85 85),Z3240,Z3240⟩⟩,⟨⟨Z925,(R Z5047 u56 56),Z925,Z925⟩,⟨Z1811,(R Z5615 u36 36),Z1811,Z1811⟩,⟨Z2682,(R Z6814 u85 85),Z2682,Z2682⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1150 24),(R Z5204 u56 56),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u44 Z2175 44),(R Z5847 u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2899,(R (R Z7081 u16 16) u80 80),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z417 1),(R Z4299 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1403 27),Z5382,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2387,Z6262,Z2387,Z2387⟩,⟨(R u57 Z3112 57),(R (R Z7435 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z705,Z4960,Z705,Z705⟩,⟨Z1549,Z5496,Z1549,Z1549⟩,⟨Z2571,Z6700,Z2571,Z2571⟩,⟨Z3271,Z7775,Z3271,Z3271⟩⟩,⟨⟨(R u91 Z964 91),Z5079,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1869 u108 108),Z5680,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2700,Z6887,Z2700,Z2700⟩,Z3447⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3794,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u24 Z1212 24),Z5304,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 Z2235 44),(R (R Z5970 u16 16) u80 80),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2938 121),Z7143,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4561 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1470,(R Z5408 u56 56),Z1470,Z1470⟩,⟨Z2424,(R (R Z6320 u16 16) u80 80),Z2424,Z2424⟩,⟨Z3173,(R (R Z7463 u16 16) u80 80),Z3173,Z3173⟩⟩,⟨⟨Z764,Z4994,Z764,Z764⟩,⟨(R u91 Z1586 91),(R Z5532 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2604,Z6742,Z2604,Z2604⟩,⟨Z3299,Z7811,Z3299,Z3299⟩⟩,⟨⟨Z1018,Z5103,Z1018,Z1018⟩,⟨Z1958,Z5735,Z1958,Z1958⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6942 u16 16) u80 80),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1037 u88 88),Z5120,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1969 37),Z5746,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2786,Z6948,Z2786,Z2786⟩⟩,⟨⟨(R u72 Z184 72),Z3810,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z5317 u36 36),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5986,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2943 121),Z7149,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4634 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1498 u85 85),Z5417,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2431,(R (R Z6333 u16 16) u80 80),Z2431,Z2431⟩,⟨Z3186,(R (R Z7474 u16 16) u80 80),Z3186,Z3186⟩⟩,⟨⟨(R Z771 u80 80),Z5000,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1597 91),(R Z5545 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2621,Z6765,Z2621,Z2621⟩,⟨Z3307,Z7835,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3599,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1099 24),(R (R Z5153 u36 36) u56 56),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2011,(R Z5773 u36 36),Z2011,Z2011⟩,⟨Z2833,Z7008,Z2833,Z2833⟩⟩,⟨⟨(R u72 Z284 72),Z3859,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1356 u74 74),Z5341,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2322 101),Z6072,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2978 121),(R (R Z7302 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z631,(R Z4911 u36 36),Z631,Z631⟩,⟨Z1514,Z5447,Z1514,Z1514⟩,⟨Z2464,(R Z6414 u85 85),Z2464,Z2464⟩,⟨Z3205,(R Z7493 u85 85),Z3205,Z3205⟩⟩,⟨⟨Z906,(R Z5032 u56 56),Z906,Z906⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5591,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2662,(R (R Z6792 u16 16) u80 80),Z2662,Z2662⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,Z5181,Z1138,Z1138⟩,⟨(R u121 Z2100 121),(R Z5811 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2856,Z7065,Z2856,Z2856⟩⟩,⟨⟨(R u72 Z383 72),Z3890,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1391 91),(R Z5369 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2362,Z6138,Z2362,Z2362⟩,⟨Z3074,(R (R Z7409 u16 16) u80 80),Z3074,Z3074⟩⟩,⟨⟨(R u10 Z676 10),Z4945,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1537,(R Z5472 u36 36),Z1537,Z1537⟩,⟨(R u121 Z2529 121),Z6616,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3251,(R Z7608 u85 85),Z3251,Z3251⟩⟩,⟨⟨Z931,Z5056,Z931,Z931⟩,⟨(R Z1817 u97 97),Z5636,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2688,Z6858,Z2688,Z2688⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,Z5221,Z1174,Z1174⟩,⟨(R Z2217 u108 108),Z5852,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2910 u88 88),Z7092,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u10 Z462 10),Z4358,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u91 Z1424 91),Z5390,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,(R (R (R Z6300 u16 16) u80 80) u85 85),Z2401,Z2401⟩,⟨(R u121 Z3136 121),(R (R Z7441 u16 16) u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4967,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u27 Z1558 27),Z5506,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2579 98),(R (R Z6716 u16 16) u80 80),(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3283,Z7789,Z3283,Z3283⟩⟩,⟨⟨(R u91 Z977 91),Z5085,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1882 37),Z5705,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2720 37),(R (R Z6917 u16 16) u80 80),(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1044,Z5127,Z1044,Z1044⟩,⟨(R u37 Z1973 37),Z5750,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2797,(R Z6962 u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3816,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5324,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2285 37),Z6016,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2947 57),Z7163,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4662,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1502,(R Z5427 u56 56),Z1502,Z1502⟩,⟨Z2435,(R (R Z6338 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3193,(R (R Z7478 u16 16) u80 80),Z3193,Z3193⟩⟩,⟨⟨(R Z775 u80 80),(R Z5013 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u24 Z1621 24),(R Z5549 u36 36),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2630,Z6775,Z2630,Z2630⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,Z5165,Z1104,Z1104⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5779 u36 36) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2839,Z7013,Z2839,Z2839⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨(R u91 Z1378 91),(R Z5348 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,Z6086,Z2342,Z2342⟩,⟨(R u121 Z2982 121),(R (R Z7306 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z644,Z4918,Z644,Z644⟩,⟨Z1518,Z5456,Z1518,Z1518⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6438 u85 85),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3209,Z7541,Z3209,Z3209⟩⟩,⟨⟨Z913,Z5036,Z913,Z913⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5596,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2674,Z6800,Z2674,Z2674⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5188 u56 56),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R Z2112 u97 97),(R Z5824 u56 56),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2887,(R (R Z7073 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4095,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u27 Z1395 27),(R Z5374 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2374,Z6154,Z2374,Z2374⟩,⟨(R Z3099 u108 108),(R (R (R Z7415 u16 16) u80 80) u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z680,Z4953,Z680,Z680⟩,⟨Z1542,Z5481,Z1542,Z1542⟩,⟨Z2542,Z6624,Z2542,Z2542⟩,⟨Z3260,(R Z7621 u85 85),Z3260,Z3260⟩⟩,⟨⟨Z935,Z5070,Z935,Z935⟩,⟨Z1850,(R Z5647 u56 56),Z1850,Z1850⟩,⟨Z2693,Z6869,Z2693,Z2693⟩,Z3417⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5269 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2222,(R Z5869 u56 56),Z2222,Z2222⟩,⟨(R u57 Z2929 57),(R Z7102 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z478 10),Z4486,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1428 91),Z5397,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2411,(R (R Z6313 u16 16) u80 80),Z2411,Z2411⟩,⟨(R u121 Z3143 121),(R (R Z7455 u16 16) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4975 u56 56),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u27 Z1565 27),Z5510,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2584 98),Z6727,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨(R Z3290 u56 56),Z7794,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z989,Z5091,Z989,Z989⟩,⟨(R u101 Z1895 101),(R Z5714 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2734 101),(R (R Z6932 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1063,(R Z5134 u56 56),Z1063,Z1063⟩,⟨(R u101 Z1987 101),(R (R Z5757 u36 36) u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2804 u102 102),(R Z6968 u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3821,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5330 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2304 101),Z6030,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2952 57),Z7168,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4714 u56 56),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1506,Z5431,Z1506,Z1506⟩,⟨(R u44 Z2440 44),(R (R Z6346 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3197,(R (R Z7482 u16 16) u80 80),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z859 65),(R Z5019 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1654 u88 88),Z5569,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2641,(R (R Z6782 u16 16) u80 80),Z2641,Z2641⟩,Z3315⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3644,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u24 Z1108 24),Z5173,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u72 Z2047 72),(R (R Z5785 u36 36) u56 56),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2843,Z7025,Z2843,Z2843⟩⟩,⟨⟨(R Z324 u8 8),Z3875,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1382 91),Z5356,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2351 u38 38),(R (R Z6110 u16 16) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7398 u16 16) u80 80) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z654,Z4929,Z654,Z654⟩,⟨Z1526,Z5462,Z1526,Z1526⟩,⟨(R (R Z2487 u80 80) u108 108),Z6526,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3233,(R Z7579 u85 85),Z3233,Z3233⟩⟩,⟨⟨Z920,Z5040,Z920,Z920⟩,⟨(R Z1788 u36 36),Z5606,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2678,(R Z6810 u85 85),Z2678,Z2678⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3696,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),Z5192,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u98 Z2160 98),Z5840,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2893,(R (R Z7078 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z406,(R Z4214 u36 36),Z406,Z406⟩,⟨(R u27 Z1399 27),(R (R Z5378 u36 36) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2380 u102 102),Z6166,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3103 u108 108),(R (R (R Z7420 u16 16) u80 80) u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u10 Z690 10),Z4957,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1546,Z5491,Z1546,Z1546⟩,⟨(R Z2565 u34 34),Z6690,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3267,Z7702,Z3267,Z3267⟩⟩,⟨⟨(R u27 Z944 27),Z5076,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u98 Z1857 98),Z5661,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2697,Z6879,Z2697,Z2697⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3786,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u24 Z1202 24),Z5293,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2229 44),Z5954,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2934 121),Z7140,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z484 10),Z4542,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1447,Z5401,Z1447,Z1447⟩,⟨Z2418,(R (R Z6317 u16 16) u80 80),Z2418,Z2418⟩,⟨Z3155,(R (R Z7459 u16 16) u80 80),Z3155,Z3155⟩⟩,⟨⟨(R Z748 u16 16),Z4983,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u91 Z1580 91),Z5521,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2589,(R Z6735 u85 85),Z2589,Z2589⟩,⟨Z3295,Z7807,Z3295,Z3295⟩⟩,⟨⟨Z1005,Z5095,Z1005,Z1005⟩,⟨(R u101 Z1902 101),Z5729,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2753,(R (R Z6938 u16 16) u80 80),Z2753,Z2753⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R Z5144 u56 56),Z1095,Z1095⟩,⟨(R u101 Z1997 101),(R Z5765 u36 36),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2827 u56 56),Z7004,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3830,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1344,Z5337,Z1344,Z1344⟩,⟨(R u101 Z2313 101),(R Z6050 u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2974 121),(R (R Z7296 u16 16) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4906,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1510,(R Z5439 u56 56),Z1510,Z1510⟩,⟨(R u44 Z2447 44),Z6390,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3201,(R (R Z7486 u16 16) u80 80),Z3201,Z3201⟩⟩,⟨⟨Z883,Z5026,Z883,Z883⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5582 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2647,(R (R Z6788 u16 16) u80 80),Z2647,Z2647⟩,Z3321⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3651,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1112,Z5177,Z1112,Z1112⟩,⟨(R u72 Z2057 72),Z5796,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2852,(R (R Z7053 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z334 72),Z3882,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1387 91),Z5362,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,(R Z6120 u85 85),Z2356,Z2356⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7405 u16 16) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z668,Z4940,Z668,Z668⟩,⟨Z1533,(R Z5467 u36 36),Z1533,Z1533⟩,⟨(R u121 Z2516 121),Z6590,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3241,(R Z7602 u85 85),Z3241,Z3241⟩⟩,⟨⟨Z926,(R Z5051 u56 56),Z926,Z926⟩,⟨(R Z1812 u97 97),(R Z5628 u56 56),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2684,Z6830,Z2684,Z2684⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3742,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1151 24),Z5205,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u44 Z2179 44),(R Z5848 u56 56),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2902,Z7084,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z443 65),Z4314,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1404 27),Z5383,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2388,(R (R Z6294 u16 16) u80 80),Z2388,Z2388⟩,⟨(R u57 Z3117 57),(R (R Z7436 u16 16) u80 80),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z706,(R Z4962 u56 56),Z706,Z706⟩,⟨Z1550,Z5500,Z1550,Z1550⟩,⟨(R u98 Z2573 98),Z6702,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3274,Z7783,Z3274,Z3274⟩⟩,⟨⟨(R u91 Z967 91),Z5081,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1878 37),Z5688,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 Z2703 37),(R Z6888 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3449⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3795,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5310,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 Z2236 44),(R (R Z5971 u16 16) u80 80),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2939 121),Z7144,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4562 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1476,(R Z5412 u56 56),Z1476,Z1476⟩,⟨Z2427,(R (R Z6325 u16 16) u80 80),Z2427,Z2427⟩,⟨Z3174,(R (R Z7464 u16 16) u80 80),Z3174,Z3174⟩⟩,⟨⟨Z765,Z4995,Z765,Z765⟩,⟨(R u91 Z1590 91),Z5535,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2613,Z6744,Z2613,Z2613⟩,⟨Z3302,Z7812,Z3302,Z3302⟩⟩,⟨⟨Z1029,(R Z5111 u56 56),Z1029,Z1029⟩,⟨(R u37 Z1959 37),Z5736,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2778 u38 38),(R (R Z6943 u16 16) u80 80),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1038 u88 88),(R Z5123 u56 56),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1970 37),(R Z5747 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2790,Z6951,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z185 72),Z3811,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5320,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2276,Z5998,Z2276,Z2276⟩,⟨(R u121 Z2944 121),Z7150,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4657 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1499 u85 85),(R Z5421 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2432,(R (R Z6334 u16 16) u80 80),Z2432,Z2432⟩,⟨Z3187,(R (R Z7475 u16 16) u80 80),Z3187,Z3187⟩⟩,⟨⟨(R Z772 u80 80),Z5004,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1598 91),(R Z5546 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2623,(R Z6766 u85 85),Z2623,Z2623⟩,⟨Z3308,Z7836,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1100,(R Z5154 u36 36),Z1100,Z1100⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5774 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2834,Z7010,Z2834,Z2834⟩⟩,⟨⟨(R u72 Z285 72),Z3861,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1357 u74 74),(R Z5342 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2325,Z6077,Z2325,Z2325⟩,⟨(R u121 Z2979 121),(R (R Z7303 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z640,Z4913,Z640,Z640⟩,⟨Z1515,(R Z5450 u56 56),Z1515,Z1515⟩,⟨Z2469,(R Z6418 u85 85),Z2469,Z2469⟩,⟨Z3206,(R Z7498 u85 85),Z3206,Z3206⟩⟩,⟨⟨Z907,Z5033,Z907,Z907⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5593,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z6793 u85 85),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3352⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3668,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1139,(R Z5183 u56 56),Z1139,Z1139⟩,⟨(R u121 Z2102 121),Z5817,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2857,(R (R Z7068 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨(R u72 Z386 72),Z3891,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1392 91),Z5370,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2365,Z6140,Z2365,Z2365⟩,⟨Z3089,(R (R Z7410 u16 16) u80 80),Z3089,Z3089⟩⟩,⟨⟨(R u10 Z677 10),(R Z4948 u56 56),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1539,Z5473,Z1539,Z1539⟩,⟨(R u121 Z2532 121),Z6618,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3257,(R Z7609 u85 85),Z3257,Z3257⟩⟩,⟨⟨Z932,Z5061,Z932,Z932⟩,⟨(R u98 Z1845 98),Z5640,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2690,Z6859,Z2690,Z2690⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z5235,Z1193,Z1193⟩,⟨(R Z2219 u108 108),(R Z5853 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2911 u88 88),Z7094,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u10 Z471 10),Z4374,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1425 91),Z5392,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,(R (R Z6305 u16 16) u80 80),Z2403,Z2403⟩,⟨(R u121 Z3137 121),(R (R Z7442 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4969 u36 36),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u27 Z1559 27),Z5507,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2580,Z6717,Z2580,Z2580⟩,⟨(R Z3285 u56 56),Z7790,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u91 Z979 91),Z5086,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1883 37),(R Z5709 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2722,Z6923,Z2722,Z2722⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1047,(R Z5128 u36 36),Z1047,Z1047⟩,⟨(R u37 Z1974 37),Z5751,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2800 u102 102),(R Z6963 u85 85),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3817,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5325,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2287 37),Z6018,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2949 57),Z7164,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z560,Z4666,Z560,Z560⟩,⟨Z1503,Z5428,Z1503,Z1503⟩,⟨(R u44 Z2436 44),(R (R Z6340 u16 16) u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3194,(R (R Z7479 u16 16) u80 80),Z3194,Z3194⟩⟩,⟨⟨Z830,(R Z5014 u36 36),Z830,Z830⟩,⟨(R Z1629 u16 16),(R Z5550 u36 36),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2632,Z6778,Z2632,Z2632⟩,Z3312⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3616,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1105,(R Z5168 u56 56),Z1105,Z1105⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5780 u36 36),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2840,Z7015,Z2840,Z2840⟩⟩,⟨⟨(R Z321 u8 8),Z3868,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1379 91),Z5350,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z6090,Z2345,Z2345⟩,⟨Z2998,Z7319,Z2998,Z2998⟩⟩,⟨⟨Z645,Z4921,Z645,Z645⟩,⟨Z1519,Z5457,Z1519,Z1519⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6442 u85 85),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3210,Z7543,Z3210,Z3210⟩⟩,⟨⟨Z914,Z5037,Z914,Z914⟩,⟨Z1765,Z5601,Z1765,Z1765⟩,⟨Z2675,Z6804,Z2675,Z2675⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5189 u56 56),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2117,(R Z5833 u56 56),Z2117,Z2117⟩,⟨Z2888,(R (R Z7074 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4130,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u27 Z1396 27),(R Z5375 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2376 u102 102),Z6158,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3100,(R (R (R Z7417 u16 16) u80 80) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z681,Z4954,Z681,Z681⟩,⟨Z1543,Z5485,Z1543,Z1543⟩,⟨Z2552,Z6658,Z2552,Z2552⟩,⟨Z3262,(R Z7628 u85 85),Z3262,Z3262⟩⟩,⟨⟨Z936,Z5072,Z936,Z936⟩,⟨Z1851,Z5656,Z1851,Z1851⟩,⟨Z2694,Z6870,Z2694,Z2694⟩,Z3418⟩⟩,⟨⟨⟨Z141,Z3775,Z141,Z141⟩,⟨(R (R Z1197 u85 85) u88 88),Z5277,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2224 44),(R Z5870 u56 56),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2931 121),(R Z7103 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z480 10),(R Z4498 u56 56),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1429 91),Z5398,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,(R (R Z6314 u16 16) u80 80),Z2414,Z2414⟩,⟨(R u121 Z3144 121),(R (R Z7456 u16 16) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z724,Z4976,Z724,Z724⟩,⟨(R u27 Z1566 27),(R Z5517 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2585,Z6728,Z2585,Z2585⟩,⟨Z3291,Z7795,Z3291,Z3291⟩⟩,⟨⟨(R u24 Z996 24),(R Z5092 u36 36),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u101 Z1896 101),Z5717,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2738 101),(R (R (R Z6933 u16 16) u80 80) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3575,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1065,Z5135,Z1065,Z1065⟩,⟨(R u101 Z1988 101),(R Z5761 u36 36),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2805 u102 102),(R Z6969 u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3823,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1307,Z5333,Z1307,Z1307⟩,⟨(R u101 Z2307 101),(R (R Z6042 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2953 57),Z7170,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4722,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1507,Z5432,Z1507,Z1507⟩,⟨(R u44 Z2441 44),(R Z6350 u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3198,(R (R Z7483 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z866 65),Z5021,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5578,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2642,(R (R Z6784 u16 16) u80 80),Z2642,Z2642⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1109 24),(R Z5174 u56 56),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2054,(R Z5786 u36 36),Z2054,Z2054⟩,⟨Z2845,Z7026,Z2845,Z2845⟩⟩,⟨⟨Z326,Z3879,Z326,Z326⟩,⟨(R u91 Z1383 91),Z5357,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2353 u38 38),(R (R Z6112 u16 16) u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7400 u16 16) u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z660,Z4931,Z660,Z660⟩,⟨Z1528,Z5463,Z1528,Z1528⟩,⟨(R u57 Z2490 57),Z6570,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3234,(R Z7584 u85 85),Z3234,Z3234⟩⟩,⟨⟨Z921,Z5041,Z921,Z921⟩,⟨Z1799,Z5607,Z1799,Z1799⟩,⟨Z2679,(R Z6812 u85 85),Z2679,Z2679⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R Z5198 u36 36),Z1148,Z1148⟩,⟨(R (R Z2166 u74 74) u108 108),Z5841,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2896,(R (R Z7079 u16 16) u80 80),Z2896,Z2896⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4242,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u27 Z1400 27),(R Z5379 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2381 u102 102),(R (R Z6234 u16 16) u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3105,(R (R (R Z7421 u16 16) u80 80) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z691,Z4958,Z691,Z691⟩,⟨Z1547,Z5493,Z1547,Z1547⟩,⟨Z2568,Z6694,Z2568,Z2568⟩,⟨Z3268,Z7703,Z3268,Z3268⟩⟩,⟨⟨(R u27 Z945 27),Z5077,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u98 Z1860 98),Z5662,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2698,Z6880,Z2698,Z2698⟩,Z3445⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3789,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 Z1203 24),Z5295,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 Z2230 44),Z5958,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2935 121),Z7141,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z485 10),Z4546,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1455,Z5402,Z1455,Z1455⟩,⟨Z2420,(R (R Z6318 u16 16) u80 80),Z2420,Z2420⟩,⟨Z3158,(R (R Z7460 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z749 u16 16),(R Z4987 u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1584 91),Z5529,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,Z6737,Z2594,Z2594⟩,⟨Z3296,Z7808,Z3296,Z3296⟩⟩,⟨⟨(R u24 Z1008 24),(R Z5098 u56 56),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1903 101),Z5732,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6940 u16 16) u80 80),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1096 24),Z5145,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u101 Z1998 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2829 u56 56),Z7005,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3833,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1348,Z5338,Z1348,Z1348⟩,⟨(R u101 Z2316 101),(R Z6052 u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2975 121),(R (R Z7298 u16 16) u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4908,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1511,Z5440,Z1511,Z1511⟩,⟨Z2449,Z6394,Z2449,Z2449⟩,⟨Z3202,(R (R Z7487 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨Z898,Z5027,Z898,Z898⟩,⟨(R u98 Z1752 98),Z5584,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2649,(R (R Z6789 u16 16) u80 80),Z2649,Z2649⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,Z5178,Z1113,Z1113⟩,⟨(R Z2058 u102 102),(R Z5798 u56 56),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2853,Z7060,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z335 72),Z3883,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1388 91),Z5364,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2358,Z6126,Z2358,Z2358⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7406 u16 16) u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z669,(R Z4942 u36 36),Z669,Z669⟩,⟨Z1534,(R (R Z5469 u36 36) u56 56),Z1534,Z1534⟩,⟨(R u121 Z2519 121),Z6594,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3245,(R Z7604 u85 85),Z3245,Z3245⟩⟩,⟨⟨Z927,(R Z5052 u56 56),Z927,Z927⟩,⟨(R Z1813 u97 97),Z5633,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2685,Z6833,Z2685,Z2685⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3743,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1152 24),Z5214,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2207,(R Z5849 u56 56),Z2207,Z2207⟩,⟨(R Z2907 u88 88),Z7087,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4330 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1421 91),(R Z5386 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,(R (R (R Z6297 u16 16) u80 80) u85 85),Z2389,Z2389⟩,⟨(R u57 Z3118 57),(R (R Z7438 u16 16) u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z707,Z4963,Z707,Z707⟩,⟨Z1551,(R Z5503 u56 56),Z1551,Z1551⟩,⟨Z2574,Z6704,Z2574,Z2574⟩,⟨Z3276,Z7786,Z3276,Z3276⟩⟩,⟨⟨(R u91 Z970 91),Z5082,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1879 37),(R Z5689 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2708 37),Z6892,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3452⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3799,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5313,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u44 Z2239 44),(R (R Z5972 u16 16) u80 80),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2940 121),Z7146,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4563 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1483,(R Z5413 u56 56),Z1483,Z1483⟩,⟨Z2428,(R (R Z6326 u16 16) u80 80),Z2428,Z2428⟩,⟨Z3178,(R (R Z7465 u16 16) u80 80),Z3178,Z3178⟩⟩,⟨⟨Z766,Z4997,Z766,Z766⟩,⟨(R u91 Z1591 91),Z5537,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2615,Z6745,Z2615,Z2615⟩,⟨Z3303,Z7814,Z3303,Z3303⟩⟩,⟨⟨Z1030,Z5115,Z1030,Z1030⟩,⟨(R u37 Z1960 37),Z5737,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6944 u16 16) u80 80),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1040 u88 88),Z5124,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1971 37),(R Z5748 u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2792,Z6954,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z186 72),Z3813,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5321,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2278 37),Z6000,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2945 121),Z7151,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4658 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,Z5424,Z1500,Z1500⟩,⟨Z2433,(R (R Z6335 u16 16) u80 80),Z2433,Z2433⟩,⟨Z3188,(R (R Z7476 u16 16) u80 80),Z3188,Z3188⟩⟩,⟨⟨(R Z773 u80 80),(R Z5008 u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R (R Z5547 u36 36) u56 56),Z1606,Z1606⟩,⟨Z2626,Z6773,Z2626,Z2626⟩,⟨Z3309,Z7838,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R Z5155 u36 36),Z1101,Z1101⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z5775 u36 36) u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2836,Z7011,Z2836,Z2836⟩⟩,⟨⟨(R u72 Z287 72),Z3862,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1358 u74 74),Z5345,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2329,Z6079,Z2329,Z2329⟩,⟨(R u121 Z2980 121),(R (R Z7304 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z642,Z4914,Z642,Z642⟩,⟨Z1516,Z5451,Z1516,Z1516⟩,⟨Z2475,(R Z6420 u85 85),Z2475,Z2475⟩,⟨Z3207,Z7531,Z3207,Z3207⟩⟩,⟨⟨Z908,Z5034,Z908,Z908⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z5594 u56 56),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6795,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3353⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3670,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1140,Z5184,Z1140,Z1140⟩,⟨(R u121 Z2106 121),(R Z5819 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2858,(R (R (R Z7069 u16 16) u80 80) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R u72 Z392 72),Z4074,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1393 91),Z5371,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2367,Z6146,Z2367,Z2367⟩,⟨Z3091,(R (R (R Z7412 u16 16) u80 80) u85 85),Z3091,Z3091⟩⟩,⟨⟨(R u10 Z678 10),Z4949,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1540,Z5474,Z1540,Z1540⟩,⟨(R Z2537 u97 97),Z6620,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3258,(R Z7611 u85 85),Z3258,Z3258⟩⟩,⟨⟨Z933,Z5065,Z933,Z933⟩,⟨(R u98 Z1847 98),Z5642,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2691,Z6860,Z2691,Z2691⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3750,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1194,Z5240,Z1194,Z1194⟩,⟨(R Z2220 u108 108),(R Z5857 u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2923 57),(R Z7098 u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u10 Z472 10),Z4418,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1426 91),(R Z5393 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,(R (R Z6306 u16 16) u80 80),Z2404,Z2404⟩,⟨(R u121 Z3138 121),(R (R Z7443 u16 16) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4971,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1560 27),Z5508,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2581 98),Z6720,(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨(R Z3286 u56 56),Z7792,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R u91 Z980 91),Z5089,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),(R Z5710 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2729 101),Z6924,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3568,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1051,Z5131,Z1051,Z1051⟩,⟨(R u101 Z1985 101),Z5752,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2802 u102 102),(R Z6965 u85 85),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3818,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5327,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2290 37),Z6022,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2950 57),Z7165,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z565,Z4670,Z565,Z565⟩,⟨Z1504,Z5429,Z1504,Z1504⟩,⟨Z2437,(R (R Z6342 u16 16) u80 80),Z2437,Z2437⟩,⟨Z3195,(R (R Z7480 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z836 1),(R (R Z5017 u36 36) u56 56),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1636,Z5567,Z1636,Z1636⟩,⟨Z2633,(R (R Z6779 u16 16) u80 80),Z2633,Z2633⟩,Z3313⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨(R u24 Z1106 24),Z5171,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z5783 u36 36) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2841,Z7022,Z2841,Z2841⟩⟩,⟨⟨(R Z322 u8 8),Z3873,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1380 91),Z5352,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,Z6094,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7324 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z647,Z4924,Z647,Z647⟩,⟨Z1522,(R Z5460 u56 56),Z1522,Z1522⟩,⟨(R Z2485 u80 80),(R Z6446 u85 85),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3211,Z7545,Z3211,Z3211⟩⟩,⟨⟨Z916,(R Z5038 u56 56),Z916,Z916⟩,⟨(R Z1786 u36 36),Z5602,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2676,Z6805,Z2676,Z2676⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3692,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5190,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z5834 u56 56),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2890,(R (R Z7076 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4150 u36 36),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u27 Z1397 27),(R Z5376 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2377 u102 102),Z6160,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3101 u108 108),(R (R (R Z7418 u16 16) u80 80) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u10 Z688 10),Z4955,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1544,Z5487,Z1544,Z1544⟩,⟨Z2554,Z6666,Z2554,Z2554⟩,⟨Z3264,(R Z7630 u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u27 Z938 27),Z5074,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1854,(R Z5659 u56 56),Z1854,Z1854⟩,⟨Z2695,Z6873,Z2695,Z2695⟩,Z3420⟩⟩,⟨⟨⟨Z149,Z3776,Z149,Z149⟩,⟨(R (R Z1198 u85 85) u88 88),Z5289,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2226 44),(R Z5871 u56 56),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2932 121),(R Z7104 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z481 10),Z4526,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1430 91),(R Z5399 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,(R (R Z6315 u16 16) u80 80),Z2415,Z2415⟩,⟨(R u121 Z3149 121),(R (R Z7457 u16 16) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z739,Z4977,Z739,Z739⟩,⟨(R u27 Z1570 27),Z5518,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u98 Z2586 98),(R (R Z6733 u16 16) u80 80),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3292,Z7803,Z3292,Z3292⟩⟩,⟨⟨(R u24 Z1001 24),Z5093,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1897 101),(R Z5721 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2740 101),(R (R Z6935 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1066,Z5136,Z1066,Z1066⟩,⟨(R u101 Z1995 101),(R Z5763 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2806,Z6983,Z2806,Z2806⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3824,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u10 Z1324 10),Z5334,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2310 101),(R (R Z6044 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2955 57),(R (R Z7293 u16 16) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4726,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1508,(R Z5433 u36 36),Z1508,Z1508⟩,⟨Z2443,Z6366,Z2443,Z2443⟩,⟨Z3199,(R (R Z7484 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z872 65),Z5022,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5579,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2644,(R (R Z6785 u16 16) u80 80),Z2644,Z2644⟩,Z3317⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3647,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u24 Z1110 24),Z5175,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u72 Z2055 72),Z5789,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2847,Z7029,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z331 72),Z3880,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1384 91),(R Z5359 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2354 u38 38),Z6114,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7402 u16 16) u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z665,Z4934,Z665,Z665⟩,⟨Z1529,(R Z5465 u36 36),Z1529,Z1529⟩,⟨(R u57 Z2499 57),Z6572,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3239,(R Z7585 u85 85),Z3239,Z3239⟩⟩,⟨⟨Z922,(R Z5043 u56 56),Z922,Z922⟩,⟨Z1800,(R (R Z5613 u36 36) u56 56),Z1800,Z1800⟩,⟨Z2680,(R Z6813 u85 85),Z2680,Z2680⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3727,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1149 24),Z5201,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2170,Z5844,Z2170,Z2170⟩,⟨Z2897,(R (R Z7080 u16 16) u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4274 u36 36),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1402 27),(R Z5380 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,(R (R Z6236 u16 16) u80 80),Z2382,Z2382⟩,⟨(R u57 Z3106 57),(R (R (R Z7422 u16 16) u80 80) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z695 u16 16),Z4959,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1548,Z5494,Z1548,Z1548⟩,⟨(R u98 Z2570 98),Z6698,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3270,Z7772,Z3270,Z3270⟩⟩,⟨⟨(R u27 Z954 27),(R Z5078 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1863,(R Z5670 u36 36),Z1863,Z1863⟩,⟨Z2699,(R (R Z6886 u16 16) u80 80),Z2699,Z2699⟩,Z3446⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3792,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1206 24),Z5300,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2233 44),(R (R Z5969 u16 16) u80 80),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2936 121),Z7142,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4550,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1469,(R Z5404 u56 56),Z1469,Z1469⟩,⟨Z2421,(R (R Z6319 u16 16) u80 80),Z2421,Z2421⟩,⟨Z3172,(R (R Z7462 u16 16) u80 80),Z3172,Z3172⟩⟩,⟨⟨Z761,(R Z4992 u36 36),Z761,Z761⟩,⟨(R u91 Z1585 91),Z5530,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2600,Z6740,Z2600,Z2600⟩,⟨Z3297,Z7810,Z3297,Z3297⟩⟩,⟨⟨Z1013,Z5099,Z1013,Z1013⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z5734 u56 56),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6941 u16 16) u80 80),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1097 24),Z5146,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u101 Z1999 101),(R Z5771 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2830 u56 56),Z7006,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3854,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1351,Z5339,Z1351,Z1351⟩,⟨(R u101 Z2317 101),Z6066,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2976 121),(R (R Z7299 u16 16) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z618,Z4909,Z618,Z618⟩,⟨Z1512,Z5441,Z1512,Z1512⟩,⟨(R u44 Z2452 44),Z6398,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3203,(R (R Z7488 u16 16) u80 80),Z3203,Z3203⟩⟩,⟨⟨Z904,Z5028,Z904,Z904⟩,⟨(R u98 Z1753 98),Z5587,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2651,(R (R Z6790 u16 16) u80 80),Z2651,Z2651⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R Z5179 u56 56),Z1114,Z1114⟩,⟨(R u121 Z2093 121),Z5799,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2854,Z7062,Z2854,Z2854⟩⟩,⟨⟨Z352,Z3886,Z352,Z352⟩,⟨(R u91 Z1389 91),Z5365,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2359,Z6134,Z2359,Z2359⟩,⟨Z3052,(R (R Z7407 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨Z670,Z4943,Z670,Z670⟩,⟨Z1535,(R Z5470 u36 36),Z1535,Z1535⟩,⟨(R u121 Z2523 121),Z6598,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3246,(R Z7606 u85 85),Z3246,Z3246⟩⟩,⟨⟨Z929,Z5054,Z929,Z929⟩,⟨(R Z1814 u97 97),(R Z5634 u56 56),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2686,Z6835,Z2686,Z2686⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3745,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1158 24),Z5215,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2209,Z5850,Z2209,Z2209⟩,⟨(R Z2908 u88 88),Z7089,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4353 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1422 91),Z5387,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2392,(R (R (R Z6298 u16 16) u80 80) u85 85),Z2392,Z2392⟩,⟨(R u57 Z3123 57),(R (R Z7439 u16 16) u80 80),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z717,Z4964,Z717,Z717⟩,⟨Z1552,(R Z5504 u56 56),Z1552,Z1552⟩,⟨(R u98 Z2577 98),Z6706,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3277,Z7787,Z3277,Z3277⟩⟩,⟨⟨(R u91 Z971 91),Z5083,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),Z5690,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2710 37),Z6893,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3462⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3800,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z5315,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u44 Z2242 44),Z5974,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2941 121),Z7147,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4574 u36 36) u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1494 u85 85),Z5415,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2429,(R (R Z6330 u16 16) u80 80),Z2429,Z2429⟩,⟨Z3180,(R (R Z7466 u16 16) u80 80),Z3180,Z3180⟩⟩,⟨⟨Z768,(R Z4998 u56 56),Z768,Z768⟩,⟨(R u91 Z1592 91),Z5540,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2616,Z6747,Z2616,Z2616⟩,⟨Z3304,Z7816,Z3304,Z3304⟩⟩,⟨⟨Z1031,Z5116,Z1031,Z1031⟩,⟨(R u37 Z1961 37),(R Z5743 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2780,(R (R Z6945 u16 16) u80 80),Z2780,Z2780⟩,Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33953 ok33953)
