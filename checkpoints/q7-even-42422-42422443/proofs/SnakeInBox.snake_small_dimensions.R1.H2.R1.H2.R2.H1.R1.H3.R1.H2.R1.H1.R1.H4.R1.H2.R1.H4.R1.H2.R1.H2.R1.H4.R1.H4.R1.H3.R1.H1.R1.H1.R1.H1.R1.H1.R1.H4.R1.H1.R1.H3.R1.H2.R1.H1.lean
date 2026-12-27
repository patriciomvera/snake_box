import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s41681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3358983) (lf 140750105870396) (lf 57349)) (node (lf 1335331) (lf 13423345728) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268019740704) (lf 96765009854512) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608413863) (lf 792711605111881742) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 92919001325703) (lf 3227973) (lf 9445777909713082318918) (lf 92919001325703)) (node (lf 4094042157) (lf 1135006072613863476) (lf 4094042157) (lf 4094042157)) (node (lf 647235) (lf 2023504) (lf 647235) (lf 647235)) (node (lf 69826438291503) (lf 8560081965106489327636) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822122132367603810436) (lf 3506553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622741) (lf 1117019159478976612) (lf 12416622741) (lf 12416622741)) (node (lf 52232641372183) (lf 1153057310265835630) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980582645) (lf 10335420442) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719763613) (lf 136352529055844) (lf 121508719763613) (lf 121508719763613)) (node (lf 855787295844221082) (lf 846758097833058324) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364451359) (lf 107761266884616) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104664527069) (lf 9445777888822361391136) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1138823) (lf 3260687) (lf 1044942872669454404) (lf 1138823)) (node (lf 6912598055) (lf 126458870415456) (lf 6912598055) (lf 6912598055)) (node (lf 7121298999747529801888) (lf 990895278289027123) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500738601) (lf 8191237152325639897102) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2195500) (lf 3260753) (lf 1062971565098647632) (lf 2195500)) (node (lf 7449600047) (lf 139651399778430) (lf 7449600047) (lf 7449600047)) (node (lf 1053962173263921290) (lf 140749501890640) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 7449944113) (lf 8560181044298291658772) (lf 7449944113) (lf 7449944113))) (node (node (lf 14429642899) (lf 1597596) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 720650710592782344) (lf 1515687) (lf 1515687)) (node (lf 8255152219) (lf 7231790284410349322248) (lf 8255152219) (lf 8255152219)) (node (lf 2039929) (lf 9445732849527552720922) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572064459407374) (lf 15033663584) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11658630518499585720364) (lf 1071955127537877012) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1144037465621446814) (lf 1062924286098538504) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304358985951) (lf 891809488611885104) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 565253) (lf 3490079) (lf 8707863109667572662340) (lf 565253)) (node (lf 10920940896786848227366) (lf 86871887937566) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1459221259480481796) (lf 13154312260) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960547) (lf 1071934784022380558) (lf 7449960547) (lf 7449960547))) (node (node (lf 1812111379) (lf 3162463) (lf 130856782774366) (lf 1812111379)) (node (lf 1071961176664227982) (lf 9150620980841263448104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 184724396580942) (lf 15973376110) (lf 184724396580942) (lf 184724396580942)) (node (lf 958563) (lf 9445723839029763080212) (lf 958563) (lf 958563))) (node (node (lf 88520954912905) (lf 15033983072) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825639449) (lf 1112510063367127048) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 8559982879317617229832) (lf 16846119067) (lf 16846119067)) (node (lf 8523833403) (lf 8781496943784004911136) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365592719) (lf 13423149096) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697948) (lf 1044933530176258074) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345490653) (lf 8781650052977196253192) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808609) (lf 129754184122416) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 79187223900077411688054791) (lf 3473717) (lf 120959567364166) (lf 79187223900077411688054791)) (node (lf 15637749897) (lf 116558702215212) (lf 15637749897) (lf 15637749897)) (node (lf 127007083520135) (lf 135802974240838) (lf 127007083520135) (lf 127007083520135)) (node (lf 8389500973) (lf 8781695092272004923406) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182981059645284720658) (lf 3285391) (lf 9445804943405474496604) (lf 10182981059645284720658)) (node (lf 12886352040) (lf 139651399532588) (lf 12886352040) (lf 12886352040)) (node (lf 51132995510293) (lf 1044957166320730163) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056403) (lf 8707655920994969059354) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426501148690) (lf 117660831678550) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16711622825) (lf 9529876494) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218653) (lf 792708306576998408) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889361469) (lf 1062937480238071840) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88521357631641) (lf 17046683692) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114341567) (lf 999887084515123232) (lf 17114341567) (lf 17114341567)) (node (lf 57731139264581) (lf 6493947546356924235790) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304358969537) (lf 8560172059089269456956) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 155655) (lf 3211529) (lf 8781695117560772362300) (lf 155655)) (node (lf 1859747) (lf 138551351017536) (lf 1859747) (lf 1859747)) (node (lf 141300197744817) (lf 16577331248) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394278) (lf 8707655914397899292686) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 110512261111941) (lf 3211591) (lf 14764703824) (lf 110512261111941)) (node (lf 7315365933) (lf 102265051185210) (lf 7315365933) (lf 7315365933)) (node (lf 876611) (lf 135804450734160) (lf 876611) (lf 876611)) (node (lf 140203773452463) (lf 103364025614356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957885309060) (lf 3416479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16443154581) (lf 135802974158899) (lf 16443154581) (lf 16443154581)) (node (lf 122609976631495) (lf 6936615357632695353352) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549813) (lf 1071941381092147226) (lf 16980549813) (lf 16980549813))) (node (node (lf 990895282853224602) (lf 13423018008) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1126004372998078618) (lf 1112497969544347668) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664121374) (lf 8781532959386884407304) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345000124) (lf 7305757426680649449520) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1204363) (lf 3277077) (lf 120959433146436) (lf 1204363)) (node (lf 11342766215) (lf 15435874404) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933327044768) (lf 1044938475629772860) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608430249) (lf 9445615749340171108366) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1215997190170861574) (lf 3473749) (lf 1071984262045827152) (lf 1215997190170861574)) (node (lf 97318524477583) (lf 1144031963566293078) (lf 97318524477583) (lf 97318524477583)) (node (lf 129757137707204) (lf 14765416540) (lf 129757137707204) (lf 129757137707204)) (node (lf 8657936489) (lf 1044916484390387732) (lf 8657936489) (lf 8657936489))) (node (node (lf 7895918115861830975622) (lf 1138732) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466535) (lf 882803942382665736) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 8117233999950018412552) (lf 6376087579) (lf 6376087579)) (node (lf 13872496543863466164280) (lf 9445804907121590779930) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606352326811) (lf 16912711804) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187765) (lf 792718200235491354) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329693) (lf 122054918258696) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358756543) (lf 8560181059691454447664) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13221568645) (lf 3375401) (lf 8781695121958818873412) (lf 13221568645)) (node (lf 10920940896786848227336) (lf 1144001177240715294) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 954875284611965122) (lf 1112511166905303108) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1007723) (lf 127552879132686) (lf 1007723) (lf 1007723))) (node (node (lf 10134659219) (lf 3342687) (lf 140753058660456) (lf 10134659219)) (node (lf 3288719401) (lf 864793387331960876) (lf 3288719401) (lf 3288719401)) (node (lf 5704933395) (lf 17181335680) (lf 5704933395) (lf 5704933395)) (node (lf 811059) (lf 9445795896623801139220) (lf 811059) (lf 811059))) (node (node (lf 6789122479188201341064) (lf 16644137080) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120705081) (lf 1112516660436992008) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 6936696422425988169736) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 8191237162221244547104) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843104910) (lf 11677319212) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 1153006175592538138) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 9445777875628221857800) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067577) (lf 8560280138883256778800) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 130855172161606) (lf 13355786375)) (node (lf 128105521160329) (lf 136349911810092) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466154191170060422) (lf 999907980940656710) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16913375466) (lf 7231817312605183361044) (lf 16913375466) (lf 16913375466))) (node (node (lf 86321931657363) (lf 3482023) (lf 8781713150650979549278) (lf 86321931657363)) (node (lf 417827) (lf 1008916280579457088) (lf 417827) (lf 417827)) (node (lf 117112149942421) (lf 1153043562411065438) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 882790194729222170) (lf 1728691) (lf 1728691))) (node (node (lf 8043492070650799079562) (lf 139651064234110) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228358203) (lf 990869989521514510) (lf 4228358203) (lf 4228358203)) (node (lf 8265136760400524181660) (lf 8560081958509419560968) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 114852675792889672658419772) (lf 127554087092256) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123705863954585) (lf 136351119769646) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819226783) (lf 1062937480976498720) (lf 12819226783) (lf 12819226783)) (node (lf 13134604257418583777378) (lf 8559982882616152113166) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 141304224555201) (lf 108864268189756) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 548883) (lf 3195149) (lf 8191246189211708604484) (lf 548883)) (node (lf 12080971938) (lf 1638500) (lf 12080971938) (lf 12080971938)) (node (lf 141300197728441) (lf 1062946277069520944) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 103363622961166) (lf 1908841) (lf 1908841))) (node (node (lf 900812293645844612) (lf 3195211) (lf 15972810832) (lf 900812293645844612)) (node (lf 7315267629) (lf 1008911880117026880) (lf 7315267629) (lf 7315267629)) (node (lf 1794253) (lf 127551335628880) (lf 1794253) (lf 1794253)) (node (lf 139654017630382) (lf 8191237155624174780436) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 516147) (lf 135805658841139) (lf 516147) (lf 516147)) (node (lf 1108007568553951430) (lf 8117206978352254140424) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 991351) (lf 127553684439066) (lf 991351) (lf 991351))) (node (node (lf 18144022454287) (lf 1277996) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311931) (lf 135799618797588) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 8117459179931387346952) (lf 123710025162911) (lf 123710025162911)) (node (lf 2089087) (lf 7305793455477668479024) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3473689) (lf 130855037943876) (lf 1597587)) (node (lf 11745419399) (lf 139654889193596) (lf 11745419399) (lf 11745419399)) (node (lf 680003) (lf 1112518862949941308) (lf 680003) (lf 680003)) (node (lf 128108541313192) (lf 8191246159524894654478) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9961593105864873598982) (lf 3408215) (lf 1153052355081388112) (lf 9961593105864873598982)) (node (lf 131403519221903) (lf 1135043456009207928) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465167) (lf 15570722920) (lf 5436465167) (lf 5436465167)) (node (lf 8657936433) (lf 120956211920916) (lf 8657936433) (lf 8657936433))) (node (node (lf 18143619751945) (lf 12483387450) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023615) (lf 74772159815688) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 6493947543058389352456) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284712) (lf 8191147090228696973344) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606352326799) (lf 13423067166) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100906021045) (lf 84667764465690) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329633) (lf 140746616209416) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099734106334) (lf 990888681219424304) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1105927) (lf 3162411) (lf 9445804930211334963268) (lf 1105927)) (node (lf 97318121824393) (lf 1008898685977493544) (lf 97318121824393) (lf 97318121824393)) (node (lf 954875284410613892) (lf 1071964470836232243) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040943843) (lf 8191345238716696985614) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161207443) (lf 3424613) (lf 8560289170271767347292) (lf 14161207443)) (node (lf 4362477609) (lf 1008911876090232876) (lf 4362477609) (lf 4362477609)) (node (lf 14295916691) (lf 1044956071842349148) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 8560009910810986151962) (lf 2007267) (lf 2007267))) (node (node (lf 828750302635278472) (lf 17047249022) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526453) (lf 1153019920025387016) (lf 12953526453) (lf 12953526453)) (node (lf 1567320846287716436) (lf 87970057289736) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 17114816699) (lf 9445615759235775758368) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342749209) (lf 1638444) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341791) (lf 87966299349024) (lf 4228341791) (lf 4228341791)) (node (lf 140752589652128) (lf 7231790287708884205582) (lf 140752589652128) (lf 140752589652128)) (node (lf 8658067521) (lf 8707863098672456384560) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 8781641079862801956934) (lf 13355901063)) (node (lf 7181131821) (lf 864786796436258862) (lf 7181131821) (lf 7181131821)) (node (lf 128106595147913) (lf 1062958375723958342) (lf 128106595147913) (lf 128106595147913)) (node (lf 16913375436) (lf 87970862596116) (lf 16913375436) (lf 16913375436))) (node (node (lf 117108525670547) (lf 3506547) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 9298276011418640646208) (lf 1466531) (lf 1466531)) (node (lf 134704470204565) (lf 1112518865902731368) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131109) (lf 8707745992987516633114) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521223397525) (lf 1144021520219095098) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341787) (lf 1044933529370951694) (lf 4228341787) (lf 4228341787)) (node (lf 9298167940976408625308) (lf 7305757404690416893960) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067180253) (lf 8191345248612301635616) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123708011454621) (lf 123157382692916) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 1153009474127421472) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 7305631307199385174030) (lf 61029942616135) (lf 61029942616135)) (node (lf 1157564758855778496) (lf 8707755018878469062716) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 9445624786226239815748) (lf 1138821)) (node (lf 12080971908) (lf 17047289982) (lf 12080971908) (lf 12080971908)) (node (lf 106115288670369) (lf 12616958003) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032807) (lf 7305793436785970806798) (lf 8121032807) (lf 8121032807))) (node (node (lf 1171595) (lf 3342667) (lf 1062970465587003472) (lf 1171595)) (node (lf 7449485359) (lf 13423050852) (lf 7449485359) (lf 7449485359)) (node (lf 1925315) (lf 130849266335795) (lf 1925315) (lf 1925315)) (node (lf 7449976913) (lf 9445615752638705991700) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671562903) (lf 10201686040) (lf 10671562903) (lf 10671562903)) (node (lf 974871) (lf 1112467182413004808) (lf 974871) (lf 974871)) (node (lf 9076798001593970114710) (lf 8781289765007005958152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 8560280126788628873242) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165839) (lf 12886179904) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977645) (lf 1062930883168067604) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699579551) (lf 9445624753240890982408) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634616894) (lf 8191237171017337569328) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 73733) (lf 3277083) (lf 8707854102468317904964) (lf 73733)) (node (lf 1384489) (lf 109961363685400) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 1112497972765573188) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 9530114062) (lf 7449976939) (lf 7449976939))) (node (node (lf 95667109314694) (lf 3178845) (lf 130856648556636) (lf 95667109314694)) (node (lf 1071961176731410598) (lf 109962437885992) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449862223) (lf 15839158380) (lf 7449862223) (lf 7449862223)) (node (lf 7047094321) (lf 130851816718356) (lf 7047094321) (lf 7047094321))) (node (node (lf 10330428896601853558792) (lf 1638595) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361316282518) (lf 12013600776) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 693629114774667272) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315186360) (lf 7305757417884556427296) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 105014032031887) (lf 11274649640) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472861) (lf 10335182874) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010214945) (lf 8781641045777941495816) (lf 70925010214945) (lf 70925010214945)) (node (lf 9408965512754617893054) (lf 1071953475720052784) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543626759) (lf 3326251) (lf 1044943972181082182) (lf 1543626759)) (node (lf 11879653513) (lf 98966515908652) (lf 11879653513) (lf 11879653513)) (node (lf 12027736546106338197510) (lf 1153057307447263300) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742821) (lf 9445723835731228196878) (lf 7315742821) (lf 7315742821))) (node (node (lf 46730922074131) (lf 3408231) (lf 8707908158857985982556) (lf 46730922074131)) (node (lf 105564995961000) (lf 123158724870188) (lf 105564995961000) (lf 105564995961000)) (node (lf 1744981) (lf 1071977669606621276) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 792718202181648410) (lf 2023651) (lf 2023651))) (node (node (lf 1270046982769172498) (lf 107214867234874) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 12953526441) (lf 882803942785318926) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766813) (lf 8707583853505326350344) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 10738073632) (lf 2072701) (lf 2072701))) (node (node (lf 1297089471455674392) (lf 819244) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 8523341855) (lf 12013797408) (lf 8523341855) (lf 8523341855)) (node (lf 15772475619) (lf 8117234003248553295886) (lf 15772475619) (lf 15772475619)) (node (lf 141304359002361) (lf 8781713125362212110384) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1188963496369373188) (lf 3522881) (lf 8781650087062056714310) (lf 1188963496369373188)) (node (lf 1342130966160048162) (lf 864790094971142196) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1044945627757707400) (lf 1153030368271532102) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960495) (lf 7231916391796985692180) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516071190661) (lf 3408249) (lf 99516071190661) (lf 99516071190661)) (node (lf 11363716799950966136882) (lf 126457259802724) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1098995421161226388) (lf 1153049056546455603) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389566549) (lf 108861986488346) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572230805) (lf 13423370340) (lf 121506572230805) (lf 121506572230805)) (node (lf 105016045559963) (lf 1153019920428040206) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 8707709954294892953608) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719037) (lf 8781650066171335786528) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8265006124671624773784) (lf 12483067962) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567473) (lf 891809487940640816) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407277777123) (lf 8781370833098833657870) (lf 131407277777123) (lf 131407277777123)) (node (lf 3252619) (lf 122058407919676) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 8560280145480326545468) (lf 155653)) (node (lf 319523) (lf 117660629778496) (lf 319523) (lf 319523)) (node (lf 106115691421873) (lf 11811577904) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526599) (lf 96766553096206) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 110511187370119) (lf 3260741) (lf 8781713137456840015942) (lf 110511187370119)) (node (lf 401453) (lf 864793393506025530) (lf 401453) (lf 401453)) (node (lf 745551) (lf 120952453726259) (lf 745551) (lf 745551)) (node (lf 110621361574202983892762670) (lf 8707655917696434176020) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7822230220957885309074) (lf 3187075) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16443187381) (lf 135798813253640) (lf 16443187381) (lf 16443187381)) (node (lf 12618104422856248672278) (lf 5460875831733246869512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114389) (lf 999883785980477466) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730837) (lf 10470227992) (lf 121508719730837) (lf 121508719730837)) (node (lf 1126004373065261234) (lf 846775146168942612) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364418591) (lf 8191237149027105013768) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527037) (lf 8781713116566119088160) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1204359) (lf 3326223) (lf 1062957271447371844) (lf 1204359)) (node (lf 6912532487) (lf 136354475212896) (lf 6912532487) (lf 6912532487)) (node (lf 9445602264933595545776) (lf 990895284127760444) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121032745) (lf 8560172033800502018062) (lf 8121032745) (lf 8121032745))) (node (node (lf 17985536004) (lf 3342673) (lf 1071978764487606352) (lf 17985536004)) (node (lf 7449468943) (lf 1008922875233304660) (lf 7449468943) (lf 7449468943)) (node (lf 14832738501) (lf 140746079264848) (lf 14832738501) (lf 14832738501)) (node (lf 8657952849) (lf 8707754996888236507156) (lf 8657952849) (lf 8657952849))) (node (node (lf 10671546503) (lf 10604339230) (lf 10671546503) (lf 10671546503)) (node (lf 1515671) (lf 1112485874110955528) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 7305577260705321746440) (lf 6241869851) (lf 6241869851)) (node (lf 13872528070710259515496) (lf 8707908122574102265882) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88521357615255) (lf 1278052) (lf 88521357615255) (lf 88521357615255)) (node (lf 11658900736126696767532) (lf 1153002877057654804) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1144036915530088606) (lf 1071931485487497224) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358985919) (lf 108863462883376) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4630683653) (lf 3178785) (lf 8781650085962545086532) (lf 4630683653)) (node (lf 10920940892388331929608) (lf 109961767256094) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 11953940565910645915652) (lf 16577495108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255299691) (lf 1152999578523009038) (lf 8255299691) (lf 8255299691))) (node (node (lf 1812127763) (lf 3211615) (lf 140752387571806) (lf 1812127763)) (node (lf 1450033) (lf 837768490630152236) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 15972884590) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 8781650059574266019860) (lf 958515) (lf 958515))) (node (node (lf 101715631349909) (lf 1138788) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639541) (lf 999873890375589896) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 8707556831907562078216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 882793493264105504) (lf 8255135803) (lf 8255135803))) (node (node (lf 7010483411371519295630) (lf 11275108392) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1135012671898730652) (lf 1062947928685772826) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123710025212065) (lf 9445732839631948070920) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023808577) (lf 130853695766576) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9597689991) (lf 3522869) (lf 122059079008326) (lf 9597689991)) (node (lf 101716705222793) (lf 123155772080172) (lf 101716705222793) (lf 101716705222793)) (node (lf 1035945575462789314) (lf 13289021510) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792429613) (lf 9445777878926756741134) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980840614172431630340) (lf 3309935) (lf 8707908159957497610334) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 1008916279371497518) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 1044957171353976926) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056371) (lf 7305757414586021543962) (lf 2056371) (lf 2056371))) (node (node (lf 102815008792731) (lf 123158389817440) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622809) (lf 12013649934) (lf 16711622809) (lf 16711622809)) (node (lf 139103053717661) (lf 96766150443016) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727329366109) (lf 1153009474127659040) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 106113677910173) (lf 13423198254) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325103) (lf 1044923081459916832) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520133) (lf 7231817309306648477710) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358772929) (lf 8707746011679214305340) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 286727) (lf 3227913) (lf 891820483728162884) (lf 286727)) (node (lf 12148088995) (lf 139650862661696) (lf 12148088995) (lf 12148088995)) (node (lf 141300197744801) (lf 990888681219186736) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076843046387410583718) (lf 8781442890692871716878) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 110512261243017) (lf 3227975) (lf 14898937936) (lf 110512261243017)) (node (lf 892973) (lf 1116994972639232058) (lf 892973) (lf 892973)) (node (lf 876635) (lf 122052099571763) (lf 876635) (lf 876635)) (node (lf 139654017663206) (lf 7305793440084505690132) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 16576544819) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631447) (lf 7231763262812585050120) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443416757) (lf 1153006175592775706) (lf 16443416757) (lf 16443416757))) (node (node (lf 990895282651873428) (lf 123155503644696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548349) (lf 81369229582356) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424395685918) (lf 9445615746041636225032) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872513899808129212) (lf 103365904662576) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335435) (lf 3326229) (lf 122058944790596) (lf 1335435)) (node (lf 15503532199) (lf 16643981412) (lf 15503532199) (lf 15503532199)) (node (lf 9445602263833815416992) (lf 1112516663926652988) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835670185) (lf 891790796914212878) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1216014782356905990) (lf 3490133) (lf 1153049056546455632) (lf 1216014782356905990)) (node (lf 131403519221927) (lf 1117015863360159840) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465223) (lf 16577691740) (lf 5436465223) (lf 5436465223)) (node (lf 7315726417) (lf 1062930883168305172) (lf 7315726417) (lf 7315726417))) (node (node (lf 1253401) (lf 1597484) (lf 1253401) (lf 1253401)) (node (lf 1466519) (lf 891787497708085256) (lf 1466519) (lf 1466519)) (node (lf 6107586587) (lf 8559955857719852957704) (lf 6107586587) (lf 6107586587)) (node (lf 141303956283625) (lf 792721500716531744) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521357582479) (lf 17046929534) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187741) (lf 846761396367941658) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690051105) (lf 127552476479496) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204578824415) (lf 8707755012281399296048) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1220741) (lf 3408169) (lf 9445777908613570691140) (lf 1220741)) (node (lf 11879653543) (lf 92369446076456) (lf 11879653543) (lf 11879653543)) (node (lf 7822338331541218279556) (lf 1044942877702815812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040960235) (lf 129751902421006) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403094675) (lf 3490145) (lf 130857722298476) (lf 10403094675)) (node (lf 4362477615) (lf 109963645501484) (lf 4362477615) (lf 4362477615)) (node (lf 6107619411) (lf 17180917879) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 9445804903823055896596) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 720660063086346376) (lf 16644595832) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3825541145) (lf 1062947927477813256) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861204) (lf 7231844327605877866504) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 8560172043696106668064) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843072142) (lf 12080021548) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592315) (lf 1153019921233346586) (lf 4362592315) (lf 4362592315)) (node (lf 123709958095008) (lf 8781713103371979554824) (lf 123709958095008) (lf 123709958095008)) (node (lf 70926889590881) (lf 8707854091473201627184) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 10134610055) (lf 3178813) (lf 140750776959046) (lf 10134610055)) (node (lf 8560118009301034123400) (lf 138548935098412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1035945575395639430) (lf 1044943977214443590) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906717900) (lf 693635711844433940) (lf 15906717900) (lf 15906717900))) (node (node (lf 99516071190675) (lf 3359091) (lf 9445804944504986124382) (lf 99516071190675)) (node (lf 417811) (lf 1008911876358930496) (lf 417811) (lf 417811)) (node (lf 134705007206597) (lf 1153057309192093790) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056518695862450) (lf 107762474844186) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618172539944263818) (lf 107213658816552) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124059) (lf 990890333842407438) (lf 4094124059) (lf 4094124059)) (node (lf 9298167940976811344028) (lf 8707655911099364409352) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768237) (lf 129753110380576) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123708011454623) (lf 102266661453876) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325167) (lf 1071944679626792992) (lf 17114325167) (lf 17114325167)) (node (lf 13134568226422340206660) (lf 6493974567954688507918) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 1157564759124410592) (lf 8117459208518689669180) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 548899) (lf 3244301) (lf 8560181070686570725444) (lf 548899)) (node (lf 11275616388) (lf 15436677222) (lf 11275616388) (lf 11275616388)) (node (lf 106115557105825) (lf 1112519961656279088) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274597) (lf 8117414147233648443406) (lf 7047274597) (lf 7047274597))) (node (node (lf 7379454317793297612932) (lf 3244363) (lf 17180917840) (lf 7379454317793297612932)) (node (lf 7315365933) (lf 1116998271174115392) (lf 7315365933) (lf 7315365933)) (node (lf 1925325) (lf 135805256138832) (lf 1925325) (lf 1925325)) (node (lf 1144045712696983726) (lf 8560172037099036901396) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5838659603) (lf 3441023) (lf 5838659603) (lf 5838659603)) (node (lf 417831) (lf 140754065293363) (lf 417831) (lf 417831)) (node (lf 1108007568553951382) (lf 8190993954647226564616) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040503) (lf 129752707727386) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165851) (lf 11678220334) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064504365) (lf 9932529684) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862815) (lf 8191246156226359771144) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023726687) (lf 882802289357127728) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597603) (lf 3490073) (lf 140750642741316) (lf 1597603)) (node (lf 15503581351) (lf 109961633005592) (lf 15503581351) (lf 15503581351)) (node (lf 811075) (lf 1071960072789655603) (lf 811075) (lf 811075)) (node (lf 1117020816129196200) (lf 8560181040999756775438) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 96217938911367) (lf 3424599) (lf 122060555403356) (lf 96217938911367)) (node (lf 131403384938639) (lf 864777994169057310) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989319) (lf 15570231400) (lf 6375989319) (lf 6375989319)) (node (lf 7315529777) (lf 122055723565076) (lf 7315529777) (lf 7315529777))) (node (node (lf 31337759285257) (lf 13087752250) (lf 31337759285257) (lf 31337759285257)) (node (lf 1368215) (lf 98415418146824) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 6936669400828223897608) (lf 14832853203) (lf 14832853203)) (node (lf 9445854497302812360888) (lf 8560081971703559094304) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122608365609119) (lf 117658348077086) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021021) (lf 98416626106394) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010313297) (lf 8191345235418162102280) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099734106302) (lf 999895880608383024) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1006706695) (lf 3195179) (lf 13288210502) (lf 1006706695)) (node (lf 128104984289447) (lf 1116985077034582056) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 1071964475467087940) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 8560280120191559106574) (lf 16846282987) (lf 16846282987))) (node (node (lf 14161240211) (lf 3457381) (lf 8707863122861712195676) (lf 14161240211)) (node (lf 11215908654132681343016) (lf 1116998268757737516) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698602707) (lf 1044956067815817308) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 8707583863400931000346) (lf 2007251) (lf 2007251))) (node (node (lf 828750302635262088) (lf 107212853936152) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622761) (lf 1153057303420731400) (lf 12416622761) (lf 12416622761)) (node (lf 1567320846489067604) (lf 8117288043145546956808) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 16846250171) (lf 891800692518862880) (lf 16846250171) (lf 16846250171))) (node (node (lf 53328528793625) (lf 14227767340) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341883) (lf 87968916832288) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 7305577264003856629774) (lf 6913040483) (lf 6913040483)) (node (lf 8658034785) (lf 8781650074967428808752) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 9445723866517553774662) (lf 13356032135)) (node (lf 3959808035) (lf 95667981418542) (lf 3959808035) (lf 3959808035)) (node (lf 128106595131529) (lf 1062958371697426502) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 8560009907512451268628) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 3539315) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466515) (lf 9372062987713613070400) (lf 1466515) (lf 1466515)) (node (lf 1098999269653364932) (lf 1071984266676387944) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131093) (lf 8781532969282489057306) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914654638235) (lf 1008911878976176192) (lf 103914654638235) (lf 103914654638235)) (node (lf 8254906427) (lf 1112516660839645198) (lf 8254906427) (lf 8254906427)) (node (lf 1826911) (lf 103363220307976) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 8560280130087163756576) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 123708011454617) (lf 105565599039546) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356260897) (lf 1153057305031344160) (lf 35738356260897) (lf 35738356260897)) (node (lf 61029808365639) (lf 87970459942926) (lf 61029808365639) (lf 61029808365639)) (node (lf 1157563659344150720) (lf 8781541995173441486908) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 13153992772) (lf 1204357)) (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 12617932860) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274537) (lf 882783597659455502) (lf 7047274537) (lf 7047274537))) (node (node (lf 1269899) (lf 3178833) (lf 1071977664975962192) (lf 1269899)) (node (lf 61026184060943) (lf 126457260245094) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 130853897093200) (lf 1925339) (lf 1925339)) (node (lf 7449976881) (lf 891794095449096212) (lf 7449976881) (lf 7449976881))) (node (node (lf 10268893319) (lf 13087473688) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 666607515064238088) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 9445372551661757775880) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 9445723842328297963546) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915351) (lf 1638556) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311925) (lf 1062930883906732052) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144037465621479638) (lf 9127460872) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 115457138711701987074490430) (lf 8560172052492199690288) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1409359877) (lf 3293467) (lf 8781641078763290329156) (lf 1409359877)) (node (lf 26940786663433) (lf 954846689523761176) (lf 26940786663433) (lf 26940786663433)) (node (lf 1859779) (lf 107764152664132) (lf 1859779) (lf 1859779)) (node (lf 7315742819) (lf 990869989521752078) (lf 7315742819) (lf 7315742819))) (node (node (lf 95668115988618) (lf 3195229) (lf 140752253354076) (lf 95668115988618)) (node (lf 1071953480082833550) (lf 1035937876733116456) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6375989263) (lf 15838666860) (lf 6375989263) (lf 6375989263)) (node (lf 8657707057) (lf 140747421515796) (lf 8657707057) (lf 8657707057))) (node (node (lf 88520954929301) (lf 14228676692) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515577) (lf 16577003528) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 84671522357256) (lf 16846151899) (lf 16846151899)) (node (lf 2056315) (lf 103364830920736) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076303) (lf 95668786282536) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971869) (lf 12013748250) (lf 139100905971869) (lf 139100905971869)) (node (lf 12987084341976450695200) (lf 9445723832432693313544) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 120958090969136) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 1062958370958999622) (lf 4764852231)) (node (lf 15637815465) (lf 102265050841132) (lf 15637815465) (lf 15637815465)) (node (lf 12027736550504384708614) (lf 108857020432435) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389501035) (lf 8560289127390813863950) (lf 8389501035) (lf 8389501035))) (node (node (lf 46732801155093) (lf 3424615) (lf 8781695135152958406748) (lf 46732801155093)) (node (lf 11879694504) (lf 13422592044) (lf 11879694504) (lf 11879694504)) (node (lf 51132995625029) (lf 1112519964609069148) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023635) (lf 96767358402586) (lf 2023635) (lf 2023635))) (node (node (lf 1270064574955216914) (lf 13423050891) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 12953526425) (lf 891790796242968590) (lf 12953526425) (lf 12953526425)) (node (lf 123709890928845) (lf 8781370829800298774536) (lf 123709890928845) (lf 123709890928845)) (node (lf 68727732019293) (lf 990879885126402080) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10625756967207516225560) (lf 15435874348) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575611) (lf 10738393120) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 8559955861018387841038) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002337) (lf 7305793462074738245692) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1188972292462395396) (lf 3547567) (lf 9445732873716808532038) (lf 1188972292462395396)) (node (lf 1342130966965370924) (lf 109963243651124) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1044945627757707400) (lf 655411) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523735143) (lf 792714903646765076) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136316053) (lf 3424633) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716797751741530132) (lf 136352864600164) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9003002017000365523092) (lf 1153049059969204328) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566517) (lf 8191246166121964421146) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719730843) (lf 126457260564582) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001528627387) (lf 806229005626982420) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332690001951) (lf 8781496930589865377800) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653533) (lf 9445732852826087604256) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1008911880453079196) (lf 126456320278586) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 70922862567457) (lf 891809491229130800) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608643271) (lf 9445453619753585475598) (lf 128108608643271) (lf 128108608643271)) (node (lf 3318163) (lf 127555966140476) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3424519) (lf 8560289152679581302844) (lf 286725)) (node (lf 811043) (lf 123158187999296) (lf 811043) (lf 811043)) (node (lf 106115691421857) (lf 12013928496) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143297191) (lf 8117360104038119899150) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 92919001325701) (lf 3342661) (lf 9445795924111591833670) (lf 92919001325701)) (node (lf 7315267629) (lf 954865386053599290) (lf 7315267629) (lf 7315267629)) (node (lf 876623) (lf 120958292295760) (lf 876623) (lf 876623)) (node (lf 131407411994799) (lf 8781442893991406600212) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058197) (lf 98416223772692) (lf 12685058197) (lf 12685058197)) (node (lf 12618104419007622332438) (lf 5903597689503081414664) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114357) (lf 1044919782925271066) (lf 16712114357) (lf 16712114357))) (node (node (lf 846764701413228692) (lf 10200907800) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9224227824150620029082) (lf 1112496870032703508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664186958) (lf 8560172030501967134728) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104127525053) (lf 9445795903220870905888) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335431) (lf 3473683) (lf 1071964470836330564) (lf 1335431)) (node (lf 11342766243) (lf 138553498501216) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545760) (lf 1044938474622779443) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835915977) (lf 8707745986390446866446) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3375445) (lf 1153043558988234832) (lf 1171471)) (node (lf 61026049777679) (lf 1135023664799907924) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480325) (lf 140754065293392) (lf 15906480325) (lf 15906480325)) (node (lf 8657952817) (lf 9932767252) (lf 8657952817) (lf 8657952817))) (node (node (lf 14429708439) (lf 13087522846) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 846751500763291656) (lf 2023609) (lf 2023609)) (node (lf 6376087635) (lf 666607517010395144) (lf 6376087635) (lf 6376087635)) (node (lf 113643749955258445950943288) (lf 8781695098869074690074) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521357615247) (lf 15436316774) (lf 88521357615247) (lf 88521357615247)) (node (lf 11658900734477227950124) (lf 1153019920830693396) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1843297) (lf 1152996279988125704) (lf 1843297) (lf 1843297)) (node (lf 141304358887647) (lf 8117459201921619902512) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10000343173) (lf 3211553) (lf 9445732872617296904260) (lf 10000343173)) (node (lf 10920940896786378440712) (lf 963857192145567774) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 117111747322053) (lf 990899682174271556) (lf 117111747322053) (lf 117111747322053)) (node (lf 909419) (lf 120955809267726) (lf 909419) (lf 909419))) (node (node (lf 5570256915) (lf 3277151) (lf 129757942218856) (lf 5570256915)) (node (lf 26941189365801) (lf 864790088797028396) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 16577839214) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 8707908119275567382548) (lf 974931) (lf 974931))) (node (node (lf 101715094446217) (lf 1597540) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543145) (lf 999897532694511624) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 8781343808202534502408) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 107762877497376) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191075032088930599054) (lf 126455112319016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1135011022429913244) (lf 1071941381091909658) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 141302345490593) (lf 8707908112678497615880) (lf 141302345490593) (lf 141302345490593)) (node (lf 8658083937) (lf 140749300564016) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 127556637229126) (lf 10134560903)) (node (lf 128105521225897) (lf 10469802028) (lf 128105521225897) (lf 128105521225897)) (node (lf 963880284776317062) (lf 16577511494) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13429788191944845590572) (lf 8781713106670514438158) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10182981059645083369476) (lf 3441009) (lf 8781695136252470034526) (lf 10182981059645083369476)) (node (lf 434227) (lf 9297996781644673400884) (lf 434227) (lf 434227)) (node (lf 121510330785989) (lf 1044957167327445086) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859795) (lf 103364428267546) (lf 1859795) (lf 1859795))) (node (node (lf 120407194837147) (lf 136352529350776) (lf 120407194837147) (lf 120407194837147)) (node (lf 9150449853405299277976) (lf 9530433550) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053652125) (lf 8117360100739585015816) (lf 139103053652125) (lf 139103053652125)) (node (lf 68726792364093) (lf 120957017227296) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123705863954589) (lf 116559910174766) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325087) (lf 1044923082466983968) (lf 12819325087) (lf 12819325087)) (node (lf 59930430971973) (lf 7305604285601620901902) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304224751841) (lf 8781532987974186729532) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 548871) (lf 3326217) (lf 108864805060676) (lf 548871)) (node (lf 12148088965) (lf 14228717652) (lf 12148088965) (lf 12148088965)) (node (lf 106115557171377) (lf 1112516663121346608) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266164902) (lf 7231970431693979353102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 756688309476966532) (lf 3342663) (lf 15570108496) (lf 756688309476966532)) (node (lf 4094042157) (lf 1135009371148746810) (lf 4094042157) (lf 4094042157)) (node (lf 1486246157188972610) (lf 122057803939920) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 131407344877742) (lf 882786896194338836) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1677910035) (lf 3539325) (lf 1677910035) (lf 1677910035)) (node (lf 466995) (lf 12013461584) (lf 466995) (lf 466995)) (node (lf 118211661586583) (lf 639585919246123016) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982617780) (lf 120956614574106) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 990895282853224596) (lf 10604478494) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 35738222026805) (lf 98416223453204) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862875) (lf 891787498379329544) (lf 140202833862875) (lf 140202833862875)) (node (lf 9335178535360133824700) (lf 8707709976285125509168) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3375385) (lf 127556503011396) (lf 1597579)) (node (lf 11745419427) (lf 138555109113976) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 1062952873400696883) (lf 565315) (lf 565315)) (node (lf 136355080093896) (lf 108861181181966) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1216014783430647814) (lf 3539285) (lf 1071986461069115472) (lf 1216014783430647814)) (node (lf 105015240155279) (lf 1135030261869674592) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376005711) (lf 16577708126) (lf 6376005711) (lf 6376005711)) (node (lf 7315726385) (lf 1071938082557263892) (lf 7315726385) (lf 7315726385))) (node (node (lf 13745439023113) (lf 13087653934) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564839) (lf 891811141637423112) (lf 1564839) (lf 1564839)) (node (lf 8255135771) (lf 8707529810309797806088) (lf 8255135771) (lf 8255135771)) (node (lf 136905641238713) (lf 96767761055776) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122606352326807) (lf 10603560990) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472891) (lf 882803943590625306) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329681) (lf 129751499767816) (lf 70925010329681) (lf 70925010329681)) (node (lf 140204578824383) (lf 8781541988576371720240) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221666949) (lf 3457321) (lf 8781713136357328388164) (lf 13221666949)) (node (lf 11342766217) (lf 783718704608559144) (lf 11342766217) (lf 11342766217)) (node (lf 918844288368394372) (lf 1112516664463523908) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906726115) (lf 130851414065166) (lf 15906726115) (lf 15906726115))) (node (node (lf 14161191059) (lf 3514795) (lf 140753327095916) (lf 14161191059)) (node (lf 3288703017) (lf 1135009369000722476) (lf 3288703017) (lf 3288703017)) (node (lf 14430150867) (lf 999920075568562268) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 720660608143589402) (lf 2023669) (lf 2023669))) (node (node (lf 828750302635278484) (lf 16912572540) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639529) (lf 1112518859460280328) (lf 8120639529) (lf 8120639529)) (node (lf 1567305453124927572) (lf 7305631303900850290696) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 17114816747) (lf 8707745996286051516448) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140077751713934) (lf 12482723884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 792721498770374688) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564941984) (lf 9445804897225986129928) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889590849) (lf 8781641067768174051376) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11208351879) (lf 3277117) (lf 8560280150977884684358) (lf 11208351879)) (node (lf 3959808045) (lf 139648446742572) (lf 3959808045) (lf 3959808045)) (node (lf 128106595147973) (lf 1112516664597741638) (lf 128106595147973) (lf 128106595147973)) (node (lf 138554371817676) (lf 84672327663636) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 117108257235091) (lf 3391859) (lf 8781713156148537688168) (lf 117108257235091)) (node (lf 1482931) (lf 9150593972437638709312) (lf 1482931) (lf 1482931)) (node (lf 121510330671253) (lf 1062977062656868403) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 8191237158922709663770) (lf 2007157) (lf 2007157))) (node (node (lf 8043618171440365453450) (lf 1116999921246863400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8254890043) (lf 999897533097164814) (lf 8254890043) (lf 8254890043)) (node (lf 9298167940976811278492) (lf 8781442887394336833544) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768221) (lf 130852622024736) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 106113677893785) (lf 105565196386356) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325151) (lf 1071955128343183392) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418583777348) (lf 6936696425724523053070) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 1157564759124410560) (lf 8191246184813662093372) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 9518817198302440767492) (lf 3260685) (lf 8707755023276515573828) (lf 9518817198302440767492)) (node (lf 98967322116228) (lf 16644636792) (lf 98967322116228) (lf 98967322116228)) (node (lf 141300197728433) (lf 882808893070671932) (lf 141300197728433) (lf 141300197728433)) (node (lf 66527500755045) (lf 8560136005003482988558) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 900812294652502150) (lf 3260747) (lf 999920069864292432) (lf 900812294652502150)) (node (lf 1433647) (lf 1144019868938387520) (lf 1433647) (lf 1433647)) (node (lf 1679499) (lf 129754385449040) (lf 1679499) (lf 1679499)) (node (lf 7449976937) (lf 8707745989688981749780) (lf 7449976937) (lf 7449976937))) (node (node (lf 5838725143) (lf 3473791) (lf 5838725143) (lf 5838725143)) (node (lf 417815) (lf 140749501890679) (lf 417815) (lf 417815)) (node (lf 1108003719927611542) (lf 8559928836122088685576) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974951) (lf 130852219371546) (lf 974951) (lf 974951))) (node (node (lf 18144022421519) (lf 12080873524) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860085) (lf 12013699092) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 8707754990291166740488) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711704186634747998) (lf 107763951239216) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 7158066364012550996100) (lf 3162395) (lf 8191345268403510935620) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 954848893110747160) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 1071960077420576828) (lf 1614019) (lf 1614019)) (node (lf 136355079848104) (lf 8781541969884674048014) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 783713206178758790) (lf 3473751) (lf 127558113624156) (lf 783713206178758790)) (node (lf 131404458745999) (lf 9371954882630858309662) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731143) (lf 16577790056) (lf 7449731143) (lf 7449731143)) (node (lf 8657903697) (lf 127553281785876) (lf 8657903697) (lf 8657903697))) (node (node (lf 31338296188937) (lf 12886040640) (lf 31338296188937) (lf 31338296188937)) (node (lf 2023591) (lf 74774777298952) (lf 2023591) (lf 2023591)) (node (lf 16846135515) (lf 7231817306008113594376) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284664) (lf 8781442900588476366880) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87421577519247) (lf 123155906297886) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138589) (lf 84670381948954) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332555735073) (lf 8560280116893024223240) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881521099733975230) (lf 1044931877553176624) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 990900775847329862) (lf 2617319431)) (node (lf 128104447402121) (lf 1134999475544096808) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736550504854511682) (lf 1071964471440556100) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1126030764565946594) (lf 8707854072781503954958) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7748434236364146507923) (lf 3539301) (lf 8781650099156684619868) (lf 7748434236364146507923)) (node (lf 106114751783081) (lf 1135012667535654956) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 1112516666074136668) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 8781370839695903424538) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 107212988186654) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 806225706689396750) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218715) (lf 8191075019440519381000) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 108862389141536) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293657) (lf 14362001452) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228243487) (lf 135800424103968) (lf 4228243487) (lf 4228243487)) (node (lf 7181475939) (lf 666610815545278478) (lf 7181475939) (lf 7181475939)) (node (lf 8658034753) (lf 8707908134668730171440) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1122313) (lf 3408193) (lf 8560289158177139441734) (lf 1122313)) (node (lf 7181033507) (lf 1135002774078980142) (lf 7181033507) (lf 7181033507)) (node (lf 127556839325892) (lf 1071965574978715718) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449960551) (lf 8781370836397368541204) (lf 7449960551) (lf 7449960551))) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 123158724903008) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 1071984262649856104) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121131061) (lf 9445615755937240875034) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506840682651) (lf 1008911876090257472) (lf 121506840682651) (lf 121506840682651)) (node (lf 8254873627) (lf 1071955127135223822) (lf 8254873627) (lf 8254873627)) (node (lf 53332690034775) (lf 8117414143935113560072) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224719085) (lf 8781641058972081029152) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 864779649745649816) (lf 13423296570) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35738222010401) (lf 882803945067020336) (lf 35738222010401) (lf 35738222010401)) (node (lf 61029808136231) (lf 8560009904213916385294) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162371) (lf 12617121852) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 990899676335702084) (lf 1335429)) (node (lf 3154452519) (lf 139652339056726) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695649) (lf 12617441340) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121032805) (lf 107761669537806) (lf 8121032805) (lf 8121032805))) (node (node (lf 2195460) (lf 3211601) (lf 1153042459476590672) (lf 2195460)) (node (lf 3154436111) (lf 136352864895096) (lf 3154436111) (lf 3154436111)) (node (lf 1794187) (lf 135805658841168) (lf 1794187) (lf 1794187)) (node (lf 8657952873) (lf 108861583835156) (lf 8657952873) (lf 8657952873))) (node (node (lf 14429659287) (lf 1278091) (lf 14429659287) (lf 14429659287)) (node (lf 1515699) (lf 806225706286743560) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 6493920521460625080328) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 8560289133987883630618) (lf 2023655) (lf 2023655))) (node (node (lf 52228882915343) (lf 14228357204) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311917) (lf 1112518860265586708) (lf 68723839311917) (lf 68723839311917)) (node (lf 1008928926708973726) (lf 990866690986868744) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 115457101795695841518534718) (lf 8707746005082144538672) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630585349) (lf 3326235) (lf 9445723865418042146884) (lf 4630585349)) (node (lf 31339370061833) (lf 900815593186639896) (lf 31339370061833) (lf 31339370061833)) (node (lf 1613893) (lf 13153894451) (lf 1613893) (lf 1613893)) (node (lf 8255283307) (lf 1044913185855504398) (lf 8255283307) (lf 8255283307))) (node (node (lf 783713206178758790) (lf 3277149) (lf 127558247841886) (lf 783713206178758790)) (node (lf 1071961176731410574) (lf 1117002670025932840) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449731087) (lf 16577822828) (lf 7449731087) (lf 7449731087)) (node (lf 13577380159482921549872) (lf 8560280123490093989908) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 84122774184073) (lf 14362894422) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543157) (lf 990866690986631176) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 8117261021547782684680) (lf 14967070875) (lf 14967070875)) (node (lf 8523849851) (lf 8560136014899087638560) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592731) (lf 102265856147496) (lf 122608365592731) (lf 122608365592731)) (node (lf 864795044787683484) (lf 16577151002) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 12987084341976450596896) (lf 8560289124092278980616) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658083965) (lf 122057602613296) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 4764917767) (lf 3309873) (lf 1071965570347958342) (lf 4764917767)) (node (lf 12416524425) (lf 105563585773612) (lf 12416524425) (lf 12416524425)) (node (lf 98531217821735768159698950) (lf 108863664291910) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389501029) (lf 8781650056275731136526) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182836929063844724740) (lf 3457383) (lf 9445777921807710224476) (lf 10182836929063844724740)) (node (lf 12886352046) (lf 126457259802668) (lf 12886352046) (lf 12886352046)) (node (lf 46734814781461) (lf 1153042459476590643) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 8117360110635189665818) (lf 2023603) (lf 2023603))) (node (node (lf 1270064576834289691) (lf 13423370396) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16711688377) (lf 891790799531458574) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218709) (lf 9445453616455050592264) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492573) (lf 999887084515360800) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1297089473536073758) (lf 16643981356) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 12953575599) (lf 16577200160) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 8707529813608332689422) (lf 15772442787) (lf 15772442787)) (node (lf 141304359002305) (lf 107764756545596) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1188972293469052934) (lf 3178821) (lf 8707908146763358076998) (lf 1188972293469052934)) (node (lf 1342130966965354530) (lf 98966516301876) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 127556839325832) (lf 1466448) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449927727) (lf 96766955749396) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685090997) (lf 9371981940512506298464) (lf 12685090997) (lf 12685090997)) (node (lf 1098999269653250196) (lf 1153057309863182440) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7852564565) (lf 8560181047596826542106) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914654638229) (lf 1117015862219309152) (lf 103914654638229) (lf 103914654638229)) (node (lf 138001394393243) (lf 720657307662549012) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701855) (lf 7305793433487435923464) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653501) (lf 8707908125872637149216) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1008911880453079192) (lf 136351925076026) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862469153) (lf 1112497971423395888) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777095) (lf 7231916388498450808846) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 129754989428796) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 8707908141265799938108) (lf 548869)) (node (lf 1368227) (lf 136352327729216) (lf 1368227) (lf 1368227)) (node (lf 106115691323553) (lf 11812134960) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394310) (lf 8560081961807954444302) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 110511187370117) (lf 3162439) (lf 9445804931310846591046) (lf 110511187370117)) (node (lf 499757) (lf 1008908581582143546) (lf 499757) (lf 499757)) (node (lf 745539) (lf 120954265763920) (lf 745539) (lf 745539)) (node (lf 140203773485231) (lf 7305757411287486660628) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957683957892) (lf 3391869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16443220149) (lf 135802302988339) (lf 16443220149) (lf 16443220149)) (node (lf 12618104422856248573974) (lf 6493893499862860808200) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549845) (lf 1062934181703188506) (lf 16980549845) (lf 16980549845))) (node (node (lf 990879889489084564) (lf 105563317338136) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1126003273486450842) (lf 891811142442729492) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105784551419033653416149022) (lf 8707745983091911983112) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513900345131196) (lf 9445804910420125663264) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597575) (lf 3227925) (lf 1153029265336959044) (lf 1597575)) (node (lf 11745435815) (lf 139653010145376) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595480224) (lf 1044938479656304700) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835915945) (lf 8781532962685419290638) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 25840603750407) (lf 3391829) (lf 1062977062656868432) (lf 25840603750407)) (node (lf 91277957943850287122137102) (lf 1008923974744932438) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906611405) (lf 14764703795) (lf 15906611405) (lf 15906611405)) (node (lf 7449747505) (lf 999880487445594132) (lf 7449747505) (lf 7449747505))) (node (node (lf 14429642887) (lf 13087604776) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 846775145363636232) (lf 1564851) (lf 1564851)) (node (lf 8255168603) (lf 81372987424776) (lf 8255168603) (lf 8255168603)) (node (lf 13872528070710259515448) (lf 9445777885523826507802) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 105014166282395) (lf 16644276344) (lf 105014166282395) (lf 105014166282395)) (node (lf 11658900736126696718380) (lf 720660606197432346) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 53332690051153) (lf 120955406614536) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358887615) (lf 8191246178216592326704) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1122437) (lf 3277089) (lf 8707908145663846449220) (lf 1122437)) (node (lf 89464347826477860678582280) (lf 1008893188419354654) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 112713432342661) (lf 999906881429028932) (lf 112713432342661) (lf 112713432342661)) (node (lf 876643) (lf 122055320911886) (lf 876643) (lf 876643))) (node (node (lf 82814444134824463330082835) (lf 3318163) (lf 130857453863016) (lf 82814444134824463330082835)) (node (lf 3288719405) (lf 1135006070465789996) (lf 3288719405) (lf 3288719405)) (node (lf 6107603027) (lf 17180917811) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 8781713109969049321492) (lf 811091) (lf 811091))) (node (node (lf 101715631349897) (lf 15436636262) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543129) (lf 1044933528968298504) (lf 4362543129) (lf 4362543129)) (node (lf 53332555817045) (lf 9445426594857286320136) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 8117450185926272122912) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843104918) (lf 136350717116456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1135012671898681500) (lf 1071955127940530202) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 141302345474209) (lf 8781695088973470040072) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658083905) (lf 8191345257408394657840) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 129755660517446) (lf 11208302727)) (node (lf 128104984289417) (lf 126454307012652) (lf 128104984289417) (lf 128104984289417)) (node (lf 1035937878814244998) (lf 990900775847247923) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 138554371817676) (lf 9445804900524521013262) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 10182981059645284720644) (lf 3457393) (lf 9445777922907221852254) (lf 10182981059645284720644)) (node (lf 483379) (lf 1008916280176803898) (lf 483379) (lf 483379)) (node (lf 121510330785941) (lf 1062971569863491678) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859763) (lf 7305793443383040573466) (lf 1859763) (lf 1859763))) (node (node (lf 6862900449933387776138) (lf 138551552606332) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 16577052686) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344076) (lf 8191147077034557440008) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658419804) (lf 122056528871456) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 106113677910169) (lf 123156980039726) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325179) (lf 1062937480237834272) (lf 17114325179) (lf 17114325179)) (node (lf 64328745918533) (lf 84671925010446) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304224751809) (lf 9445615774628938547260) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 286739) (lf 3178765) (lf 8117459212916736180292) (lf 286739)) (node (lf 98967322116228) (lf 15034024032) (lf 98967322116228) (lf 98967322116228)) (node (lf 106115557171361) (lf 1062946276330856496) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870067985174806694) (lf 7305757407988951777294) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 900803497552822404) (lf 3162443) (lf 15838576720) (lf 900803497552822404)) (node (lf 59927477755949) (lf 109964048957504) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679555) (lf 127555362160720) (lf 1679555) (lf 1679555)) (node (lf 139654017663150) (lf 107762072190996) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 2080579607) (lf 3359103) (lf 2080579607) (lf 2080579607)) (node (lf 466983) (lf 135805256138803) (lf 466983) (lf 466983)) (node (lf 122609976533143) (lf 78074452492296) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 122056126218266) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 11275567144) (lf 1302559) (lf 1302559)) (node (lf 35738222026797) (lf 81371847065620) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862871) (lf 108860778528776) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872510601273245884) (lf 8781496952580097933360) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1335443) (lf 3408153) (lf 129755526299716) (lf 1335443)) (node (lf 15503515811) (lf 139654620758136) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 1062952874139287612) (lf 581699) (lf 581699)) (node (lf 136355080093864) (lf 8117459183229922230286) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1216014783430770703) (lf 3359063) (lf 1153051255569743952) (lf 1216014783430770703)) (node (lf 131404458762415) (lf 1144037461124431968) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747535) (lf 15570108467) (lf 7449747535) (lf 7449747535)) (node (lf 8657936465) (lf 1153002877057892372) (lf 8657936465) (lf 8657936465))) (node (node (lf 18143619768329) (lf 13087703092) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564823) (lf 1112497968739041288) (lf 1564823) (lf 1564823)) (node (lf 104576584825608357357961242) (lf 8781316786604770230280) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 8117360113933724549152) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 105014166282383) (lf 102265185058846) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399665309) (lf 891797393312735258) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332689952801) (lf 130851011411976) (lf 53332689952801) (lf 53332689952801)) (node (lf 140203773386943) (lf 11811815472) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1613957) (lf 3506473) (lf 9445795923012080205892) (lf 1613957)) (node (lf 15637749927) (lf 864783497901375528) (lf 15637749927) (lf 15637749927)) (node (lf 954873085387358340) (lf 1112518863486812228) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16846266603) (lf 140747018862606) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403111059) (lf 3391845) (lf 140753461313646) (lf 10403111059)) (node (lf 4362477613) (lf 109964048203820) (lf 4362477613) (lf 4362477613)) (node (lf 14698586323) (lf 1044956066809086003) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 87971265249306) (lf 2056437) (lf 2056437))) (node (node (lf 828746454143238280) (lf 16913031292) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639513) (lf 1071955126732570632) (lf 8120639513) (lf 8120639513)) (node (lf 1567320846489067610) (lf 720650712538939400) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 17114816731) (lf 8781532972581023940640) (lf 17114816731) (lf 17114816731))) (node (node (lf 1318945) (lf 12885426220) (lf 1318945) (lf 1318945)) (node (lf 8523358271) (lf 846764694902824992) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668512) (lf 6493920524759159963662) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067553) (lf 8560289146082511536176) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3309885) (lf 8707854103567829532742) (lf 13355835527)) (node (lf 7181033517) (lf 837765198671986734) (lf 7181033517) (lf 7181033517)) (node (lf 110514274869385) (lf 1062958370958917683) (lf 110514274869385) (lf 110514274869385)) (node (lf 138554371817676) (lf 8559982885914686996500) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 99516339626131) (lf 3473779) (lf 9445804950002544263272) (lf 99516339626131)) (node (lf 1532083) (lf 9371954901322555981888) (lf 1532083) (lf 1532083)) (node (lf 134705007206549) (lf 1062977063395098728) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389599349) (lf 8560172040397571784730) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618172539877081226) (lf 13422911532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 67624059232283) (lf 1044913185855266830) (lf 67624059232283) (lf 67624059232283)) (node (lf 9298154428528259072156) (lf 7231970428395444469768) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224768189) (lf 140748226822176) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123705863938201) (lf 13423247412) (lf 123705863938201) (lf 123705863938201)) (node (lf 9371810785588751483038) (lf 1071944680231256096) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 7231844330904412749838) (lf 1892455) (lf 1892455)) (node (lf 1157564759124213952) (lf 8560181066288524214332) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 8781541999571487998020) (lf 1106053)) (node (lf 12080922756) (lf 16913072252) (lf 12080922756) (lf 12080922756)) (node (lf 141300197728417) (lf 1112496872717058108) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731273498665) (lf 8707709957593427836942) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 900812294652502148) (lf 3293515) (lf 1044956066809086032) (lf 900812294652502148)) (node (lf 3288719375) (lf 123158725361760) (lf 3288719375) (lf 3288719375)) (node (lf 1794243) (lf 135805524607056) (lf 1794243) (lf 1794243)) (node (lf 8657952877) (lf 8781532965983954173972) (lf 8657952877) (lf 8657952877))) (node (node (lf 10268893331) (lf 3506559) (lf 10268893331) (lf 10268893331)) (node (lf 516135) (lf 806222407751811080) (lf 516135) (lf 516135)) (node (lf 1108007568553853078) (lf 8707502788712033533960) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974935) (lf 140747824168986) (lf 974935) (lf 974935))) (node (node (lf 34636831121423) (lf 12483526714) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860077) (lf 1044933529773604884) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245099679) (lf 8781541966586139164680) (lf 122610245099679) (lf 122610245099679)) (node (lf 115457138711704186634747966) (lf 8117450194722365145136) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1089541) (lf 3195163) (lf 8560280149878373056580) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1008892088639291416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 891820490371940420) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 9445624756539425865742) (lf 1925227) (lf 1925227))) (node (node (lf 86871016292486) (lf 3359067) (lf 129757136912476) (lf 86871016292486)) (node (lf 855780697969049742) (lf 1035920280117411880) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302181903) (lf 15838576691) (lf 5302181903) (lf 5302181903)) (node (lf 8657903665) (lf 129752305074196) (lf 8657903665) (lf 8657903665))) (node (node (lf 10330428900450345598996) (lf 13087801408) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023575) (lf 135798813491208) (lf 2023575) (lf 2023575)) (node (lf 14832853147) (lf 7305604282303086018568) (lf 14832853147) (lf 14832853147)) (node (lf 1121531563521933496) (lf 7231970441589584003104) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606218076311) (lf 139648580960286) (lf 122606218076311) (lf 122606218076311)) (node (lf 139101174472885) (lf 135800021450778) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313249) (lf 8707854069482969071624) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881518900173848766) (lf 1062946276331094064) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4764803079) (lf 3309867) (lf 999907975236288582) (lf 4764803079)) (node (lf 12416589993) (lf 95667980976172) (lf 12416589993) (lf 12416589993)) (node (lf 12027664488512300269574) (lf 1153029268759904324) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941613) (lf 8781641049076476379150) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3359079) (lf 9445732885811436437596) (lf 1220629)) (node (lf 105564995961000) (lf 1144019866924613676) (lf 105564995961000) (lf 105564995961000)) (node (lf 8043744303020015894674) (lf 1071977664975962163) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056439) (lf 7231916395095520575514) (lf 2056439) (lf 2056439))) (node (node (lf 50029859659795) (lf 10469531692) (lf 50029859659795) (lf 50029859659795)) (node (lf 16711622837) (lf 806229005224329230) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766869) (lf 8560009900915381501960) (lf 139103053766869) (lf 139103053766869)) (node (lf 9372081034554964132026) (lf 9445624766435030515744) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1297071879269629976) (lf 15033172012) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 8523341871) (lf 10737836064) (lf 8523341871) (lf 8523341871)) (node (lf 6778806307) (lf 81373390077966) (lf 6778806307) (lf 6778806307)) (node (lf 8657838145) (lf 8781695110963702595632) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9740061028098481635332) (lf 3440961) (lf 8707863110767084290118) (lf 9740061028098481635332)) (node (lf 1342104577880981538) (lf 837768497206870068) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 110514207752328) (lf 1112519963132674118) (lf 110514207752328) (lf 110514207752328)) (node (lf 8523735147) (lf 9445453623052120358932) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108525703317) (lf 3375481) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538930286613) (lf 1117015866312949856) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269653364884) (lf 1112519965414375528) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566565) (lf 891797393983979546) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914386186389) (lf 1116998270033264704) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 1071934784626606094) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034719) (lf 8560136001704948105224) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224719069) (lf 9445723845626832846880) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1008894837821505688) (lf 123157785346106) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738221944865) (lf 1112496871911751728) (lf 35738221944865) (lf 35738221944865)) (node (lf 108203214782563847118798886) (lf 8707583856803861233678) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227907) (lf 120958896275516) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 999906875724660804) (lf 1597573)) (node (lf 6912548903) (lf 15033204832) (lf 6912548903) (lf 6912548903)) (node (lf 141300197630113) (lf 16577429564) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047258153) (lf 8117450176030667472910) (lf 7047258153) (lf 7047258153))) (node (node (lf 17985536004) (lf 3244369) (lf 1044957166320730192) (lf 17985536004)) (node (lf 4228243471) (lf 138551888150652) (lf 4228243471) (lf 4228243471)) (node (lf 1925259) (lf 140746078945331) (lf 1925259) (lf 1925259)) (node (lf 7449944145) (lf 8117459186528457113620) (lf 7449944145) (lf 7449944145))) (node (node (lf 10671546515) (lf 1278019) (lf 10671546515) (lf 10671546515)) (node (lf 1564857) (lf 693629112828510216) (lf 1564857) (lf 1564857)) (node (lf 6241869907) (lf 6936642379230459625480) (lf 6241869907) (lf 6241869907)) (node (lf 2023639) (lf 8781650062872800903194) (lf 2023639) (lf 2023639))) (node (node (lf 52231030431759) (lf 14362574934) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570810925) (lf 1071938082557026324) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144037465621479582) (lf 1044909887320621064) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304358985967) (lf 8781532981377116962864) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 172037) (lf 3440927) (lf 8560289157077627813956) (lf 172037)) (node (lf 57727649128457) (lf 1144024266716463128) (lf 57727649128457) (lf 57727649128457)) (node (lf 1459212463387459588) (lf 13154803780) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 893035) (lf 1062927584633421838) (lf 893035) (lf 893035))) (node (node (lf 1204243) (lf 3342685) (lf 129757271130206) (lf 1204243)) (node (lf 8781505959783715618958) (lf 1116985074618499112) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223439) (lf 15972810803) (lf 6510223439) (lf 6510223439)) (node (lf 1007733) (lf 8707854076080038838292) (lf 1007733) (lf 1007733))) (node (node (lf 88520954929289) (lf 15033524320) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825639465) (lf 990890333439754248) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 8191047997842755108872) (lf 14698569883) (lf 14698569883)) (node (lf 8389615675) (lf 8707709967489032486944) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218043535) (lf 105564391079976) (lf 122606218043535) (lf 122606218043535)) (node (lf 1135012671898730676) (lf 990876586591281178) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 12987084341976316379168) (lf 8707863076682223829000) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 8658083961) (lf 127555160834096) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 4765048839) (lf 3391797) (lf 1153030364848586822) (lf 4765048839)) (node (lf 15637881001) (lf 13423050796) (lf 15637881001) (lf 15637881001)) (node (lf 127008023060679) (lf 108859637760070) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693613) (lf 8707908115977032499214) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981044251920580612) (lf 3309933) (lf 8781713149551467921500) (lf 10182981044251920580612)) (node (lf 105564995961000) (lf 136352864600108) (lf 105564995961000) (lf 105564995961000)) (node (lf 64327672045637) (lf 1153042462899437660) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056419) (lf 8560081968405024210970) (lf 2056419) (lf 2056419))) (node (node (lf 1270064576834265106) (lf 116561320050772) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12416524441) (lf 78070694699022) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218701) (lf 7231916385199915925512) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889492541) (lf 1044923081460154400) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1297089473536073752) (lf 16912449580) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 12953575583) (lf 990879885126164512) (lf 12953575583) (lf 12953575583)) (node (lf 1053968771877191842) (lf 9445399576558056931342) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 141304358969569) (lf 8117450201319434911804) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1188972293469052932) (lf 3195205) (lf 8781695123058330501190) (lf 1188972293469052932)) (node (lf 1342130966965370914) (lf 1116991674104348724) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 127556839309448) (lf 974928) (lf 127556839309448) (lf 127556839309448)) (node (lf 8523735087) (lf 8117360107336654782484) (lf 8523735087) (lf 8523735087))) (node (node (lf 6641530511650192507012) (lf 3473785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 9372063005305799114848) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1153052358504087662) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 8707755000186771390490) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506840682645) (lf 1144037459110920259) (lf 121506840682645) (lf 121506840682645)) (node (lf 138001528610971) (lf 792714901700608020) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232909938719) (lf 882780299124572168) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224522429) (lf 8781695102167609573408) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1008911880453062808) (lf 139650460008506) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 96718788228421268288241712) (lf 96762392371248) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777063) (lf 7305703364793423233038) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 130854501072956) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p41681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48dc3d2859b0e3e471293ec0e5104f23d4413527b8182057a459c8fd116549e611382b8a4ef0bbc1c151eb8a6247aa93ad2730941470e38f91c2a4e7194c32886eaa4e306c490c526f813202ea936c3f703b949ae90883390e5e1fca934c427139d499e10a926586020ce2931d07920ba12e482b5079895e12b483c5261826200ec06080dca34b14c491b91a50b3d48662e29218a4bf1ebc2cf525d8f4a1a3a92dc7ef0b3e1fc43a492598e021e328b8c4a322e1495e3a58382a4ab10ec37552538b52153a928c1450671493e24191cea49b0504047524b80c64542924c4d9020921b6470886ca48f21c440c52458f3e1a3a423c8e1108d22ee48288baa48712bc83452418b4248fe29c923d8e3e145291dc5310b3d48de29887a5246d48e629892378b82167a91ac4b11c5948ce04d9231819645f2917c09900c602da916c0cb0a7a05a2915c039013d48a638f871b0b45489e24892258e3e1c6c2cd46e786521b9c30452238bfa1a32910c25d012520d604e880f1022240c48288351012056c004807a8e5b1cb4375521f807201ea90ed1fd0182472241cc8e11071486e2da90b8a4331e942cf47798092024a3b7c76f0ef21baa90bc06908de119a90ac4930bfa1a2a909c04d02014846205841d0671483e17982f10069483685985b51ecd482e0a3808ea41317f42368466a40f16cc819485d918e2172902c1b10b39480e45188bf0982120c2a651c180824702900c269028a024a8ffc04d094613b422551fd807e02728fdc1ab035e0ce28fcc21f21e1237e46388dea3ef013c22751f5893616728f9c1210a25464e38d83e723251ed638d87b4a3e30d8413551ef8e7a1c4c3de867f0f2d47b617680f506aa0c2a1c0c2ef070146ae03c881b9036240c4034949a35625228f5c5c30ad9226644c848ca3d321fc44e51e78082479604f91e38982478640c887111450e061f28380a3bf0f8421147358e321cd28b2c71922c9477604f881300f6202e47a880a8e731c6439c51db856e08cc34551ada35a243a895c719225547661b1912aa3af00b40158019004204748ab437785ce0dda8eac323063e070a8e9c911121d4746294819d02b5473e060815aa39b207443fc90510fd472e3c2856ca393056c8e3d109101d47068e0809ca2cb18ac8b251c5824a470e2668514a38310fc8dfc81910e22212486c88b11ea207a43cc87910f624328dec3e9056d46ee115860aa3730f748dc518f8e320d848c751b9844e0b5415b51b78d761ac435290aca36b1c648c751a18e220d0c8d0497387d61a32419c8330faa1f4c4b951b381f615a2457c7110de6440c3948865a35a22ba431c2410636219442447ff8ffe218a8d8c71b0e8a1ec2453c909114d46be17683b706a21c2418551ad922223da8d5c94d0f9a24d2426c8e9109946a643b88fb91fa23ea8d3c7fd120146963a2878691ff213447488fea3470bb41a8830aa3431ca417c81c990be23e20e2c1c5065e07228cfc1d9233b20444828844a3371c243c451998e121d143c448dd916a23a446e48eb8e321c141ab87329007200c47586caa32f461c4165195905e217e484885ea3271d443da48d79222235a8c8c13706362194416518f8e021cca473c8e911cd4636371833892fb1d14375497785560ce2419c9770fae25f23fec7fd1065462e177871b0ea21baa8c4c8d7122221228c3c911115d0af63a287b285770aec19682bca303460406f5185822e053a8c1c207046d4606441882991c220a28bfc4cd09f145f629b81688f1f0bbc1c186d706711e2e3c786cf0f1545ee177874b070d45e638f811d099a144a8bbc2ef070145ce38c9172a2eb1c1c3c651538e32454a215c71d045e176c30441538d9e1b8427b414b82a60c8c0a5442788560c7c213517386c21c0c39b517182fe13b42b4516f8fc60f843da516d86be09aa204c41b08120ce2440c8f5110145ae1ac826b065a108a283c7170a0d45a61ae873888cf10dc23351678e3245961b0873889fb0d641af81fc89eb13d436984fc90b71b3c37084f2854f1c4c1eb879b054e2454474885aa2c70d7c8b0c11d02a1457e179811f21fd45761af82f3022e43fa8adc22b0c1945661b08736a2af046408b859d093a00d28aac3630e71454e1b18736a2a3026405c514f824a16641f685130dc21ed28a6c099016e02e4048808f024a0fa41af90fe90a3240c428514b885a179401e8440a2930d4421251478eca4516050854f228720548a0c8e1117944fe0c8885780b612dc05547fb8ff6215a89ec64b094144ee22087f98ff2220289cc5390dd544de882827890a72414429513580b644ce14d80aca20b441442951318a7a1282897c05700f544b6322829904f144ae3808734a253099c04851278a061b2c4589125921223b23fcc7f91026027a443c903110d448e012801d012121964888864a2430f74160511f84b2024288ec13103b1446e4288903101d446602d80aca22f098404851158082027a889c5f115b944061f68745220144462428278a21f203c886c9031035442e09f8338a213240c41a5107906e4416482881c919723344655103898a140a880c71b0b261f6c3da50ff8e3a08ac19c50fd86b607b40a650fb8e361a2487cc2330c1d2b06309861f158143de1158608a1eb184c2e985e8a1e70474289425384ca094c19c50f18ba617da391c7110e45) (q (ReplayFast.packedGroup 6 0x1c648ec51ef87ae47ba8ddc71d237547ce26a91f2857b1c6c15e517d886a47da8b7c71b22dd45a604d917ca29f1c6c8a751558e3245528adc71922d1456638c9158a1f31c748ad416b813605aa0b3c09b02cd05b604d816c82df026c0b7446b886e11aa231c43708c502f604c80bc8f631c6c3d8438985de0e221c3c2ef070d1ee638d87b88f671c6c3d94169813605a226bc43909ad1cde38c87368e671c6439947318e321cc2225c43508951ede38d87b681ab0bcc06a430b85da0c2a305c71d0c1543de38e90f88c1f1c7430746078e3a181a879c71d21ed182638e86088c1b1c743064469886e11a2232c43708c9177e21d85de889310d42244451886a1142227c435089d113621a844c816f026405b46e78e3e43ca288c71f0a21146638f85188a271c7c28945178e3e145a29ac4350a691b7636e86e691c310d48ff48c591c223128e4c0c12392028a11bc605046d4aa619c8143060203fa947c87f101114d602784a309d61142147c535051d48c604c9230a51b0aa48c140b5813206948be81fb0046033c2038419016a49fe154833891c7231c471526b894649a621a847d0899498e29885c32409496e158868c9fe305047f85241883244928dbc04b0425469602d842f10122074444807900f602ac056845702220f5410e90aca313202440e8079015604ac0c781f6a24b01948925145880e0abc16f512580ce0ce27f8cff1020142b690f80790696218a842c5310b8616727f8c0230119325e8c48240901b21c44064a41913a277e95f809c812f099c04ac095002e025a487c48310331d942a7468780ae487a05dc0bb0d0e3fd2408c31b0d964494433468789561acc7f8451584be0ce210cc2f50423086400e82108173026403682b3017112060da8338851f14cc37540bb81760a3c94680bb051e414a1c1d263096612d4851428f895612b4359907681770e0c0d8828f210a12ac25a91b701761e2c28a828113bd02ee1c181b1051e42142558099017612d48db82b5050202dc01382c30a62170c2cf929b0d0e12842b289df070606c414790850956170c140922f10224b2c4eb428f81320e0c0d880b700d601b405d890f051e325c2e292c3096a326c8568c9d24221ab4854925b0b8a48440fe87a90f420ce493584fd06c61e3436890f90c5d0a3e2e28099036202dc035806d00a248bc29892372472167491492c30f5213fc25a8da3193642b401c833924220a3c356809f09fa07f4854881906c621c4240490f870612ac92092c287070e0c84284ab05024b241fb82c324d112fe939868a87070a0425f838303760f660c4899087074b143d282810ce612fc3dd82c307b20fdc1c143d9a58a1e9448782810ce612fc3dd8a4113be45142d283d893a709a419c490f895646921c1c573014a02644c88189037602ec15a8382897f12fc9548281246e0b0c2e0927f03761e949478573096a07048bb82c325a21eec4c889e1139e27342b1871307a61e6c21087e713a6243c1ac89dd122226e4379862311ee1c8a968c3f7139a0dac76652a9a51e12fc968528f897e170416192c3246e0a0493f818f03761d6494744bf8b8212ac35984bf258648dc0e081bb22ee3bfc1b589f6a4b31fbc92c87f0906f241441b5145890645147ad4a419ec21d947ad479d805e0412376c35908410f662b9926f0b3e168415982b5093614f429d871f22ee1a2c0c4878d14b629b452086ed0da21c0438983d90e821e743058a691226184447d87228903120444692a8a34b1acc8334811a10a12ac25a91b7050214c42ce859f2452026435886ad194236948558039014220644088871120a223440492d3086a128c03f84a1234a1a1c38380bd002e1142969c4ab1b4a015c27f848108b601ec2f7823925994b4625a9090a5534aa431752cf8e561fca966c4770c614b2e3e790aea36f46dc85852c99ec21ac47b152c7808e098410c528f9ea63bdc1fb928ea10b4b1c82d86bb21094b1e35886b320bd4b1696184b509564242961d2c320b612bc84152c38d361acc82e4795813214f40dd8794a583202495fc90510214af621c84a0a57710d4027844ca52700e494952b987fa40027f3cfdf0eba3f9a916c09b245922f645e88e111051e563ca8168a463069491852b78e9e1ed241ac03910694ad603192b3808a0232958c7a7056a1a3a957c35b255b4a140a452ab87ee273a1c2c2ef07ca0e12954c5ef08b54a9e3b090b6a54b16dc2a752a385de0e12950c2f502094a7e00d802f042549060d88c968a2b490484c87610a2949063af8765213a325e04c80b700d617143d2924124e1145604c80b700d6325c85785c50f4a49c42d085390a294a7639787f091b723f446d529b83f607dc1ad8422a533057c007827ca52f1334375529584ba05140465293847e44ba476c8ed0d954a3e1b58483251d2ace2f7862e922f00941094841804a083a3cac023016d0e0e0c4818d02aa14f406592290b4605bc17783830dc21cec28a810b064610845598ad707b21c4c3ca81a1122e23344205291852a063c937528f87460574884886aa51b12cc845527f8f4a49fa945c0410bca44ea944c8bb113949fe3f787eb06ba10840e082b50b3e126c347407f894649fa03ec07f000201f2943c12b03f94a161978420a4ff10d493f8566a50713ac2729272a503205442381dea4ff13ac2729274a38b) (ReplayFast.packedGroup 6 0x505e22c845b0966140aa0ac06b00da0ce2a09c4a526754b5e25a92d68a5b06e4240452b8a5614b4455c4e311562242a08c5e9118222a264bc21f192e233aa07c4c50a06138c45388b0a81b440c2d1540b8ba22892a04c52303224c6c0ad5407a4e644c2a02c63f051609f488d80a0a8071e942e85401886e44f29ffc18f015520864238820a7fb011c04753fb827a0ce29fcc07306714fce25d93f2a7ef052c4c153f58182037a9f9c19901554fc60a58988a7df016c25b819127db02ac9f5d10f01394fa6253878109de15ba9f3c64b2263026c89853e587ca21ea9f1d3970dd54f8614588eca7bf0d540a853dd80a601e29edd3c101394f66098807886e30dc41ba8810888746fc22153d7813a4f564148814a7a71dec89553998e0a4e629e8c19d11dd4f3e25291f6a64b011c99253cd8976067405753cb81fe1c2c08043858e960e129e4c1b1245d4f1e05c91fb245d4f162e3856ca78712d42f88454a78346fc22053bfa57e027a9dec64f0c9a1baa9ddc7592773146c2a851d181824742071c02f017e083c17a80e2a76f116414a85ef0d194ed602484a504b2114410882130e1600940468141028e0c2a9d9c2830c8a48ac9238898a7630a0c91553af851e1bac32784a0a75b191440053ab81324e4e3259392a753191441253a7904a230a9d2c435094a12829d1c6090dca144a9d0c23900f54e7e25292baa73b192c911537189764dc29cdc2090bf6177a9ccc3570e694e5e06684d6a72b46dc185410988b2243488c41038212006c0815393a60a4af29c8d22b2582487a9c7c7710dd54e360d280bca71714fc3755389a3fe0ac405c81af035647ec129841905bd4e1e02b8039101e204c443880b11024e1622c8687088210fc2e9821f0bee1bf49c1c8d9112a17a295ec4a70cce1e043b8828f257a1baa9c0c1a525f14dfe12d937d8096084c0178100a6ef0f8c43d5293a6ee4a4a9bdd37301394de6960809ca6ef4b04915537589c247029b9c813101601e29b8c19d01554dbe407910d268d4db63338771260a1baa979c18f25e54dae8879118a6d31dd43755367894e1dec3334903902e203c3fd910d12054d96252936388de47da9b0d11b22594d7e270843ea6bb4d1c9adc81d26b34afc050535786a61c2c18553558eb2199a9a9c85126a3203c051534f809e11429a6c7f30fe21d143dc534b87ce1d443dc53498bd223044475347852e4462888d11123f14d163ec8788a68712f415191f8a68302dc0358338a67f13342895309897a4c2299ec83909194cee325866aa673129c12d867105c208443c091a2a66f148c0af5257808e096416d914505c20aac8859256a66b14742a6510b828e442a999c50f02514cc6923809ca65f277c444532d8e0e1e22995c887100d4ca6252866aa64f19bc2b18450a64b09840465323a4321e9498353218f4a166a98fc11f024600d298ed10d01554c6e41c8821015513e636784f90add4c662fe84628163441c058531780d200d298ac49b24314c4e8bc8464a6230a5c988881d01594c46429863f052e20940098278a61b4c3413c530fa24a0232986c85911314c2e12d82e0a613014c899530789361a2a982c20924014c0e0129301a24a0c0410a52ff883e07f297ec8b711b14bee30f807aa5f305c496952f784ce0b7a22ec4ff08b94bd61569276a5e70a5405e52f1840e00d2977c52302b94bb627486eaa5d7107c16f52e9807e028a973c04d08a1455e0b89156a5cb14f490c444389c2110a971c7a50fdd4b8609f8250a553012c95452df809201a42378090a5b3442429192d902b54b7628e8800a5b74424291815f25b30044400527b8a4649ea96bc5f108b14b56023825901194b4e0658168a483101c92052d180720272959c14125654b2e251804d09da1142964c2b122a14b1623688e0a58714a4477528b80a602aa92bd24101194916148922aa46304ec0a18338a40317e42ef51ff856249ba8fcc053015947262bf8800a34301bc05e5157819604028a6c63f052e09ea89dc59f22071d441f39276a1e306748e890ad801202aa83cc5c3247524462fe8466921301bc904425184a2098c19c490780de02da482c053101e44340564903815a002c13c48fd807242b247ac063229923ce08d915691e3010489d48ef807e4722476c42d251523a637a91a091a7194c92248d1808a4802467c71523f1233638a90f08bef1c542fb443f885a10fa221c42d0885110621684408a071c5c28147278e2e440a388c7110e4d1c9638887248e531c4439445058e2e14123ccc7130f311e6e389879a8f2f1c4c3cb445d885e117222ac42f08a9116e217845a88b310bc22c42f985ca0be217dc2e505f5115e2178456918f05c4918487b85de495a1c1c383095641e2434c87b10d11fde47e87f690e323f4468485990e2216241ec871107920ae438882a904721c44114825920a2092455c8cd1155230647488d2916f242447648979212241a44ac909119d14be488852e80c32444030486f918e21ba00ac8f50029222e47a888a9003240c40047f592061fd2449c90311811b2e47986ca912323c4365488f91de1b2a297c8b70a5d123644a848c90cf224c246482591221232402c89709192006447848c8637219c18d40c7904a031a030c80100c11fde4028060802b1fdc00a47f58fea005288cc4b7223147de024844ca3b3))) (q (ReplayFast.packedGroup 6 0x55fe47d88e4aafb0104abdc7f9087d55e624d95778e3a1c6c345557580a601eaab9c07108cd55c602580feaadf10b48e0556d8c4a1cdaab5c04b02060404176948caad323b48465567a24a024a55ecabd0c3e188c57d4abd957a187455c556580a64c7698e880eaac70e941d1833d05f555860c7859caabf42b40ad555d8a46056aaadd1fd2ab3450c2a655578b6a243aaaac06908c9554e40992bf1102227421f84c109b216942b5457180b611622b5c56b092215c2aa8c3e90571553e2d281d8a84706eca118027016d553620982dcaa9705d48b4554980b6115aaa3c53d03521672aa2c04908de23d2aa1d27b01ca0e542a851cf8a46473aaa0c43f117b22f42a6553f837206d4a28553d834a48ba162c03900a647e4055921f00f20f5408782c5043a23f2a9dc28304ed54e631f827caa6f015c22b553580820272447c84d111d465617d9195027119c631591588cd319a42498670aa6708cc304516f8e8a163c8b755318a7a05aa116c035241e08b419c552f8e8e1d24250552d86c60542a95c3d70f2d54a630a88ccaa4f005c0128216aa4b0ad40d7926eaa470a6413d552188e201a4488551f886a128c250551da2e6113aa8dc7f10fde5466380915891e310b44785517839a545603791508e7b1cf43cb51a78de604dc8d38710aa270eec8f655118c9619b2a87c7450f69543600b8466a4a714749294c9790264afc4408c970881542e29884a0a4d7013c935550980020272a83c7a50d21541652094aeaa070fb43dc5501a21e51a2a7fc051016d53f62d988b38d7a239446d88b329f717dc3638502a9f347d42cd83ed0f6553de101822104f153d6102820329c9325e02b8809111201e403d84590696325aa3ec0570a3a51f2a79c2f9048253c64268860a8b7516c96954e5848253942f454ef80ae529c01e842d1012222444e807908ae130409785af013a4704409940f11021bf422054ed836207f205ac175016953ae24d866aa9d305d429b8568a9cf43d4a72c8951095538e32f84409e733ce46b954e180d61022a6fc5c126414f6601d93d8a5db13c49764f399e7211da9bcd1e1295d3ce67fa8f3926f23fa425592cb1fee5376a5d94aea6f33fa402b9378a95b52b4260537980724de474454dba63a201a79ccf391ae5536695f92878516028279ccfe91e724a1aa68c17103524b4a79ccff51e72534423e54d7a902535638c862ea9a7107c98554d18072015c06b8611013a203c40988871016115c22c868700f2044410f834b026e20c44268240a50f4a1c6b954cf802a204a943d2871fd153360d880b6a50f11f47c58ff51e724a1aa65c1b103f553263bd85c70ada531e24d8666a98b1b9432a5339852a49ba943cff5250e3cec01c809d00ae52ec26085a50072204c405933900f21a8c0959001083e07faa61c64f0c9a13aca5fc4e50dd552f68879342a67300e4a5e528780ae4ce477294bb09823cec01c81750b4a3fdc04e85a70b66204c7fc9001101606a420f928700f14ce60aa8185031652fc99c8ffca983504c7fe54bf80721a64a5ec9df00ae184444484590e2a307c60d8c191ffe46949c48e10a97700e452054b9883e0b82a5bc5b5032252c625894b1098152d641188a2a967148c400889aa963226c886928aa95f16d426054ad901a228aa55c7a50b415266a4c84589fe712ac7f952a1817e4a82a54c057294f00e49bc54a58ef6159a9dfc87b02dd3ce62588f389fdb12ac01c93bf1fd9528e445889e9fdb015c40488891fd9528694485529fe7015c04e880f1026221c4058fed88b2186c3434f898a46209279cc4ab095a12bc79c8ff31f12383c7f6949f836247faa4ed1ff056247eca4dc41904ae0b5aa4cc617225d48860a29220a92f17042b65275886e49d2a4ac6010671524e0118092a92314f40e5548f8c961a3a8e6d1cd088148b60dd922ca91b032419c52a38e964a8aa45c03501de085aa44c23905b54ea625a93a8a90f203403d5485a4fe520e0df80b6a9034ef4335547f8c7e2002433c88b10cd51f6290851f007a115c03c8111087e110422b845909be174c893547b8c7e20929e7c473279d51e632594778f4a1a2aa3ac58709fe1192a39c63f050a09e2a38c29728df18fc13c546d82da4f940b448f580d2119c47a8464a26712f4899546b86861c92a34c2a32231519e19982b8a8c7220c4428829101a037ea3180dea8cb15b42b487070e8e1baaa31c00900f151860609418a8bf1d441f387b29123232c448545d87e20b7aa2dc3e502d94d7e021935ea8b3133427b5423837614f405b926f0942008c156942302dd515e02b803b25ae4cac9ec545583224a2a470c46f11c15146031927f04a25142a29c33928a3051495a544f824a145a4e9c25513a55136444944ba57e47f2a24c529288f12e4400542d80c650b4a1a5445819600d41039443867206e415680bca4ff02dc93f9150a883135c375543f86aa0c2aa1ec54107c649daa1dc2b3056a0ce2a1cc4e7277950de4078887102e1fec96b800b225950d603192d4a86706fca18c1c1067150be27f8454a85b02dc8a88145027a49fe1f4927ea857011c031911ea853135491e53358b564cd2a13c179019605b2a12c4a102da508e3a99276a843202495f92d0a83f142c26b541d831e02f2a0dc0cd10d3142426b46cb90d21b2aa0cc1930a52056a9bcd37927b1) (q (ReplayFast.packedGroup 6 0x59e63ea8fc4acef0f8c15b56758dde188c39256738dea0be2b38c7e706ba44aab37c0f5029959b607a8184acd71bd4aee56698e021cc21bbc73f06ed599e1f587b6accb0f8c1c4566387c61a3ab30c1570056006410b556589625594968565f90a2442413d82770916003c0af565d8a46056c8e380a0acb71dfc2b6565986660b023ccc7410f313c3e0cc8f0eacab595420054218072014ca10807aa2ff1c2c8bf554f850652f61438f8aa7af187c9ed49498e0a252248cc91902b544461ef8424929b203c88688170ff644421abc357061525261ab8736928712dc41c493586d624c605183a510db21b440a4919890602aa0abc15712510ebe14a82de82af0a1c14581571232247414183af1ffa125424f866a90eb52f496843af85fa0eec1da83af060e253449a89310e7e0d1c1e5894907fe21d444b87690dee250a4a4c7bb12914dce01c91d780a64dcc04f415782ae03d448e4e6d9cda37cc0c98e469cdb06740c88f6682af0bd4095965906aa127c24e84950136055c7368f01007e12c404e880f102620548868827108e03740738009015602b40c782a31e2a4f5c0a68ecf023a4fcc78791d70b4616943d281df0ba23c5c1fd86af1dca472c78953d789b2026c7368355093a12549eb830b0e124d3c77584e11e1a15bc0f78566a7af136404d8e6d092a00649eb8f0d09c2114477553d7830224724a4c7351291472e3c2866c82af0bd409593d7005600640ab92d10142349c1418e7d11e70964109415785ea04acb2c93d71d4a12c41aa880f221a23cc8e58009002202ac0568157100209bc49448f3901e43c47598815108e04ac016802b00320534738811d11e60644aa751cb85ea04ac9eb880f23963adc1458928a3970bd4095965927ae3a94258892921e23acc884910d050e3a248e58eb10a46057c138826d1002003405651cb893a12542e181812395596604d80991bae379c9ebc03f01824f5c06e56578516028ab2ad1a90e214d76141935cab7f10dc21c95be927f250449f8034aca71f6489551df86ba1f848ef52ad86b607b49565651804602dab27c4ff0b3559363819152ac971ea40d9859e921b243496b512fa25e161ab24c8231191591e1af8338ac8b011c17e825d041d590e14680a0ac83093cb1fc601230558f629c859aac7701bc01a55a589765692b1cc6eb24e610eca8556378a460dacb0b800f252158d60dc80cb284958ce2dc8a90ac630fc41e3448987f21222a91c6452a4558be3b686eaa443011c910562d80d20242b15c36b04f958a602d92d6ac4f0dac32292daac4b405482696238562545202cc059032a02aa0fcc18f025607e27f1c2871fc5588606592f90a7e45a4b0fd3cb09e60402a4ec0b92939587600b8916ac3700942158466ac3312d4af8532b80d2119a897c8c9104602aa41dc057225e4cac96b44898ec20e8a243c48700221224b0b836b10761fec13e561786d6057a422c19103ba21144218837221a02bc05484830012056ab0ac0cf034605a2b09c305041d58460378910ac1f05dc916560d82fa105c1e3560b849a5826103820eac0f032409e8104ac0b0a5c056560384b20b82b00c1e5120d57fe15191aaabfb12bc2569042a9df12aca7754eb892253aaafdc049089d526601e889d1136227c43f88871016526422055f9896e5522afbc283013d4ede31c8643269120e602d910d110e4edc05648058426084410483070dd5123631f828906d6123440288390ff6057c0079538abeb16ac28e8818a5234424428815d252209daaf9c03d087d4bf6020843ea3ef11cc8fb463d8ba6179431e92fd119951d628e8893221a16ac9f9819900a251d2aa4c887221a016caa480ab09fe5582a7bd4f7119957c602b8458abdf0a4404f5331824a144a45fc54f266222faaf6c0d309ad57ae38384f6abd306c448355e7a38e0272af2c77d0cd1578e20695e184ae0b82a52c5310b825292aacd55901414aee23692baabbf045439355dd86861c42a56c03929594fe603893f8abb70d7c0a455d9837605baaebc1190b39575602984b1101e204c886880b015a02ac03d959d021e0f5410e834b232152b602984b1295a01e2ae9c02f003a04123cec04b0f3a085a394c8ff0e51574626284e2a9e353c417d55cfa4ee05b2ae6c8a10981572e8f1809cab9310dc25055c780a612c4945881b2b3957160378464ab870454a0755c186b61092adfc11d247956f6197831f02a156ee00b8840ab73072417d55b789461142adac04b020a56ce0178214ab6316bc26055af90820232ad6c38f13d956ae25b9548ab53260c4ca80db1339569e25884c0ab4b0674945558b8306040aa6dca5b14b20e3452e52cf80a6536c03d4adb95b6187456f500785160a1c8034ad5818200fcac5815e959b17f434682b700de144c23543c185de0bb41e04ac98eee4b3a563c18107852b165628ad5158e0e345664ac5ab4a2b241ca8ac4ab4b0e441cd8ac2ab4715eca0755a18232073208bc11b022e00d2acfc17f09da0134083559d807a01e2acdc4b1015946ae2588053235602b2accc1812b2f1dfc2b543c18302105c3bf83c0a1e3442488684bb21e156562f28440a7b701049ed559391021102ac8c1210069563e10a86d106155636301846aab1720e440a80a2ab13047c01a558780a602a2ac2c4b1015d560e24d95818922199aa35c6f528d5) (ReplayFast.packedGroup 6 0x21bc59296d518652c962578b2529ba5be46104b25adf22c925d7c2eb05ce010404e880f257e442444e8159177e2ec4a648bae94ff203c884941d02b129f617286690efa0ecc53e8a7f14f218743ea8cf89933129c3c2818123d52e7e17382e900823fd464c864504fe0a1c9a94b7d80c6026412880892b112dbe0208ff52de632625b4cbdf24fa2df25afc13d256927fe05389ff16be27fc0538b692dd62dbc253933b0d3e32fa4ffcb69173e5bacaee806305ce0b9405b915107d20a5466b86690ef60af443d89ff13d623ac4fe911b0f7e327a88dc69f0d4633e266bc2e705d201046198287013e446c13b4b9f94622da60538b61173e2da405396c896d3335c5b456e1ad32226a66bcb9f19ad47a622091cba3d25a9a66bc0a716c12da6b7080a716d2577466b91cb199d5b9608c814cadc3099ca9f8668adab0a1c1d256d18eb219a2b64c04118422da4aee96f319ad58861828210973f49f45a182e705d2018c5cf9151052a191413f87fb102e54d2a9fc2e705ca0b845e2c3ad076e27aa5cfc063016e57741718b11173e54fc5e2561f8242587a8cac1712c4124d6143893486830d048ca45078dea141ab41d1b12d05198e37b8662a99312aca5753d18a524f428d3c4a729913fce01c8ff2869f0d3c8d3567d80765b220e4c3430391585e2919616ac971714b2556758f9259d2243c013090d59ce021809cac170a4c050533380e24cca9bac42d26e9031e17580c6a29b0a148a648e985ca23a22eec5dd2da9581e309967cab330114b03556d868659ca3ccc0472c1515c625b857087a70f4c3cc553b8e0655b2a96c5c72b31544e08e952ca5cb06a497248cf8c2e233a9cac1c107d602f2982c7e523b147ce3849512972719449824b3d8e3e47ca053cb93014e2c6c21686690f0a2cf402994ce9727029c5188b92a3971a7c6414b939636320c5c98b1b199e029c334877d0d6a337288bc2e705d2329e322827c9727329c05396e114631e1433447cd945e282c3e68a30963f129c8e543a188260b82053d53b07422c7cb768b93094e306405380411752026c29b828728025b92633c047222d2e4ea9d8bf896574e541084b1f874230640538b1b008210b417582e9177e302c146809f102e203c43787f52d8a014402d805317be319c59e8b1f08e2333c35c8c82963f10f405296d117250e861d096ed18325bbc25380a7008210b417582e9050e027c40b880f0ff61fd4b7180530c6e2c7cb7b8b2aadf31914b7156f7813614dcae456f5894e3064b7a933b197d5bd602096f385ce0ba414396f18c8a027c88d827caddb3064020842d05d60ba402d96ec8743306402082e705d20b9412c8287013e205c3fd886f04ee0a5416c83f107415bbe58d8041085a0bac1748b3d00a65bb63fa880f050e027a653cca72dd7129c133804704224cec1098207041219a43bd96eb004a5b9ab75c4710c1e5ba69cc862eadcf5b7404956e5813e32fc40b86450ff65b8e17382e9050e09f2053c42d05d60b9c17494cf2a6a205c40787fb221205640af80a7091609fa5c9cb9300d2010417582e52a6a204c41380dd02564ff2b70cb1b2a76302ab6fc53702ea15b2b6ed1d90c6954ee020953b223657da653cb1b194d5b6e1ee82beadb3098404a56d78a3a161ab6ac7530ca95b4e40788930b115b4602294d102e20504b1081a7034649340e556cb80965b2ab0fc11d0a1a587ab62c28d2d892f5e022808e97731364083830518312d0ea9a91c7266d2c6e2168bb9299e54d493e8053101e4afc5988b1b2212227425896a7295e4cdc5a18b2129a22c7a5dccbb92a6a4afc44e968d18f52ee621691c12a6a49f426c880f22124cdc5dc8b9317ae5b3e022814122ad4cde17582e7266d533e17582e90082533ca9a497392e61a2a479c04711e55b3629885c30ad149f602082eb05ca47f4270927cac27012cb0944438082110c8fe56cb860a4bc49189570aa770b9c17482972a7549f693e8812ad930bac17296c782620372919c17924655b1617382e507ee0e82b61c0572b395b0625595f0ad7f14dc0bd856ead7b05cc1bc81a702cd4b86b5e808f25c20242b5ec06700ca442c1288094ad771474aad56b98c961a32926c045249944d60a092d4921b016c25b890d2269447e023911ea37f46fc97456b78c1e18c2b5ac3630e6944a6024847322515aceb0a8338ad63196440056af852a47e28c4c05323115ab608788fcad5703ac01a56a98aaa1282b53c4ad0b4e1302b52c4d92af956c625695b0a4cb4bc493256a380a64fcab50c51d0a9d521e14888eca4ab10e492a423f847e521c8a5569f831e02da415c483098120362da803d09c204c4901880d1056037ab4ec7030e615a6e14a9488ad3310bc28e84b310014bd62a0926f25ea5a1ab4bc46d1e7149a60269268a9a314f4a6855cd8a9a12b48a095ccad2b12949a75693809211bc225569190fa2214886880d015a0b2403d512f833212ec2d5851d225d5a3e0b5816f01960632b46c4b1295d5a2e25d80aaa90f521c44256898a3a511aaeec0632591141e08895dd10ca141a2adc55b088a13d20e4d673039251aab43c0cb02cd4bc621b807325e15a1608e814cad071edc8c983e107851da637b873f0cba1da2b40c57b2bbd59fe38580fb287d59f6110867d1199198e1ce86630ed1476e24f809923b60aeab3dc1250399)))) (q (q (ReplayFast.packedGroup 6 0x46419c5715860255c2b89c13d019204a2b88c52d24655c3e291848cae1b1aac34c8fd6ae171aac7df50ed8d4e1ae4876570996be071ab83c6b921895c162d7920ca92b11c4468949508cd5c0e1f182b8ae03080410a56fd808e018c0df96fca52b011c03192950a595bfe182958aadfb4a5419c56fb83825be615a91a0a4cb02640bc92330196041c0da81b924c959460dd965102dd5bde291854cadeb0a54a8a56f3860a0efab78c2b5038202f2b77c3fd0b62077228ac24f0a295bb6067816eadab14dc2b756c98bfe460a2c3c1930a52161ab62c0cb02ee55c2b1ac53702d5048e29e8122ab130c140a65465a8ca1282aa8c9072aa25452a9fc17b0ad553fe1008212862314dc18854278a6e509aa6ac5b729330fec0ee54858132018c023920ea9070ab493783df05b9511e10891af05c14ebe17682f1042d4e8612b938b860208429a9c05127425872514ca290c3228aa9a0c18d0246062295ac04123d649f68a180a2a4b701aca4151eb8a46153a8e5c71b0e3e06c42d1511b860a446a8dfc2871af5446e0be90d4a22310dc23c8938a1ab104c1e34f7b80de241c0d5927e9b2f1c7438f806f08d5364e0d2816a9817096c42a821105da302a45ec4e1117a4d7a6aec4cd09e513e60d288c70a6e05d48b4816b0046034c67c927710f613e269fc04106d65bc267cc2ad035e02f266ec5230a3a34fa66bc4af095a4352645c69f0d464372641c4af0956365a619c5a70b66370a605cc0b05520ab453e8c21883209941704c0ba2a249bc16d806b035e094a5f8cca909c22e525f0c14125692f7e25584ad1b252f3e15886c92a4a192c3478b0305ba1b8c20f87b4979b46fc9af4bc99aba16cc6a94b7d9f0e16b47bc48f58b4e16cc7bd40898112545415682a9120e10dc0318099008a2d7c95a920f028a514458986dd8e3a11aa044d515055a241caee806304ce098c47a808908ce119436e812521fd23d613182672a2a0ab41548907086e57740318099241e23d4589846b0e3a10ac5be4bc580c601145dfc47501212ee625393ae976336bc5d7c6a31b61162e0c7858a9757129c333849b0acd2ea625a9536974f12ac5d1c05729312e7e1588b818c9649725bfc2871aed2da62568b618a5220025a1c3050f3a0844592c12b047201f2590c51d0c8a511a588c13127b22c3e00480dc9617015c96b49ff895e12ac83849fb80c652124fcc52903260572415c82b0a9d24c617982ef02d921b608f81192ae120fe0258211042e08e40179571020e04ac26c807d251e57ca3fbc5af0b72435a18ac0b7036a49fa053c1bb016d0186053806116c10c4e0ba81a52ca245a2186c25d01190b96065817700960c1408341a18a824e2a059c0412bed018605980a729d619a43ac81a12dea0c340308bff05ca3fd2186c315168649f418682e517024e045d542e585ce0b940208312861b2ea49c08b7e80c30b9c1728041061a01845e68313179d0c5617382e5008230846058313851a24c2188c099246605e4b1a430d808230846058bdf051a5b14436809e834319a4a75878503420c346418b4324fa2ec49c08b8a861b19a43be94eb01660c345a1927d06222f2435d8ba886231df49c08b7f0d762e8a186c9f90cd106863be87850eb2068464f8c83168649f4a9a8bb1171620540bb9141245a494c64541a18efa1d6405980a713f201845e686bb17e10186a9a85b500c22054a6e91410906153a030d27d16860c541868313062210b4a9a85b5102a4afca678847228222742a794c90a3a1fdc030883f105a068409c81d893f31df43c28c0b0d76337241dc1a725e24aa2059c0a701662d8236cc47f08cd1b260d8926e8d87007c019820e89030bf41084123819605ba059c2e3160602cc24086c305b60b741ac82eb05c60ba4020842d24de45441ef812300a201b419c80150d9227ea361c2ad0552120405982e316061b0c4ff80410cd221ec585883b05c2106453e86d913f120ee33482e316060aa4156825704720b8c4fc883b0db247ea585c2e7179e0a1c4e64b09877e05cc1c44a7da3f64d02240c0b305c62c0c36189ff008219a4a9f87850efa120411c82dd05520ab412b883b161229f241dc2e3120e20ec05b4b0985c62c2c8fd4a7d964229f45e849fb85c62fac58891fa93f30b9c15482ad0c1221ec4e689f913f6184c1438c24816719a43ac80b305c62c0c0e786c313fe2c943bd8b0905b60b74937825722212c2614a8cd722362e7a581c2b10c96496c964868f05b60b74937812307da0d6487f483b80d620ec19c40b3885a02cca7f94ce816719a424080b305b920ee5818b0f162220ec584448185ce0b945e240b38cd254fc1718b69039e1b0c15482ad05aa02cc12b848096d30ac4325925b25920b6c16e926f02460d6420190fe94fb0e2c5ef8b691686012c5d380cb02ee2ee491695f323962f82240c6690efa1e141718481162629f4235864d0c1129f6335848f0cd21df48c7878501320b8c2408b1308d610ac87f915f006a06d4106804b14fa061c1de4b138e3e049419c4481831e0b8c5d78b0b09012c1e1df8163078d26f63be950e90ab1c74a6a46c990aa5be458346c3977e1844161830d06261b0c36482e70cae096c33482db055a21ec4de94e513f12c2e5858b110d462c4a5dfd30b04b62dbe33483b704212c9617382e500822dbc04e88170ff6) (q (ReplayFast.packedGroup 6 0xc040a195b48177035c148922b1026202cabe84d911e2178c2f3880f11da010421690530d0e015c11e823b00f25dbc05d8726aea30accbd940bb860a02eab9cd3872efd5bfe00582012f595a869c3908f018a4e1c63e8c812e865dfa927d44926a12ace031830d008e4f2421b8d97290a5e2248bd5212121149e9198ef6818b4e1c06290910d36423a062d3871eb2423c148957d09b223c4476908d008257bc40a91411026202c35886590cba424c2938d9b122e422c0628a9f8b565a82062d38700823d6484795ef1026202c14888ed211a23c4abe84d90d62424c32c865d0a4e366c48b908b0bc6179c440880f2212205c4378c7b18fe422454f8ea515663fd41fb80c507463c041b394269567012c18296ff030603240834a9f81ae04c40a58984922f02e463e8f591902496c48b90530bfa5becbaa4527a70e424c84782912afa136447885e30bce23b484680412bde205c437880f18f631fc216952104c2414c559908b2d3212cc5b0908910023c042938525100623dc391924f0efe05eca9f96bf153e2ac424986250fbe1a2a927cff507ee08641d34ab3a70e423c148957d09b223b484680412bde204c440880f110e442440b886f18fa320455997391d4a5d4417a83052fa92ace3d2952120a609840318c7d190214c491b85c12716166c0c781bf03763a9427f94311e02493c22a872f156554fe3bf953e922f5de402b8916afab3fd41fb83a6aea3098403195b52b320514a18574d83624c8ab27c06318cd4e1ebea964f270e1a9c35990caa70f1acc35d86730c22010421e842d197232f486697431b5a5d4485f84ad2bee203c40992bf270e220444e906725fa5a9c03785fd09b242dcbae952d167a3ff4bc7828d1e265d3431b868d052a5f5e1b5965eaea319cc30881b1264617f4a9a906709564e1aba1c063061a4f1ab27c6b305065f54020809f2afa204c44084410dfa593a9c5c04b246e06fc0e08515042600949c5564f813e4afc44e86a7101e221c3088f6b197a432cad890bf0d76593cba884ab2e45593e29890cb197a1aec86697510f4a1704255964f2e855f563599706afa705e491657d184720862acbc1832b2d14ae291852aaf9f3a9ca248e6aaf9b080413c578382ea58d2bacc0c92eb10eb61d6887a8e4f221caf89537098a044409b882d105e235c8c388a70bee1c9cbc184e2af935f24754463d8bce015c4438485091654dc262863caf9705d429b8d92af5b012cbd6921e81b3036403c4b6189662d82be4d0591ebe52a46cf57c78a5a4682af3d5e728315f1621d820900695f0e17681048c87190c2938800af8319dc2c248d9a35a1e5a02fc6ab0d32010421688f1013e55f48f385e70bc619644078801110e131c2938575116e115c22a88d900be17dabdfd3751d054ede2558c968c8319049db57bd86a20ce2bddc4ad21d1554603784672a2a08ccaa857b9801651babdbc0cd09e55ed62e1853124bd5ece2fe8b930b8614c428785090b3e1eac39657b186d6548abd7c1b101795eb611c8212af571a2431757a9abd2363a1a7c10f069d5e9e27f818f2dad52ce32294b2af4b0c0408157a3a47a168abd0c6b32ed15e7e2918d3aaf3b442c4e9808caf371c7c38d85a0af332274b5341af88ce241c30081af03565e5e4e9910b01295e560d892368e5b0ce428a872d0c5d233e02b803d00f654dc22c96c30222233abc9c36b14b55e463ee82bcaf1f0694aa5578d82ea07dabc5c1412e5d5e2604c84372a2a241c0d791fb045a08cc59e846aae5f018c18680472e5e023421b8d97120e0934a4291fa861b011c0a3830caf0f0f74211578587ba0ae2bc1c6392d115e0626686e701fd0316a0c89f906de0314455577f8d364242bbec29528dd5dee0988ea4aef3015c9ecd3d91d4951f6216888728fa2002bbbc1bb0b3918f62168887100218f422c5775860a584cbb9c02f2ae15d0631c84b51001449e26f84db224d518e01e813126be1384a3156ff80965d04b7f577187c21edabb7c07900f604ac11c95b4ae835d040a8576d809649929c5d38b2861245e025807b00f208e409595b50602245ca18576b895e3f0abb4c6991f855d9e14a8690ac731db43bb9638aecb16d47dd57638e4e2374a7b57618c7e5a62bafc753070d5d76232846b0bfa11fabadc60508d54e161b589f8974f015c255803d113a226c44f8ba710fe221c4059384aeb3032c0e348cf8e4e23744675161967a041c080835522c15d5e10485deaeab145419c872f0c5d5d4e26c95b4aea332e483390c5219a01bcb7d85fd0f4a11ac345850f0a121454939872b0c5d5d3e11d9382ae9b42fc5b48f12ae97169c6aa54978a62525aba4c7ab0ead0d060ef83a7021e0d02ba3c1072e8b00bc10b40d981b21fd2ba1c45708aa017c9c1c5d3270617daba0c183060a10fc26c96ff020e0d7cad9573f829a0232b9ec78d0fd95cee7529739a6be4222b9bd5212e6b1ab48465715828a5c52a18d43b017a5b24a185467865e519ab99c7a50b821fc2b98c85328dd5cbe047932508e95cb60678034ae5723fc392572980c64c92b93c2ed05e20852b92c5b51f8d5c8ea5790b6ae431a9c865571f895e12ac841571da6be42dab8dd25b2e115c66022813d01920402a17c5ef285d5c2612e824d0671492605f9248a9c7002c00094e304f15bf60bb816ca52b5bf494a9708ae2f) (ReplayFast.packedGroup 6 0xbc00e8106add3202440e82c4a5b31694ad34ccb8fae4ad2663c053243e12c48fc80ab043a0f540878cc7199623f24bbc28b12ed2cde06592a892ef4b641b78b3712ee55248498699219d5ab69c58f0aaa931abcb74497784b60e8402096ad2a921abc7fa875f04b6011cb16905318fa32041d08ff50146597c4078f01110e05d429b96150ae225dc2f7808d0c5e0094970d39904293fc60bf8ff092ef011c12d914525c2051c041910b12ee5b22aa4c25b008e58b4020842d2126332c663906b013e12c431f805f101e479c40090c30b4a146caa456ad80825ab43578ff50ebe42245e680a3102a4504929908b1d4a597ca688f00ad5b010421690bb0146203c40992bf11022274220843f2126569c2a396b0812f050404b565f8146205c437938b06d60a54a2e83a2ab2b4904b014b3785162cda96cc36f193f447c71c4b3793a20dbc020843d08ee4b64b2f96ad193e04ac8eb8da5166e2cccaca86971b455ab68498d9b2456204c020880b27ba205c43787fb101e55f4029825b07423fd43af8611058610b431f96e318fe3a9406c812d01b60e9410183a7079623f241dc5372c2a20ea64fc43d08ee096c1618c9f2d5a17f4b74c69721215ab612d8ca3aafa1364b564c9f8c2201046d28c9f194648ac152957d216213642fe96adadd256d2b2fd2d91c7120ee0bf804b013614dc97c80cb1075565609d814304b645142fe897724624fe48c152d9887a11dc12d836f0d321abc96c93e1a732084296cc62f0bfa433a88fc6af1c9d33d6034911e99cb1a648634ce18e321c6c3f84cd3a41e442a667cc9101290dbeba9836e992301a423a4b1b851648aa152c4bd00a6203c409910d101602ac05682a500f1224666981fe86df534c667959527c20a2c67087bb06dd16f696c880e86df2f3458d81cf0082367c6488ea92456014c0258817101e204cabe88f110de202c26c84df09b6178c03c976f02560bd418291571fea3c143b283a5256a43c41b788910b7925de8a2897699c3107c0208d9f212e48ac02985c7101e204c886880b2cbd334e08c81fa999f0a2ca699595199e010435582c3013e204c405880f221a12c434c8cbf1b8e33d4b564ccf85160b0c667842d0082027c40788f1257e2274b5884b10982204c405910d0d565d5414e829f1b56014c0558079031e15dc087923719c2339447e4ccf8082027c95f889d1026202c407910d09621aac21684c12afa23c4b5885471b6a333c66996ad80a647e40558079053a0a7cb56540581b60e3403c800b28095656a6980412b2a22149239656ab2b0104aca8e48af2b42242708ea4922317f448895732d42094abc5c4bd2f130a8c481c903013d5df69c58f00aef306840b752dd89764b72baac4b12ea3027c40b880f0ff64434ba85753883e580aba8d7b901595ce634c8daeadff11dc6c796fb8c6217bc2b8562d88e258b2b77c0410962027c4788817101e204c32c87fb221a2204a7180acadab442c98756b189625ac2b62c7090421473602084b123f2197c8e649118bfa2444319957300e61cbc19c96a1855e1e9c348565f80f204ac03d823903fa0b7c0c782952b0d0a9608783d5054a23f2abdd34321214ede02093b6992f12cc64b54318d3239329c5c36b2cbe4d429c3d2bf2a694a9611c83ae9807064cb774a438eba4a92463c0410ace1364abd47278a6e05ec2b643719a5e13846dc4223860a5b120cdc1792da902ee05d8fc1051602ec0cd8e7d04463ebc020843d085a2f347dd83711ac61aac478809f2afa1a647df880f10263f0c443880b0e4e3ef42568c970cb23e8c5b4806f2eba3b6c59e978e8e4f3f0c6048c050ae6498c3938fa30956233a1b8c0bb033639f41118c09180a3ebcba19768844701047d78f2d23fa204c44095951f7e4afc44e880f110e205c3fd957d11e22f34ad886fd09ba178c7dd8fbd0446358ca53800b00a25d52111c5310d323f0c6048c071806301403182612a423e8c25584c10d5e16947e29321246e13fc0df81bb08ae1154a188edb0016088c02e833b06e250120cdc0bb1f5e01042168a4311e2027c40792bf113a066c7de96a71f7619644638b691db5066e02080bb1f5e10f4521978b1ac6027c40b87fb101e23c42f185e72afa035c6038c03085a06c4a688edb0a56066c31f946f10020a5425591a11f452b56a909768948702ec0208faf1e5a027c40988812b2a3efc40b87fb0d323f0c5218fa300de54846b1915103365df2521c0bb1f5e010404f92bf113a56c47de86991f86204c44095951f7e302460294c90d5e3eec9c58fc481c7006c071463daea64bf20cdc041013e204c40596fe818b080469f40bba70e423c14896a1018a4e1c020843d2e72320463f8c7d18f6366c91588f12afa23b440b88130bce178c84687fb1016220405d8ea52e76137431e806f2eba1c9c8458b3d2f1e3c049618529031e066c56a91a1052a51bc005820300f204cc1b8472780de06c4b7d97512f5d18f66cd82912456204c440973b1016203c443957d11e231ec63f8673087a10b482984770d0e08ec31e8727211612cc5b0953710023c042bf81a502ea290a393c2912456204c440973b2f2a1ac484940bb8522366c91588170ff623b4846957d09b231f464081cf087a026402580bb086e01bcbae8727167a00d41009755aefa4542393c06f2df6143cbd7943b0a2a))) (q (ReplayFast.packedGroup 6 0x65421e8d9700de042c12d848d2c7e468426e85fd2eba1a44317812507da16648a7872f0a261ba419c44dd891a4684020809f257e2274ad8880f2212205c3fd869909ba063c7ff836d120b43040dd8f1489bb096c020809f1026209c405962104220bd45888eb8891b010404f806f1b2e10dc409880b102e1fecabe84d90d32026414a82a905620ab4a37800b0402529c75c804b2ede483c01a83012919042e0ca806f1b2e0a2c308805f087a096c085963f23420dcc2fe975d0d2218bc09283ed0b32453c0e385130e5e1ba429643738d32017c7b6436d86d654e400781588217010404f88131016205c3fd88f10bc6179cabe869900be0b0c14a82a905620ab45f58bef0c7e51bc13d800b04060d9c03d959d06960904424810b1e820db49c588031daa137426d8e75284e3dd2085cbef17da2fac16195e32c420ce473a810b09ba23f41b98802854f105416c4195854e366c15381951c720a2c02080532456204c405948900f50a9e0ca8041087a2414153828b013e203c443825b05be5bfc34c825b0d5e36c42468dae854f017c48281950586010421e8d0504b60a2c34c809f1a324afc44e82df0d5e56c468d8d13091a0a9a482c6110586010421689e30962014c482828b11e2475c915957d0d5e479c8ee834b101e491c32c821d0482443444c884f0156151c465857703a616ea4f1c19500be18441618041087a0a2c34c809f257e4edc44e8c8f1be238d412d95b10d5e38c471b82a78f4a11dc4e089e3143208741534c8f8d32096c88f82df1c9a12362fe86910fc218ba1e8c41505b90656020829507a212340ca8d0d1b1a12dc02d80ad18b720740cbd2bf2cad065614a861100be0b0c71c8053051648ac4078813221a202c88c95871ea6317c62d8195032e23f4101894c96b704ac11143a787f60e9a246c295008232841e8829500be18441618041120a0a2c34c809f102e204c9db87fb101637c45ae8b5b04b618fca37827b0016080ca5380791ba604bcb1088fd06d2383a1e8c48d1b36123414a8611008238e4029828b23ae48ac40b880f10261fec886880b23f2561c242810f052a0b0ca37827b05d2080c1e889db98fe23f2246c48d13b6328c0208295191d328e02f80411a0a2c6458b825b19461a6404f8d19257e0abc15585fd113a18bc39795b106725f6c6894ca385264c2c20a8d0893b70a5430882c300820a2c34c88f1013e205c40987fb1016328c2fe946f0016080c03c91dd0696090442488d7119a276a651c699120a3932647c28b2ea9241602084b1239a241404f448d991e366c12d829500be01041458e3923ae48ac095880f221a47e425e90910bfa328c2464c8f852a01046478ca185165d546874c8f84b60a5464785fd27c218ba647c611058601041458699013e203c409910d10161abc7338cc723551236bbd8f5886df09640238bbe80bf12341b7805f087a5f8a246c36f00be12349254b15883e4bda246c05f04ce0dbc0318cf92bba4f241549325091a107c58a934d03d248ba5e5c6cd0dae1c6cb9e4b15808e1c643fcd7272215123602f826706de0e840319325191e0aa4145829519f20104800938b0ff2442c2468ca48ff30bcc17794851796125c0d2816e891b018c67c95dd22161a64680405f86de1234158973b00be0dbc24682b123fe549405c8c8f05ba10643fc86ab1942329453e405f86de1234158805f04b64baa02fc36f091a0a2c15886c92a2a549464797ed0ca61ed4348871d27120b8c63c8ca119d22c54255805eafc3015c8ee577d910e54da246c28b091a534e21e847f13a13236101946e891b0dbc1618c8f0516123430894d3008210b46e690b10c7e027c9db880f210e57a448390eb034a2da479447f9883e106467d8cfd23f5123624687f9191a5cee20f82dc891b0dbc3fc86c92a2a0e0c12d97ef25d60dbc3648c8f200212340d2926e891b10b434c90a5091a3c2ab56cbcd172d1fe63fc949b8d32508e34a908c991b1a64bf047f984b60dbc145843d0ff2508c1d0949b0d323fd4bf996ad191a1c7438c84770c6532361b782ad05520104216831314fa32149a88c8cad5b0a54020977ca937107c12d843d299a171400b8ce12e4e526aa11c25b06de0a546478657008210f421683a12d5a508c34c90a526a20c4c84e535196424d42a11c09928460c4c25447f984b60dbc15682950516323c02095e91b2e241c0d283a12d5a107c3fc8f7b0d323fd49c58bb28ff301043978699269a171c0f4836506021fe4b9d56ada002010434c96acafe71cbcaa4c4770c69526e15682a90b8a53b453e847706c618d259bc171166d323e357954906de5fcc15880b92a4a1aa46498c8f293629f2bf9c6af2a921a5c35490a8afe3241c0d58ab2891b14a424657e3a8565cbeb978475027e2acaaa4c7bb06de10f412d9549056247fcaee95252a2a0b7c0d5841908ee5f8abf7c41305ad1f0e57087c315bd5fb615886c92a4a55dc34793890dc61ed2bf5c5fd263255cc34589730a261b843da57e989762002bf3c29512055f968648db12a4241aabf1c6310c6a21542ff87350daa0ce2bf0c6950d2e42aa99ec529267a4742befc25b008e58b24bbc02308c90dbe14588ed12ee0dbc86486af21195f762099602968f2d245a38338afb74fe4287846aafb304ac07357d58e361a422a5c51d0a955ece1d8816caf5b) (q (ReplayFast.packedGroup 6 0x221c88688170ff655f403a86af0d3219643088b9128de0a5415397e5219d351e71c828b0216096402382130402010404f88170ff61abca378295054e393a663ccc71bbd344e085804704b2084c100828b00be010404f88170ff651bc14a8f5902160964153805f0d5e3dba680c17725a518ce38e87190c6533a6020978a998f0a541534ca3882a0b825e2c0891789328620a930a992f48cc0c78856991f0a540574c87855e0ce262fd68d17df4784a9a48ab80d60f7c4554b8f887e13645c74bb5a23219f42b84b91896e016c2b895ab28d201649f99762971f012c18281832e8d2e2e0c8836c915721544554b11a2561cd4381856e961b012cb93802500d6499a4f1c40d05bd276e919942727ca066a455c215111f0bb4bde484b91da017c7b4471380de092c302928c8217042c14594d28e1f58e446345278b6a14963b2882a85ef027c95f889d101e443425891d72516074cad34203808204c48fe88131016209c03e97d1162106560bd929f22d1042e0858d9b0216065430889e30516096c38789db04060bdc29294a700a202f2292c2c30c22010404f870f04b6080c40a9141101e44242928c97211514968d08e9b20ae58847fa95f5270a149a17bc041032a278c14588f1013e204c405810b0e1e184412d89db0406468441388170ff6203c2f185e72afa0b0c21686730c720e0c40084c705ee04c4a53967d162201f4005805700aa0cfc13e8c5f04821d0c44742f7aafa10b4020809f101e18e433983831002131c4098881104e202c40b87fb11e2178c2f391170a4a5a2432182f7171e22aa17bd4492d12221c16196211fea149cb0c871505ed149e29390548a4b010482b8057194604bc03c42038082027c47885e72afa0b0c21682b10a4a080c8518c97120e4172292c295013e205c3fd97b9294d080e31c8295013e204c40588170ff6238c40782c3222e51bc13d800b0406487c03c8135025e090442588a70e263a9c25c968910021494271471385620a5416196211fea0da448388fd07061c4c38a868293b7065408589e305161c3c9378041032a278c145809f02161c3c40b87fb052a0ac45868ff513b618fc9c5946f04f63c2400583670246529c75649db8216278c1458b0d1fea0a54020809f1026202c40b87fb0c220b0c31c89da961b0a5412d8041013e204c40588170ff65884a37800b27b11c3e12d8041013e20548a088471026209c405957d09b21844161818f17162e445f78ff50e1e19cc42a8ca1161a422cafa8c971d4a012cb93905324ca4222586c041013e203c88488170ff633a2387c18f0082027c40a9141108e204c413880b102e1fec407957d09b223c42f185e7058610b45da863f2dc632843878c9d1936428c75695f5192e426cbb6905c8e1f221c26c82c3008210b484595f505ee321c3878715161a2e3cbb6961918bd2fbe12d8813104e202c30882c300825884153821105ea2c447538eaf0d2e325c7568e9b0bfa323c3174b918082027c409880b102e1fec161842d052a2e447fa863f13b75b8ca37827b0016080c1b48079025e276a5dac09f1026209c405880f2212205c3fd863f2dc60db47848bb505ee3c0a5c8c2b105520a5404f88170ff6203cb1095e3042218fca3782ed0016529c7568b910a5a5f3a5c5c18f04b6010404f8813104e202c4079109102e1fec0dd8b8b056212346894b8b808223c4abe809f101e4424409880b104e06ec0c788170ff6178c2f3842d1a8e34040dd825b2c42331c9a982112c7e0bd45888b8b171e39ac7568bef1d35351e020809f101e4424409880b104e096c0dd818f102e1fec1548d13998e34066748ff49947221cb0c8715194533a61b68f00998f5884af1821105da0bd4a198b111721328e4438639096a2ea4a3e940e992f010464b4bef80ae5d04a53852a85ef12e4b4488010c86149445b8803109622942718131294e2c4403e805505ee09025f6c887101d278e08584dd80be3d62085c25b0216278c26e84ab1b1d13760ca810b13c613741458041013e5ce41588bed017a01444078887087a363c22c85ef25992fb6145818f17da2fbc24184ab17be348c0dd88ef1a6d2fbeb9c828b0082027c95f889d0d5e56c44079109102e1fec8f385a516720ac4246885517de36a40c781bf037650cc65187a5194b102494e4ca39a8e0db48004befabc60b64a1984151b852fb60c7828b0082027c4079109102e1fecb108bed09562f7c6b881bb06da34da5f6c28b11e2010404f92bf113a56c406b880f110e205c3fd85e72afa1a64308842d295e196440084c709c6229446b8d8f29ee115422c805d281d278e085819500de4b24b9c44dd8216017c6a8410b832a1844161804105161a6404f93b7021613744f182b117de2fb405e8051294e3a725f6c19505160b0c30880410d32027c9db810b09ba1abc12d89e3056212345f64ca182622c44a0281d697db096c42a843d08ee18d46318bec991f084416c841527312fbe145819500821a641618611013e4edc08584dd04b6278c158962100965c9c42a848d0082027c95f889d2b621abc40a9141087a11dc31a8bed017a009410a93991fd2418c91b90612aae53725f6c041013e4afc44e95b120d6418c5f5c72f2865278e020809f0586184434c93b720d1137608580410516027c16186110d324edc02f8f54891b01b4b64410b8516) (ReplayFast.packedGroup 6 0x245e43d866887630ec40834905a11e12c4b9148dd88e2119245bc7430b3610f445b88dd120a3cf22bbcbb50aed241612c88ed8282011404a8c9101192376bee8f68916f099c3218ff509623cec022804102820b6c046829500a24fac05648ad83b63ff23a1c59b0e86385441fc2592c411d0e708864384ce58822cdc041107e166c3a18ff48b3720fc32188ad0b36367ca1082392c41166e45b84b1008202744078813257e4434405889d2d1a28c42cd8db4916f12c40ed80411b8a33b4677870e915b20fc020842d1a2a02748e0881309b2202c5a1483f8c86073c0ed843d0bce3fd4025825b115a20fc334930b05b64e8410983dd084a081c16087e70fba4cec31a921508ed20fe258883e915b096c02581cf1a12385c334930b05b64e8410983dd084a081c160877b0fba4cec709921529ba12ac70747439aee38546128c290e85190e3218e111ae63fd4452c4b100820274425c80f10264434405859a907f01046178d79185a1c3a321c0410bce190c6fa8f5f1aae2f945f1874389621c3e4ef96e88c8705f4182883f1b55179e18285e584b608422f1c25b0741166eaba969b23f1149e029957509625a6c05645018db613ca26ec23905b10fd688691f887e7066442b4373a21a325a0edc1db00820a2c1fa810b06e60a2c0ed804107e60fd60518813110211042f2908c87e70fcc14581db0216010404f8815257e450444e8259008e5c9c1fa85270082027c95f889d0d5e56c44078887221a1a64abe88f111da10b4863850109ba3922280ce492b4e15dc83244ddab4e5ac4baa85a50a360a5465a90c9216a0c6c85e44c786025c021fac041013e4afc44e86af2b62203c443910d0d3255f447888ed03b6344c2168c2b1c2a402480290012eaa569cb58968d052a16942bb851b20060c6c7f743f38516076c425431b8f4a166c3478509093e124c38742e7ae4e0b6c17083dd081257020edc10b008e099c689805f008210b417395dd00c650d4b16812b114a3fd414980a3102e203c40988150ff622044238441087e179c2f1909120a618fcb7184dd2e8212d42638f5918fe3c04053908b0c8622dc3a1857f0a020c6c2ba81da86370fc41fa83f305be0c6c14a8c8c8e8712d402082930146203c44384570e861152452c10b06e7018caee8d1300820a2c4018373013e1a6495f889d09ba56c448280b686e7042c02f8df085cf0b9c0858d1300be2d741b98ff50526245c6ea8bcd1c750dce5ae810b0c22010414588a506e619cca9088ad0146203c40a92bf11e255f488688872282227429388dd2b4e15dc8304b5d8216344c02f8b5d1fea2ddc48bcf590526245a5bbce3916bb0a2c4528373115a237421688f10082027c40792bf113a5ac428d86110ce655f488688872b4e15dc2d286af2b62042c1338855008e5c9c88488170ff6548483590632dde4c8491b87a517160a540928ef90d2206f42ff8ca5162523761458373115a010404f92bf113a56c44098881101e221c40b87fb11e2042ca90842d193e38b425584c10cb216944008e470a361e9499084ff08ae1154a7185ef2ecd22b6085828b00be548433986110082027c478957d101e4afc8868887113a37ccad38f550aef15c4ad588572232088446688dd2d010dce14582e70216099c02f804106e6027c4788699257e2274ad894310cb2010404f880f110e443440b87fb2afa18448608b9120d211c403485770c6a0d8c232850f02992296145810b0c22344c02f8041013e23c4abe8699102e203c3fd910d110e3cec71a865917223842401c6991ffd0b9e085804704ce0b9cb93885528591d0e31f88131102205c3fd867d29c5137602080a3101e442440b87fb27164bcc1b642e782161d0ca9084dd05ce0a2c30880410146205c40788130ff644344438881088210fc31f8e391722414a3a1c2e721220a2c31c8ce905ce38e22bbc47100d24ff2297c3e10d1d137626e82e78516042c02382671a2601046e1809f0d324afc44e97272b620b9caee9435028a21544fd90c085cf010404f92bf113a56c440a9141101e205c43788f10bce55f406b842d0aee149c17384ab0cb2197440084c709c6229445687ff2ac61d0c1b5852e85cf035c5bb9521246a23c4020809f102a450495f889d0a4e56c44079109102e21bc3fd85e30bce55f421686590cba200426384e3114a22b43ff956305ce1d0c401852f17162d725bbc69916ee12c47264b7780821a6465f88f1013e20548a092bf113a149cad8880f2212205c43787fb0bc6179cabe842d0cb2197440084c709c6229445687ff2ac61d0c401852f17162dda2bbc041013e4afc44e880f110e443447885e70d3255f42168e350956130432c88010aee384271acfff2a423fa26e1c10b00be370c6f8d5dd0d323db26e1c10b06e60a2c4788041013e4afc44e880f110e44342f3957d2a42035c02f842d1be6569cb588f550aef151c42b95ab0aee570a6c6c4d926f9321e1558c869a8f0bccbe14d1380be042c68982592c4250d4af196e5245d344e1458d132ad2042c12c828b1b1a351c1088041013e4afc44e88ed1a2656c4357968d0d32252485a90bd2192431c20a97329b1b344c145884a9a27042c1458d131a8e363448bc041013e203c443910d102e1fecabe88f10c2218fc5c88ce9122e414a6c6c10b008e096414588f104260804020809f101e))))) (q (q (q (ReplayFast.packedGroup 6 0x99c0ed83a1093b0a1c7fe42c583b636b402c82c5116e014c0ed80c3294e3daa162c059058a22dc0ed8041085a0b0c04f957d101e204c405888108821bf424e8da11d560c668eb8053063255d224ec1cf03b60b0c6d68041013e55f4409888108821bf4405880f085a475c029957506961274a7a80d8893b2e645cd95d4858b016416288b687470a1c6bc42c583b6010421682c327b6470404e86fd101e204c40582c51b423aac029942127ba0c6606c813329e90b16020809d1026202c407910d096236b465d8cb70589030e0ed8eb680b3166c02c80c3093a0c641d18c2f211a2d747b44c2f874628c45888041013e205c40787fb221a44246198f5f1fea30bc7824c33aafa136425891e70b4a2eac3bd8f690b7243221d1cc3307464234abe84d92d9e010404f880f2212050402284b123ce42d42a48ffb1e2232349508934991b3fec788961721690e8e0a083a3211a169425891e698675a945f2c259021920e61b58c2c8633127406180590b36018406b81db0586423418c8daa893b127402c80c30b362f940208c33191a3244051880f20a6443425b94692122192c41c4c918082027c95f889d11524184b468f54991b099c022962c9867099c42a8267008a050404680512c5a010404f957d101e13648868d4724824bdc14a9119015a12c48294be580b25bac24e4b338b7241aa4a6c6690cd64cec17082db0c9a59c487b862e920b4764b3881fe905f0b64264c31f0581127602c80c30b36035c24e84c9120a366c417890580c2076c02082c3013e4afc44e83191b4e5a346a8431980820bdc18c44c980b2030c2cd84c9105e366a453c649224d043e1a5805323f202ac10e810e905f01048eb957d2456203c409880b11021104aba834b0472221c0ed882f087a11dcb7d9052905f1bf4915880f221a0b0c9a190910c96488c14a94f5129913260e7849d00b2030c030859b01ae076c161831909911b1606584e382e205b2264c4e30962479c26486c5083e124441782dc8d8b53ac99d86c5019605c44824831986636cc2d68dba8d8b010404f880f09621b1469d8d732c4e36ba362c6c5054636e2417c041013e203c88684b1052a02bc0c792f91a764e2c6b946c5808234f49c58d7489c712c48f395e5099336c42d98da6863355f4020809f1026220422086fd1016203c88684b123ce10b48eb9575172247e41a583190d8a04dc418882f11ce229c27185b30a8e1af433c8800893b030c02c859b093a2f9406b8b1109923fd488a8817101e204c3fd910d2212202c5998d391a9e30be1b58191185a42b40ac4b33894e0104aba8b330cce192cabd4b3384723fd43ac80412cbe3c02264c0610962479cabe85a509b22eac3bd84b123ce13246a885b91b6113260208b9105ee2f6a24ec59b00b2030c020843d185e44544078813221a220421f84d904b621540bf84c90c5e18d423b85fb0bfa117c5998c8d093a126c95e4c8d894e4fa42b7877127c52cce5999343193530be02c817f0b36030c25384b12afa479c26c85a529d615a25f2c4a703061e14ac196a50add030e02c859b01862f947244c2d8906121494c4c29808a5c6408382f306712f96abe84d92dd630a45f28e389853099c42a8045028202346a3924126153096334878329012046020927d10210e8e0be841303fd030e2cd8059018638e41d18be59c8a010404f92bf113a20548a08df3119f16d4b68882a8187166c061805890231d8492940c38746030c71c43d589565b04467867528f9030e020809f1a1e01847228b65257e2274b538e4729a2379c5f28e112afa136c020809f1026220422086fd1016203c88488170ff64e2cb0b836b001e002406192ef04fa01e48ee83d50c9217541a5821d10212f960be84132bca19a452e8e4f0eb2332a588c4a7284e48cc1f28b1087472f94020809f1462205c4378e111be626440bc8de706d619a43ac877b07460fec7274be582fe469c2538e391c9e1a8c99d8e4c97c706dc19c490582d205b40d38904962328c4482d27710f6193c33344c982fe469c253937f02864764a638b10818f12bc72e40598b36076c06388b7218a076c020809f2afa4afc02c889d120a076c2649067211e22a6020809f1026220422092bf113a203c443910d2afa15dcad344c988e2025c7b5405984ce076c26c810d1ed6423c020809f1026220422086fd257e22744078887221a151406b81db0962569cad880590b4a16e4a0795ab20ce099c42a804508e201a431a8631012623442fd8601197242fc866813d06721ea420484c88c7b191467444c98e5611943f785092c5d04360228ff0818f166c0ed8041085a0b0c0638ced19de397c6e291d72456014c40788132afa202c440957508820d2c37e94f50fea2534086829d17c5031e2cd88b71716096c02580d703b6010421682c323ae48ac029812b102e203c409957d0ff6202c44084d92aea110431e834b0dfa0c14a7a87f5017e132408681011152138c2a28c25026e073c0c4815517ca031a612c2c310622f964268241043a2532454c34b29ea22a4460884d0bd209042ea821d04f12f8e14f88fc972348ac02082f72ba9043e08783d523212e2e0ed8dac8b370a1c2cd4b778c1e18ba45bc1db1c951d0e0ed90c48c8714e42d1459b8b361d0c45b8643107e3fea5aecc5f2169190e0ed86431fea3ff462f96eb1fed) (q (ReplayFast.packedGroup 6 0x328caf196210426424c2e7814d08561e4c2d8832f0f6e2bf2689c09900c642b433b9117285a344a79fd435028a04f404c80630cee10d402394449a270964a1a8ea525d23cfc14a8d12a22f42b40319129211942b60eb901aa1470d9cbe54c4383ae310a2c3c58728c1098e03187270b9e328c1318314a0fb075caee90308cef10d4024920e802314a40c984b92bce0274008880f11262da433b8588a013496c4fd831f28a1401634f8f5896bf0aa41568b5e9fe341f4aa290469eeb0efc1de8785030d161e2c388c9907a232279fc645102e203c3fd888704f2002c96b4ed5823a145a735c699190137d6144836c9be31474aa04c31808e5c9a583cc2f285611d4a8a82a9055a3b5473547f980c60ab405e83df05bd12761e38b07030d075e0eb849d17c2022421e8df5285512760eb942b087a5cbc0eb849d08263cfc0ed826705ae0aa465e806319f250d402387f88b371a8c866449d83b63cfc618849d0b3530c679f806303ae33e4a1581db087a50d40238259027e2acc23a8f752e4e37c4154979d050e30c27bac1d706263cfc0ed95dd2196076c79f804100c63c4c7fe836b1a7e4e2c0518a7f801e0a5453f4f3f83ae50ac21e8f3f011237d45f04f3f83ae50ac21e8c2f2e5d334e0438cd29d3b107c2e381fe83af076c92582a9055a3a74a1a804704b2075c09e81452e4e32f419c41d79d3a076c8478f3f03ae50d474e81db093a3dd492d8ff09eeb3adc8fe92bf217e385e44e95b083af50d40958259008e3a7492582ad055250ac0ed804100c6577479f908f1c2e027c21b8d97120e11c440a9485031e0464423833906b60d8c1aa95e3042a3ff421581d903ae0fec23585a5219a4d342cc87f09c2f096402394351d3a492c14a81db0082577470b809f06aa205c86587fb0c8a5c0413c4f3f9d3a33b25afcb5f28a5385e74e81db2bba5c7c65e8e17197227ea76acc2f04b2011cb938f75286939ae12c8ed5185e011ca1a82a91cd53a7612c8047087a492c76a9435285630bcb9382ad055210f423a8f3f1d393fc6af1814c9eeb11d479fcd97120e0464af183389dab011cb939435055a0aa45e28b5f028a215419c4e9d887a39ae23a8d97120e04641734dc38a62129c2e08dc29c6b2fbca644e17a3ce16bc85f4df584ce11d26f8c063017a079c16b4dd582de05a40b992768e4f1e143934dc38ef6231a6bcc5910a251fde2da87f69a9f16dc84a4d258dae4632689c063017a0b7c08c8cef86b60532674c16f0315333e0be8305077932fe1438d48991f139c0668100858b0c141624be593321f1c4d548b7903a207c43f880b09174bec22044619b3a4dd469242c580960b1218dc42b165505660ac815d001e122c13e40c3997e22dc061805903b62f942cd8059018622dc65f81db0c7a118402382592e4e010404f88131102110495f889d101e221c8868f6b2196423c25895a70d6a56c465e86130b4a433485f85710a6248dc18d906688c3010404f881311021104308843d008e096430f86131382271423a8461061a4b5409f97270c22187c309861d138a271c38e894922aa085420f842b190e0b7a5f2c041013e4afc44e81db17ca323c84784b12e463daa647c611028210f412c8ccf22692f960ed80412afa13645f28611087a323c23a899b02f23dac83393ef1e25323e0ed8041013e18f4abe84d917ca432c02282592e4e4afc44e880f221a423c7b58cbd0962569c35a95b10b4a433485f92370a620c6e0c78c8f06352c3e23f899a94a7327c94f483b82fe20ea0b6d49102d9166e75b8bcd216d0c6612c961d04224b5417a97d881870c6402c81db197e22dc674849d03b6030c9ba90b70b364f6c0ed8041013a203c95f889d04b2084417a95e31026209c88686110962569c30f861d1ed6294c1da82d9052a02bc05681d3161d294eaa98a530efe46d2676c1db1ed533a665f81db2fba127265fc059197e22da665c211253e5eca65fc1db1b5a010404e93db1026202c02992fa994b1ad48004c9f84ae092c19c4b99834e0de4bc14b43850e3cfa18cc31904b258845cc482f931e185c4d24743832242b4aae43199732076c020842d013a470440984d910162d0c6d642c5887e1364ba3405986320b1402c874287570eac0b747439d6a4dd485a43198e86016418c8a31094e4cec3348259042223cc3c091a30616081c417470fa0121a8c800431980b20b143a18c9f211a12c403081db05863ad46d58cb30e1e0c6264fc2c51c911d0e1628742992f1dec33442c5858a01646174c9189561302646c22d04620ce218cc041085a027cabe88130632564a619c77b0b8e2eaa18cc6fd013e204c4058319101d30be12d8ba7a88e19a25cdc2d909930c84264470f80821c3a5aec211253e53acbd943a1895613042558041113a226c44f887f10162e9c220843f28fa1bf426d8640858b016416288b703b60e840618b5d211e099c0ed80410962027c8f388a91026169444088551ed616e42d78cb920ce42fc866847100d218d431884650e5617ec300850f0a121bac20487a10fde1db4b8e4b5d83b6423c02c80c303b64dd45cc8b5d216d2e660ed849c96bb0b1445b84b10742099c0ed8041085a470404e84d9101e4afc886889d2b4e16947b585b9219a0a9ca9f82951e26064405743a1858a22dc0ed83a1211e076c45497df20cd166e0ed908e8743) (ReplayFast.packedGroup 6 0x4ca412d972723210e8e6db94af113a4afc05085e707450dd60978520818b17d4062812f01120dd48048ec486eb114c04485f508f203140978197096a10bc3398b35166236746bf8d9f009601042f885f30c8a2b7454d82871fea05dc69c85232752200444c888910fa20f496b93c325fa1104004805d0bc250640af8375224d17d60cb825b0096114c33980890426082465540c5811217d4062812f21f2065c0978089200a46ac90a81830f0a0c141e384150d3e1a8c6e452158d3e35da8d5c38b0d3e2dfa87cc4b51d8a479c2dc85af0d3e40146e48dc31b7917d6044867308a6065c09780c50bea3ce6253804b04b619ac32682131957081c30792cc8beb022462140c5825e065c2298673011235fc02580c508f2367c2f885f315ba0a1c7fa8183153517ce87c82a18856084a062c04b0112096c0ed8da114623fd45888213050e031469c412f896a0a84a6e81970be601342298089058617d425292cb08a211346548cab09d204bc6128f388beb12d415094dd0bea1a6485b519190aa4ef2856c0cb031117d62f992cb032d17ce15085f30bea3f7e34f902c8beb065c2f382a1096a17cc2fa94dd058642b40978fdea15b065c04484a708a619cc161804b04b619ac09790ac8beb1a6481742a18be6065c04482a108a60b0c0978ff50bce17d447ec4a524d117d68c8902086d313a427894808543065c15083690bce4b44853880f110e2c2a1b4c0392cae203c4438b0b0bce4232150cff5058604be3228057096a00e4143922b102e203c40987fb110e202cb718b0b2be201e438a85f5025e23f4150836904f537c696095348be7191402b819701ae12d421780890216533c8e0953527b6203c40986fd110e202c4408b0b2be22ea438a85f328fa37c288bc54513bf00f44ef94eea15b084c79c864d222d37c6a0895d0929b096c4a64b078b4e37c2230d1af05b1065e5838089215a065c8d58d7f03b636842308c970112367c34e8da4a35702246cf91ab0d2a36828e6c1bb017946ae0448f3e832f42b458384530112065cbe48b0b1d534e1c4444197a15a2c1c0cb8ea923232c2c8c6cbed25a1065e8568b07231a065ca2b908c832f00e47af8b0b032e22228c6d0ad160e114c044918d28ae5f228c6c45301123d0c6898f60a15b2c1c8568520a29f013c88fc4a30899445e10396b6a15b42b401c8057160e445c6178eab0516027c409880b27b1445ea5490ad960e3d62737c03900f24b049744e6b8a7a5dda583cb07011239ac737907ca1431a7c695507d8d3e36aa804ce350d3e36d2737c08902161a7c7378e73a9523ad2737c69f1efa39cc9ba86a31ee6325c7c04e6b960e39ac044810b185e36b2735c0890216015c73594a7185e3ada735ce710112042c7b586a326ea19a47b2877b1edd2c1e7358e6f160d401634c8ff18d3e371279fc4531a253b1634f8d84960f022469384b5011247f495f889d0d462c1c621c6991b592c1e0448c43160e3602737d4a90d3e3ad4a548c2f0d323ada735ce6b0d323daa735c69f08a602246178f4b1a2711f49cf4727894e1c9a669c239054d310ea578da6978b16bc0084b07894a10d40448099098256c42d28da916762ce46d885310ef64e942b3864d09d613945dc4afd83264b0a290c0891b35044e3228057096a10bc4078813110e2c8440087f5110257c45d48521087e17cc0899126956752a475249fb8a7a06ec0b447b78376048a19bc34d0481098e3b2855283af2c8445c8a9e811357740448cc503ae0cdc0448259286a577413191172195098e3db81d70132018c33b8263011250d412c95dd15fa2acc7b641d78112075caee8c53285a0224aee81d704c60cdc583904c84c702240eb95dd13f6314c1314337866e018c89487b7011257745634b5f8d563dfa563c6ab218d2ace86095b1113a4afc8fe8eb88f6f0224aee9090866f41f4044c08915661edc65e8259066e018c89a80890db61b5c36683312d2a4ed427b929f08261e14bc78389158d0cdea1a82590f6e02241928337029a445c65e8ab39cd602223dbcc43011302243db89fba86a04fc5598063226a0c3467c8259008e50acaee8099086a44a4669928d0552081c30397ef2b1d1ede04481d7187e098ea1a813f00c60c3493f4089a8561edc031846f2252098c04487f98d3e41923dbc26301121a643db869f04b22f14023972703ae2c1c7f847b7a856075c23887b7186e50b2131c06313f644a413190051ed10c669de8b1e84c7026403189fb0cee0964a1a8263201204f479f8b5f017a1fe40e34263811227ec04c80630cee50d412c82630d3e2bf403191292179098e044831913f610bc2b995b1113a226c95f91fd0c8a2c845b0869f0132018c33b912904b250d47628e6f1d7a5a5425282632cfe08424fdc259008e5c9c18c942d08a650ac0eb84750f6f30bc81743198d320226a158319011211bc8294089863250ac0eb900b011211c458390210d2a408a18cc7b7215a0264031867704b250d468989fb063240248509117ad2a03ec10849fb8f6e42b404c80630cee0a1c7fa908b2bc627ea18cc09900c619dc12c943515fa42847539695007e4ba426c8813104e0c62689c7b7215a1a546894b5f84b22d7a689c09900c619dc8948259286a427c57ec9fb06aa08423dbcf59222e17c48568063225215cc12c8047286a577468982871fea))) (q (ReplayFast.packedGroup 6 0x4b440508b1d169605dc1498b26914b0bbc1798bc324ce339a422cbd9000e30144528b6304060644ab28ab5064e0cac0aa81c305de0bb44c689af06d62c9c0c18f75135a0fc420a826d16a216e44224ab596c62ca4258809d101e44348848743195122966028bd9000e22945ab8ab5177647f440a9141031e0bbc179816f0a7a2dd45b58b6d168a2a7a5bac51b033233342da854f168b1d64ac14ab5914a2ad45dd8931864e0cac17782f302ce52444984ab5a3fa20548a0884701ae0ca419382ef05e6061c0c68b4502de124428d853d156a0b04ac183b905b92ad619395110eb21df44de87f70b9a07742a78ab50f8e337a5a2c09b23fa2054423880f221a05945a2864b274a32a49ba8c3e968b2d1417782ed16d62dd42da86a303ba2de41f88b878efa0efa5abcc05000e2f6445282ef05e62eec29b816f031e2c5c5ab4b7b854619145b0c28712052d5e8fe880f221a2d8c5a2c4b1015e0a8c6604b2d850e18f258bc4a72675229617788a5162e509c5dd4b17894e0bbc1798b5516f612c404d92350a6e05ec0b78b83031e0a1c050880f221a215c0578b87054650045d048a5914a2cb41018b16965b32a4b46889d257e0274594c037275d27e60c78122914b22944fc8ca9148712c4a6e49f996b22d5c5b58435094a537425784ad16ea4f9c5b648a585e20bb44528b550096085a425c0390962212a101c2591861001e5ec8c05000e10d404c82f105e6080c0378ba893bf12942368448904b029c0c2420381122ce421a809904060134907805118c612ac02682ed05e600e4a6e8825020a04ac9bd482589da32a2101cc6325ae52a45ca4007980a001c61f80891672080c5ca4007800e301461f882513f215140448a43168a277c6344a43811215140ed8a43094e10b42988b29222e4b448e092bf09b2227459684c1095e4cec63a4b2d894e16942dc85670ef631e2594c08925822cb43258b9f09562c7c5a88b270b720a1c8f34a4398e2277c5a54825987e20940448b39195216d471a953529ba205424191410a9e1d644fc866918e127e604c82f105e610dc0378d9c904b042c41281db1889209604486d5063a0bbc2da81db1652311c62992d10f6e0ac44078815175a221c8a0852323d6290c3ac876518ae305420a87a50d221fb42f787372d8217f461b4007980a001c193832b0ae6071c044809905e20bcc5dd8e17104a4b049a8843700de00dc01a48258a52064c2d784ad01120ac48d08b2d085e2d8434787910b12230c95f8837104a028413889f896c310bc31b864b16c22d2c40792869c2f4b4495f8e16a6a316bc0088b4ea58302245a780c51659001e60292c119525a9c44e88bb257e12b40449351000e2d2ca9a933516524df626c9694800f4afc28e947b000e595a9a8cc05258232a498bc4ad29b94bce15896b8a5af022459c52c181120bbc17994270a6e05bc0c78b950b5e00fc04e8815108e07640988b38a54300fcae5529d85e20bcc21b9316a4ff10dc17882f3008a4c5a93ec53d2ca119de0318676a4cf14f40b752658c4a11aa929c9f713e20e34502524b82a203fa91ac5371261485666086a7180947760208287014634fc407800f2212585a8d5c28726a143e612d866907760842804c4a729021e04334452184b619a410886350f020d5a085c6990216044c829410b8216148279cc80f2a69210e0378d970496095c80445f5908607621bed109051220e4b13431581960df4b7e410b82163ce418a85f528454026a1980b68beb4b2c037846d2b8a402402685e70d2e17d2804c591016d17d6849806f08da119c30095c50a1e10dc04c920f1b2e195c2048ecd089e11348ba84910f4217d42cf4cab80de029a18ad423021600e479c92cb1536172c18a85e720110c5604e85e71fea19cc40a91410d2e0c5465550098b9606244d04315886e01bc026809908da119c300920f1b2e0c5279cc1db20353b363f987ef0e5e1ea419c4d9d809600d269cc4d905c932ae84e95f521492f4e5e9951e97d711b48a74b35966a03525e9c5130dc25312085c69902152a6e54d908a8adf4cfc2b74bd18bb21822085c10b28452ea602780349687144c0928906821702246cd810b1d492cd637086548217044c829810b08da04c404493f0966331f43754adda13a16ac8524a9b8b56422218aca9b06460c5254dc06f1b2e1024a21872f269a1fc415683ed234128ee3558daa82171a6408545f597d61fc22f8c2f52c610e8e27a8a3a8217406c044810a86eb063c1b641978d3e3df2089c089018a3544062819708a60224089837507461a7c34c88fd1ef90e8e062819708a602241d188fd1ec10e8e34a8f5e86eb044c062819701ae0e8c1ba85e70516013454d8b42874703147ac4113818a044c2fa869f1ed10dd601c8057096a10bc8ee809f101e204c95f888710162274b608ba900f2130433a81110696200409b84cb0aea20b48c38502822703140cb842f08a619cc0448f430072012c0898f5f08f217cc2f88b0b15ba2224143887f27523fd41628b8f02ee3d6c2918ecc822703147a1819706ea179c0628f5b00722f4c5e881971fea012c12d821304020a1c08980a286eb03147a181db1ec2065c229867301123ce2097c4a51b590316062812f032e114c044837507461a6434f88fd1b890e8e02684b501124b2c34c83a31537129422884e909e2) (q (ReplayFast.packedGroup 6 0x4c241524c378dc6226261ac0a7037649f4036970324dd30ce0dd859e984f17149714c23a5062d625f8c4a729492f6603180bc978f08bc2edc5db0c150ec60c180cb0762509a086c4ed02192f0e022913504b24c0a57fc08900b12bce3819458950713d406597150a021b540238a8301f604f419c97092c112a0e27a80cb10b64f2c11184f3099e573a280c6cd0a011b5637486d509e529e6a6d8a8314ee0e3c53c4a8387320e4c5414aed97862bcc57687c715fd2bce3e287d715e52f0e3ea87d30f7e2bba5e0c04b060a085a08dc119023602da5ddcbbb2176169c8494bbb8b5216b48444ba1a186422c2d990b296e319342ef4ab596e23fec7fa8d73007a2ad47088ba1175b01647c54ba9ae6220725d0cba1174b1acc7fe4ba189624e7414a91f9103a207c95f880b013e0b34aba4b719fea35cc34f8fff007a2ad470884b10d563ff402988b7015a2dc47fa8d73087a184423f869f1ffe00f455a8e1109621aac7fe864b00a622dc05682950d1e440c60e8c19094e3fdc9ba8b9104da27d25cbc6b91ff52ad655a8d731fea588c7f481db1ffa4bcc2f78ea92d812ad67fa8d73008210f47c580bb156a3fa4037975d0d723fecafb92bf113a192c2fe868b273a0acc15a8c1b183e4eac5c98ff72d4e3fe43d5850f0e5b14243964ab58cae3e2c339954f1fda2ad25cac6bb20012e0ea908ffa96e30a8c5b6d33b1ffd1c3e80086b50e1d2dae29891c496b310d4251950a96ab45441f480b69083011c4208092969f013c1094b47808e084c1a99709224a5cb259fc4a7164f1deca8849bf89aa048406a492380a65a2a42cc9bf059626ea41ec28301411b8e41e885925310db6249849107c20f6c3ab4037800e0b8c02f803706d90dd62378cf486db0b8c34c86ab18a62ca46794037800e0b8c02f803705c61abc3558c57165233ea01bc00705c6017c01b8b5916521aac5b84037800e0b8c02f837506da00dc44e8b29175a2d8c4918c452d4e311a01bc2e3257e595c01b86e286db0b8c003805f06ea0a2c25894d9103a2274ad385a5250e205c40787fb22122d1c05580af06da002402982952cba2c5459f83c1164d2d1e374832b031e06745a387a5264616842fe923c968f311c594c04f0dc7096cb93437586ea2274a6c82e286eb001c20f82e300be195c3718329064e0c74178832b05da569c35585a51896013c145837519a25a9c67187a524b22ca4050817d0406083c4098b97168e08e4405803f2ae90dd6171828b000e0bb4179959f16c60f045cb8bc1184e4ba49e88817101e338c3fd910906ea48da15cc2b922a12c96037846685c722941718c3e963b1b5437482ed05e613cc0834b05800a44b24e2c295078b12c48fc42e399722db402083c5138a4dd45928b4f013e001c0e782e305e20bb4101821700962c7458295d516a92d3e17882ed042e012c1438b82964b32e45b689c526ea0f1400382f105da085c5e7804b17062e841438041095e10b404f957d23ce203c561c547275927165b682ed0bca32e45b683c5138a309c61184a726761a7c61a49c5938a229465c8b6d050e0f145a78041000e1b5418e82f1013e204c4058ac319a21a7c66c8b2b179e08e4aba8b6a95870f14020800705de2d8c561805917820dac9c589f5052a545423c4ac38082027c34f8813000e2d8c253880b2afa136436a831d05e20bbc1768b2b26762c9411c8ba1178e01f41b580db15852d3e1948327063a0cac5a38b3f094e1a7c99d8b4e938b080c5b643c5972a001c594817d05de0bb420983bf0eb20f144e28ba519be1ad46684ba58082027495f889d102a45049ba882b0b662e925cac2ed0bc9248e29e82ef05e6248a5b6cb6d1672301435d8cb9000e0a0c915957d102613644058b2517e230cc6644b2580962e1c5928d46956b55f4020922b1026220422086fd1016203c4438ab4970f0bc4176804b04292de6141863c96eb026417882f3086e58ea5b6c047275d2d8e0ba923496af192c253950a96a305046a34b45811202ea594c2ef05da104c1de49c585de0bb45c349ad8c32188c4e24931894a11b42264923835205ba1e2c2ef05da1e140c083c49097169cb5d4677813219da003c007109626b44988bd9000e1aec35386b9165233fc67d864b244631e42558b1f19be4de44914b29968a2ca400382c324292d1600386a71982001c35c89ad0c962d1425684ab0d1e1e94671922318d12d1649192bf113a2f64a578b44969702140408034968b192c49192bf113a26b45ec84c10b5e49746664923924602824d6c329000e0b0c19382b9135a32a4594c9310c962c7a4d6c923135a2ca49ac889c935b001c35c86bb05860ca419382b70132248c2558cc9135a31ac21b806f241e2294625804b2d5926b619483270572192c6318329064e1ba419589ac965352bc5ec4acd894a199a55ac6872e9e5b024d7c0532c0924c64988c1a935b17f4a3b8acc9263001c5ec892305860c9c18e84212555248e1418006914b013c9d7484b8d6632e2422c2cb139d05564f689f3072a2822003cc05000e2f644228b6310962294050893109620644407910d01560144193832b02aa070c02389251246483a498c8a50322559459c484b90960a2c1018b4a9097212c96848a59776080c49889ad101e4434452828b16720bde01c82f6914b2d2c029956527e6063c45249ada3fa) (ReplayFast.packedGroup 6 0x7612c93df003a0d54176840721fe28a200ec5412cfe0d54176801d04b2092c17381f3080e079c0f6841f21fe2a04692979b0f6a25e438f86cd0c3a184423f8a8b2d2a1e1a173c01d04b24f7a0a4c61d12d9007656082e7003a012c0a442e78426081c56094512b820cc4173545185da102438e8aba96030d54176830b029e1b348858afb840e23ca545ca2d0b4229145348a8b072e3fe257cc30b0da60352560cabb080e1c74447823305b52afe01582129427050423f497b92f22bec30c8af892f3184c509416d82da059a23dc435086e184423d89790c2625ea4b6c96d0c3e260255dc9ad15822afc5804ab986aa0bb421b93f928352a9e34c90da8f1f1bdc32e868127051b5e36b878f0c362be23c7cab90daf184c30f8aba8a830d541ed92770d9e0bb42a084210dae327c3c78b2a8a83079c0f6945107b6150496991768a83125c2a04a45948a515c5538583155d515e2be857b155129165238a450af22922a29c06d055202f2668ce111fd233446b9545186aa0f6c18586cf24ed22be1a688aea8930a341498fd082930d5447981488f1f081c3c75447915a3f72a0dc0f92d5508a6114941a821f204c405880f221a00e408754458a3a169c45e54438cb62a7a2a0c4910a8144be25d912ea21f443c9f954358cea57c2a15c9732a1d4f0601e93c12455042602d84b702112ad694092d08237018c05c808f01222d5408d96468ebb1d74a9a92d1156a4cde7ee84731ae51d7632b85b5101e204c8848881266e30743ae8d73007250ac7ee8ea92be61384aea8e10a85750ac25784ab09623ffc7f489091c2150ae2da8f3b0b6640042d38ff90a8a307c60d86570b4a1a643598fff1f161e94488949f083e1fbc92c8fe91c221d1c95b475d8b6a3cec40a9141101e195c2d38ff90a464f2470884b10eba154426c942b1fba50b60248473089d50ae2da8f3b18d7017c3598f8a956b16d405092d123fa0a4404bcf3b1ae63a2404b8f8a8ebb3ff429186ab0d32196c400842f1ff63ffc2d38ff91fd254842298ab51ae63f74968846d101e58448868e110a4631ac02980ab031e3fa42a285fd1e764c8c80085b30eba47aa635d109221a12c4635542990ae56ac2bd84c0994b12ac95b8ca4a84b11d404a5423934e50644d1541b844a00d2a0cc6f10c3a1c92288d44f167a1444269816e87af19fc3df83d70e4a46b43cd54118e9a1ec2a02cbf128031364ab753e7885a2c8215fc227057d44f604c913c9e1f16d4a5094ae9cdb1ea41f4859e9bcf39b47678f0f1bcd4f9621b843508f51b7e37286df0a853b4e7fe836b1da51b4637286d109e52afe30d8abea377189c8dd49158ce643da473c8e712294c0e800836b1e4d15068bb927701961504981423f807a08fa629c4b118a65a322bbd56f27b64afc2bb889d19214f8e01c932f0ae14f860268930802316bc0208010a7b343c479c519f8326467ca9a5107a3a2441cad248c9a39e2324b6b52a78f1628925acd27316b14716afc849b12854606060804323024bf22bbc80f110e44348e2857690f30ad405e47698fa20e441ff88790ed12a06176835306711d765408ffd0eba3fda540c75f254d29de53b8393073e2a3253bca77072e2a02572c3ff235251aa1cec38f073a0e645724f8f8d661a647c753cbab6252d49f94cd1a5a2203c66884ff0956203c95f910d113a311c42b84c11ffe063c2d2857b278b3fe48fa8942a4171acc35c920b1ff94f0e024846f00d2024a7c6c2871f1931e62538c78818b073c062528d84964a32246c24f091943b635990eca76f1accb8653ad839e5c1247ac5b511e93dee6cb8f7aa753032ca2d4b51808a2d429bdc53928354d4633b9544a69306ccbda531380ca5c4a988c7031ab94c261a6967482430484a144c9585c632528d2c4b723494c1e0be96caa607026ca1240df8076037a402d72710094b8e71a94eea5af012ca4552c1850a4c42433c64510ce2c2a245c80b1102122a8ced19d2a6945c60248261089e0844b3f8778a25f51d4897880f2a11455e0d2890683d314dc02684ed246645c40f49156a56f016c3d281098d1e1a2c14a85ef02114aae3d2930726414a662598529013a4874407857b2ef94a0e25d910d100200349f952678172549453e523580d2525290ac42f2e810fbe3d7840707dd3e3614582831f19482e9e78ffaa3af018c90593c6a38b203c4098887110215c43098440a38311bc03482610ef245a698995faa22f01a46334c53913a314c44d4f758f4e1fba5b8c2090c062dc2488c46d12213aa60ed80ba9b3b4b2405c94e09a8f482400b893099ff13644ef4cfb92e60ada67ac68b12e64ada679c6e50da213da673c0390516475a067c28b2f1101c603880cf08ca04948b44ce3aae64cfa66fc1f703f60d6c0a74cd98cba2762668c8872b551b5628086d52e1133361ee83e903f92bc6145902e8f9b1f343df87c70f7a2bc2664cf951f76138473e46e986561ba42894ad38f7e1f1c5694cc180a601ec087c10f27b932e6342823317a10c562a083148bab17549a44ca9a33e47f21d8c3b12d7d31e63bd93c481b300ec06c4c7585624baa638c291052e5d42635c1912abd31a6266846498c74d04a9847b397e21eca62bc53d01365722629c837221a1d0a625d4c32a3d3116020842d0a463112623c81d11122ed2622c801101e0272152c80f221a)))) (q (q (ReplayFast.packedGroup 6 0x26622afc55f2d5121963ec950e8b071bcc2c188650e211cce1ae87328df7012c1ab439b87d25c5a17cc6fb07360be2543c7032d6929d61dd919a94e71f741db842286af1c141ab413982c60e02093c1272b21036e08884c501b614148cb8138848b1bfca78824494df0ecc951466da82246c4336425582020414182818880cf095403380652f2d0956047809104aa442a530c41f184d26ce3c38901187d1e1e3c3896292d3191425a889892cf187450a478798fa1e1c60249659286203a4b1c2e318f925861018c04920330144808b291961257e0d291fe92bb0bbc179853d2bb1256e28e89598b4e22fa4aac7a524b1240663e86ab05c5225e40584d92edd1c8602987208db301bc36c486785c631723e7c5c3036248ea3c7c42f096a219a3c3c05f000d1d9e01c97e08e7f0e340e44729a20a566a33bcb450cee30ea390d10d2b351be6904801708da124c226410f80a612c404f82f7021e4e4236dcf3117763cba2dfc3e10f6915063a7913888f71b6c27b42e7808e11ea042c03f010902061ef83dd17b10076040801d076a266a112c71d10aa2aec66a408781763e72040c01d06aa020400e85bf080a079c0f98541076a0edc045808715820b9c112888e8b7f00741aa95888a8300741aa84172b1114ce29b853301a911ee1268ac0844b5e6c112433589764cf2114c0472c3a0242112c7190e3e26cc67589a713421f2c4d440f9936a531c2cf4085a3fa4f540734081860a053a00ec01d06aa0204196842103e6079c0f68085044a03e4126814e81f359fc06b80f901d60cd40ab82292b7e257c4aa896712c6258437c8549022a568a19ac24f129108960408085045608941aa801d065a10840f681e703e6108c19a85412cfe46bc3ee87e7049a08340758157157208a43e0847b0e51054621a9110810b0d5400e8081065a10840f6967f133a0d5400e8081065a10840f681f32cfe1c843ac856b02a2021421187bb039e150437c89a1134e152439188f91202225c46585bf132e1cfc3b386b31f751c860a88085003a02042a087208e5325644af896912c6259437983d28e430d54196842103ce108c0f681f32cfe26a43ee89a114e629820a8c08506aa0074040832d084610840f6821b066a1504b3f870523be1f9c185820702a21c843c382311352264c4d589a30f1e2692390c32d0042476c8c14151840e0cd411a891d0f0d0216308894906aa0074040832d084207b45de408182a218444a481510f9e1ca4390801d177a18448b680850102022c105895b12ba00d24b6caa30de62aaa0a8c35502a21c24537896d0f9e1ca4b3f8a73933a1bcc4d34a6f8fce1cd24bcc67f2a5525b600e815114e629bc3e7872912da0f7c173854113422e844bc899694e707cc3f4842694df1f3c39489a694c3265c5d089a712f30f4c4d548e7894a4b9a3e0c5731daa29120a8c7cf0e522be4173801d0a8229cc53a8a6f0f8205440f984270cd21eec5438f8d14da19fc8f7865d11ce1af20a8d67f14c229bc2b58151150e15244bc8edc950f2a341368a6a8f831f3c394801d14ea0a0454343d38f820f4a543c7cf0e52264253acf8b13220a143348ffc94e71f3c3948af90a822a24539826d14c929be5378a75072e295a37cc6f30df22ac20a8ca8702a22ab25dec9a3134e18844c747cf92da0f7c2a083550f9e126c5de47cf92da0f7c2a083550f9e12445decbbd02d51f3e1aa87cf177b07b4b374bbb8b56169c7954ba1934226342be89aa87a71c8c8d683d28f9f15044b683df02ce0d54b43830b0e0a034c8d7953105ce0074333814d03e6102c3e790010dce2914a24899096034eb47b24a1d84121baa3c3c30901d603e4176941b2f8a125c24c95bf0f0d26de3598ff4936b12442cf49b3936a28744db8579136528762bd857d143925b61aa801d0842223c0f381ed03e60b9c4b64af985ce00741aa83dd0842223c0f981e703da25b2514c0b7056d26b6143938a84630f74118888e8e430d540758af8866f26840b6cbbb174105461cb8a62810701ccbad401d82ae4f7c3908b0101f226b40b68a29003a0b0c2a0967f06aa0bb40418151177a0f7419b4bbd9582223c8f68bbd2f26307a0a8c25b0116082c9f2941a8107020cb0e8151080e32d29efcb01061203e4514835505da4f7c38c89490c561cd45608408a7bf26b44d34cb584b632d464f51ed9582223c1438c1e96030d540a68407160126b60b6872983da59b20b6c54106aa1ca407580f52d0e079c4d6816c8e530d54394814ca1fb022457f8e228e530d5418586cd0a820bb420381e703da327c94f81668ad3123c24b8568866f263c4ce8993134e087419b834d0de61ca26a6c1131a993f9e1b58ae6819f12f431c80ce9e7b27dc13689d6954b01647f04a859322265c1cb89a894c3298454283971549160e2c195de9da3094c31a4a2994520c2487e899a9583081c10949b5944e286c2c189b495171c6438d87ea945347b44cd49fd93fa3f9c7fe49fd8ec21d7c81c47cf93fa1f3c3de8aae93fb2ac43e98aac93d33b4479e897986d625e24d6c08902a125e61438a5a803b18444a4801c82db0f7c0b6496d8e3e5e6c5228cac8f0f135c3ab86ea85cf1c6c1f0888e803b0b9c00e82da85cf0b9c00e878713590b9e00e82e715761e1e1ee871d0466223a173c54113fa0b9c4ee416d82da070a173c26d13d1) (q (ReplayFast.packedGroup 6 0x63c05e805108b2528cb534097918a025a754c64b094e55dc92a828f22793a263be83052c193846113839a9b1b3dec23e4d47860a5eb45e04a1d8ee61e0cb4a84e9143a2f02668c5c72cb533062519362996b5a74adb45df851e5192231c71f0e3a118a233c05f1ff91126251844909d6126c14785fb0bbe009423341f983f202aa652c6032ead31ae0278535172656dc60fc28f09ca49cca8f43b1809a128c27683b091a70a544694c1b8ed61dd492a4c198e120c2a5cbc0c10a4613849af887d1106442441491412a852336196831f04d5165e2cb93308d03088434088cc970712c405594b52d192c1629e8168914300f402b807b0c365b02401c5a70a3a573204bc8a12d4d02567fa815b1ae602244018ffb012e3f7499b8b051ffe54847f480951969019e133914500cd2c167fa815b1ae602244018ffb012e3f749e78ffd1c221ca631c84b105160a8c481800500021ca4a3740979fea056c6b98089012d122e9a1881f0072014c24540979006016204acff502b635cc04b8b051c222e0c7c588031ff6099c2da8e351fba4cdc9e78ffd012a4a1c095880f102a4434423911903be0a54a2e4b8382b635cc5c18fe91c6a482c7ee4b8382b635cc3538fff0d722e0a582cff502b635cc0448f8b160a2e5a5d2c89d257e20f2582cff502b635cc0448f8b012e2c147ee93cf17492c160ad8d731c6a306a04bcf3b1fea056c6b98b05012e3064708806327923fe4a228e89183b05049924c198c22056c6b98c191fd23074bef8f8a983b056c6b986111832306e7f495210d4e3ffa04bcb051fea056c6b98fdd279e025c7fe4b059fea3fec582815b1ae63fec044875c812f3cec7fa8c6b1e76056c6b98c1f18363f7499b804900ce025c70880892a4a3e3a04bc15b266e35cc04b8e8923fa203c95f8c1d222e3fa260ec89d110e443442b818f188e56acad396a71ffe13fc2d293c4812f056c06b86b3012d306660c8aff1f153066161954f11512eb6034847101252c163ae88039c22200c7f4805b0d3e3ffc5d68f3b27963fe43558ffd0c963292401ce1110063f745828f3b175b056c6b98c1f1836495c34f8ffe960b317c5828ff69007056c1ba8d7282b7056c7fd88031fba1a7c7ff86ab29812c1635a86ab0d3e40047fe8b3f1ffd19d6a61936682b7200c7ee815b00ea19d458282c32d2e453a582c07519a2056c7c58c1f18361acc3538ffd27563ffa33ac15b10062fac7ee415b90063f7433a84b1095e12ac7088fff1fd201bc9048ffb02b61d7635c8f8a82b719d42558fe9095e3ffc2588e11095a3fe42418ff710063f74a4f82b11e76468496885b5031e06ec4078815248e3b940c49109108e480c0ad921d03b2136405f8e890256484a33acff710063f74a6e8f3b16da16942d990010cea2c147c58c191dca4b44407875d22123a240c591cf031e2eb260cd4dd1e76254c7fc8b6d0b66400401c8675183a3064a6892e522ae3a247ff8e1123fa1a7c152467580ea19d46684bad883e07ea582c6b30d4e1ae47fe8fff1a8e3fea3aec8131016203c88689531ff2537479d8039183a306406b8b051c2206c44838675a9ba3cec4a98ff903622db42d286750eba16725b6c0392b951d767f4803909fe4cbca9b46759fd2015c217807519a2254c7fc80390a3614f477292d1101e204c95f8ff3110e2004405889d1ff654dcaf8868700f21304660875d022219d410f94fc92a700e452096a690072eb47088d8d12a63cec5b68ff71e62200c9ba806f1dca3a249c681a502e24e04a1e968696db2eb47088d8d0cd21dec80084a70d462db26c6cea91ff9254e0e78bad1c22026403a91ad1b1a3a240a5880d0262254c7fb956f230613648cb51ad839e2eb470880992ade4b4426c92bf113a4b8cad88fe91ff210dc0379197014e06228cbcbf116ae40043518ffe9b1b307c60d8d8d1fee129c8c1853127d254d4ab792bf09b24b8c7f4937b2901460e7fc8df197de56c26c6cbad1c22200ca6e8ee5095a48b47fc4bad9b1a014c25880a5007a47f4a10880f10264434056848b05922eb26c6d1971dca36340c895649b1b307460c803d1d12460c7fb8f3b02fe363440f8df11609363601e880b11024f74aba95f3025608e46c651979d12460c7fb9233031e55928c1c03d183a30644018c5f26ea3b9479d8e8929a23fe4b53889b113e44344058b04900700f460e8c1910063844a5b92d126ea575266ac053096200f4b4848039e6210f40378cd51ffa02ec96488029e6310f403a8cd119aa511c05d4ceba70206940b892f499ab3f7460e8c1925a24f6c4078813257e55bc4058881113a5a9c7fc83d51fd233547c586a71ffe192c35c8ffb0bfa1a2c3d28b9499ab306460e8fdd27b64b44407956f1026202c44092bf113a0f5466a8fe887ab5a9c44383d499ab5a9c7fc806f2bd24b2479d8fff095e52ba660c05709564b44a6e880f257e3cec443889d0d761a9c22c96a720023ffc2f7974d1ff132d68a78ff6996314242354c5d89364fa4a1c4c3f96aa071a11fc053047d3016039860508cd2eee35393832d812e8638384cf09ed045e08b814c810b04ac0424b2988e6453a582c4b119812be61418b052bed2ae602085232a812ac623f95c4955b1dcc3754aa388fa283a455c2b1091a096c964926f05be005c01288aa951b454403582db2906327a544c98f05a2) (ReplayFast.packedGroup 6 0x198a0a8c499091e199c1c8822702a210d418796db01763e7482686a720450c3e1c8894f044e10ec21b894513a60c3a2a4c499091e199c64a839102a215241ee86ee861f1bdc3399111093200cc00f802700621a2c4a387e10fc6184c87a894b127e4e0c44a830f11f21c42377c2270932009c51492792aee38422a4c54904c22e5a2a4c0270932123c3338c950722152438c8e11016e089c0a882b7267a0aea2a4c499091e199c64a894f22220e441138151004e1fb438d83eb1c2228a21e6c6130c3226021c8c49907221a3c2c9894f12a224b44a391ef1226236ca32439187220f84a1e87a90a921f7c4a783cd126d152638d8391064e10ec21c83e1287a1e8c37587a7129e15244964391929e44441c887e10ddd4d2e14c82a31c011bbe88887bb125a252c377934b0b26251c30c872311ee235ca32d60712894d2e24c843b086e43de346822b13a7182c33ec6291271164e21d843728c90e464a7911102a21264019801f004e00c449b892d05960e442c983cd23761f7c3468947127e19f47dc85af1fa50f3649682cb079a44443dd8499087610dc4a586ef0692274c346822b0c16184431487252afe43da4e9c349269624cc3b489448b27054421a893705962fd4888859312710e460a88435125a24dc1658bf5129e444438d843b08720e443d287a10dd615242e28f2c8a9324dc165911102a2125c2478033003e009c01887f3127e46ec38189470ace24ec33e85491f990e46496893705960f34888802702a2126424b848f0066007c01889d329de1fcc49f91bb0d1a251c9a5867d12663ee47e983910b4e3e2c6688fcca9df44443dd87df12961bbc1a4965493a7054479645938e3610d40138031086e11d423b94ef13a6022c2c9858f025153be21a84370fe618ac23a54db86460ccc1355309868656e4b354249887210dc092851883ab00cc00f8027006224dc49f81d512350546124815104ce2e5a87bc61122221eec21d8437128a18b432e860f0ce61af20a8c15104b2092239ec25902a109261618927129e0924123c94b2612188c47b91d30e7a091c03a8b968e7b44443dd843b086e0c5c10e821f29b624b44a3895121ee19cc39e424985860924a73cb970c22249c00f802700ea02443128945128e1bdc32e94e0a9c70f2c3b454e1a9ce090aa6dc43b086e087410f892d21f6251a123c34d048d23fe39586ea848f091c47f93088a4328c4290548b893653e2195c32b29151b0632786c0a9a70a04bd84cd183023342539c3e114e525a62178968844b1c6411245418e361502946c041088101b6036928c891b0acc246407380e65902a67c0951f151cce38087328b2f134c2cb54c787c25e425fac78717e944463ac9110a34b00e48d24b4785da2d1a94acbe125290a9601c82a49d9b338476654c1807a575295bc4b7256d493e01f924e90a34424b1b437d90a20df2586c06d1619522e19197daa2e310b4a674b6b88e645c25b1c5c116d500ee01d96c68217073c085483b96c620ea5e5c719179534fe1438d3ea4af080c92b40b596c602d28ddc43b086e46ea888d483291624e48b29110a96f0674767543d926e50f44a754b58ffa04daa1ec7d129054b86019801f042d4526a1e843515e224aa888c033003e4b827f1c3b7229125ae24c852f87ba14ba438c28b1fc505260a4896a849310d400f8027086e2efc888424384920c3c12145eb90e217aa9d3d3a705460a646fe4c3b85c630ea99ec499087610dc99e52558e361d1492a42f9867a0be2a52c2831f21528682482a31c45525601c922b257e4692a48c36b1dd552363e38950a917252c3e4894ea907520ca1e90cca90710d481981db290552260cc93eca9073f14148892aa8eb0a0ca3a547d896e17b2a3dc36b02b146b61ac91aca8eb4dbc88a546ba6ea3dda5dad10d110e2ed2a32c22b0c1d51864a3867b12a125ae4b58623130151761c690009287250c44d4617a8424f8c30b93da8aef01042bb9534a8b71bf411d8887177550f624c848f0cd52e5e21a843708ee24e2021c043172d4c76020828d263a027a9d6c00f00164424886943c95374eb454d48dd80d22372a2cd10d05465612a2bc1730f29514627a84d6a893159c07e856ca88f040cbdb80fea87b064448c541586420c2c3cc53e983465bb29f2c6b927bf1ad47e253d58d6a40f2399c7e70e654f16bca901aa71740fc810904b27163a4a9d3cf9f052e389a9c6d001051a3f129c5c5ad25414e0670380591c4526e64dc82c913914cf6196860b12e54cde305860d0bb24cc63d7868ea65f0abc92e52c189761474960510fa21e47f298cc46d26314bd621688989c230d7c70852a38ac64cb28d4c3df03c61082882c349283246a4882478d8e961e3292cc355041d484eb958248986714f4619520b9f7e39240448daaa3db3f048e7ce4b011236b23e5c35b07ba0e6c19c811d0b451c4637787cb0e2146b61ee82d5085135e60928d78a32f4e9c2c44a6f82c60f9453751838c3a0722882c3cd07fd10061a4840123525062014d3f908d50066014801901fd3e3ea0a80bc827704ec00e4f3b8e3a08cc19c4f318d1608cc3474ee5978e182c21d803498e302bcb24858894b3192c34548c5903655d2360c76b0ccd17b6148829718e218fc002800104f24414b0245eb8bd61b042f64395872a296204bc5a70a3a12b415880970b12))) (q (ReplayFast.packedGroup 6 0x543a2bec5210c320b0c7aa86110afa504c3408f6b051600e402b842f068a48ac38a880f257e0ba48d28df28d0322ac30c457d8c3214847aa80750afa3db42c186990c220b0c5f48be71bee525414386a31ffa32847c245838b0630ba2bec6190afa3db22a4c5a7254114867aa85210a923fcc7a545498a4218647aa80570a92076c0618f7d0afa3fb435a86811f0a0ac41438ffd054e08e490f8809100e21fc443928d0c265b022a4c5210c323d542a481130da31a7c02c454980ae152436885ef25e6016430d8613243e4a3c94646d1a31a5b022a4cff31efd14867a285210a911b0ea198f8e8a9333b430c45218c2218647aa85490d861864253933b0cd228c42f282f50eb200e403a8f41126a3b3c58885208a9318442a48f6d0d87044c02c45498c220164230c5e50cd2096c2a482b108c11afe1588a8c8d032d7c7c1452188ee148230cc6191e5919f629894de8c331acc7b58f2d0c32129c99d86bb0d4e325c7c346198c323cb4331c6b31ed518667968619282619863538f6c8c333cb47aa86570cc618647aa84ab0cfa5a9c2608f450cc2203c05946618d763d5444386612d8119f601c8057113a227c95f880b00f60b34915466380ae3d1c79780b305063fb433e46199eaa195c30c86111e5a015c33180b3050619f69e0880f2722516cabe467b84762eea331c6a71e9d19862f7862ba41a51e47b746198c321ae434f8f348c333dfc3538f328c0f192c04c92bc8b271dac9b44583894a2534934457d82263d522bcc0891a9a356a2b4c13d0039152632585e50562096c34782d90e8a179c3ee919a89e7084c10882090e161baa175c01f0196013401a42e985d20bac3fa44999b02125e0448e1c891f126c9b3443b833a12ec9f6443982b635ca21bc64d274a1b4221ac5232439039e7808ea51c72474484540e181ce000c07043ff80b612dca04800327dd0f5e19f861f29e508d63ea9104845f007c117823500690f4e00f83eb19190f361968c050f710eb69ad913e868f105c3f94345ad822fb49154317a74e446217cc3450ed10afe7b590bf0332392a124c4ab1922528c22c4247a16e3eec359908883ab089c346415186464a120a4cf6b02623ada019c3250662108a018c39311d1009e1c78f8a803f007ca41814902a224dc01387d512961c0492a831d2ca5009e00f94830292523449b401f803e05240a88499087610e43dd87e50fb60afc01385ef0d1607541a4803305da1c2401883cd12a251841e7824707fe0924375874b05f10926609930b19ed091e43991d310ee23ec15f83cf03aa0d2401387bb0e4a1afc33d87968067007c0a887db12a20afc1a3892f057e0f3c0ea8349004e1eec30c803315c9075600f81510fca252a013c01f02a21f94013894a805b1c243754027804e00b44a34033873224aa016c02d057e1eec497894512560e648c14031868e0afa016c01f02a21f6c15f871d0e1210ec21c82ed0dd61d2c1d6873b0f7610dc01688f723a625444bc8797122a24b2016c1510e3a1c2421d843905da1bac3b682bf06921eec21a87250de6216c49d4027803e05443ed8611005a251a00fc149126e0c5c0a88033003e009c018893f0492520c3bd831702a224842b1893b087610e4a4187770eda0754497833d048e0e3449982ef14de462c375892512a21c7c38c893d0b06252a123c151062e1db43bb877f086a091c60a8ffd136e1e1a0eac151062e1db43bb877f029210ec21c82ed0dd60c9460c83d303aa0f5c2b181ff17b90f5e2b4817f17b90f4e24b848f23e646ca1a6c7450e024d1218bc149062e0b8412d873c862f052449b8149069a520c6708151087610d421c834717ea1dbc60d92e10e121e3418b43cb86d63b621d6c3cf079625c21a6c24912810d1e167892a862f3e2c17cc92b071e24ca15fc149126d09260a487d7126d091e0198031003e009c49f8151092e10ec21c92550dd6254491282471ff105264908151029210d421c893b0e0e158c279402d887610dc0168606829309240a8843b0066007c21c802700620afca4182f90e361d140a4893f062e1f4c3758701129505260a882f9220224948b7893d022a0f8415f950f0ae61d1438d8249047210ec21c83170dd61c040a488af12950c5e8a485490f0d0be615f948302a225443df967112950afe12481510066007c01380310fba1fa43f38951127e252c311834d0de6091c1eb83d3125a24cc1ee83ac848f091c1a3424982a200cc00f80270062249c12494c70b2625444a3946105f21eec3f487e7127e252c37986190e4623dc46b91d3128a164c4a38151298e254401386812a5224b418b82d507ba0afc3cd8247016d0be60a894830f7e252c8c7862b127109264938499049200b433e868a849325ac124835902a2126421d8027086e1f74a878429299a46e487b4249893210ec21b82d521ed091e2b98579049224f20a8c24705f225242be815129ce253a123c2470afb05444938549859a24aa123c151124e091c4a743918dea4c221a3c57d124900b624c801f005a009c01884371e623b9434542f98d8605460a8894f0cc224aa0a8c94f22220e4424c848f087610dc3338c950a92054417c91bb21f61fb2187c7190e361fb217cd1110f7610ec21c891b126e25144a383470dee43d446a889511821ffc47c890b05f25064497894b0e0a1c64375892b0e76) (q (ReplayFast.packedGroup 6 0x43728b7c75912b5452629e8d00a27b1abc158938921761a443d28b00a26302246d351278586448e03a91ec8af712ac8f2809f101e221cad5910d10ae15ec95f8c47218e198c85e51218d464392133c6af2191019e16189b304ce012431980669fb31a8c2d690429cb70ac437793889bd310bc7ec467ba22a204c405880f110e55f447886fd0d6619ec34344558b4a12ac7298e6326be169c6ed8e5b2d9e1e946f484550d15444673090db2792169c87244558bde116422a800909fe55740c785a0a20b39349e490f7a172169c86050238aea20027ecc801110e50d257cc76b0fd9214e95f885315f12ce638584f68bf302646d58da716721aec6d886b31b5a192c2528acd0eb21df43ba85f912b636a2624c93318913e160c984349f034784b534f7d836252aa7bbc3672a7111762f7845d0b453d9698a925c9eab12448fb4f4785924daa797c89d113e4afc405922b059a487a75dd6a70b4e226c8f2910d058e02b2738ce71223d39de35d8e4e9ce337b423e4e118d7237f26fdc0d302dd37de86692e5217d37ce6c192e51b1537b629a8b93183e11426abc531244a308a043c0871c11255653789549a9b1aac7e04cf78d561a7c7ec4cbf8b6a017264ad74d1d751e1e3c396a6991b394c0448db4905b044409b882d11ae461ca7d4c1bac3a2efa60ad4b91d912fd63b48fc497e7389c714867d1c412fb60c8947a97d31aec6e64be78d5640ba5eec6b91f2d2f6e35c8fba97931ae47e54bbbaf4a55aa2fcca6f0e221e242fc94769773195c05d86b31c0509a69e3826917c12e5e68380bb1abd2d5e05d8e0296975b84b534b478a761282588cef329a2410a572c6991d711c6e3538fc4899f1c6c06597792206462c17284cf1a012a361f6948e8c930b34664443f8c9210fa4a1c1231a02440a118c9432991019601280650462083a537c53b0ca61282520c3dd15820b0250ec6992171274e0dd853d24fa583ca0649b7811236e24c0c6a71ac525e677986a71dad25c63538f9692d7026447d8b4492d302ec7254951ab2e3ff24a7c0bb1cbd252e70e81131f29251e2dc90ce928b16bc8604927924e3f141fd8f8a928338749e78e48927b16e42d790ea92770adc348493985621bba38bc7150e2e115249bc1bb1b05098e26c8262926755e4912492f8036524a2eac4d90ba91c464578710925b0024b0b492ba0524f3c85a492787ee4ae2469c6a721711c46abb9139094117563ac8f0e887f110421f86fd09b61752337cdb90d4e35922edd61d16d5017602e8f548a43012412c85da80bb148402e8f690cde504c38847ff850e0282388c6ab1ed519be7b4869f1ed9176e251969509ca530c337877109e514862ed852100ba1c4423982670c664f3c044914f23ee57ec31a849309b21c0c7b588d31be612ac7b28e71109600fc145863f1ece1abc48182950ffd234e5c9800709d21bac6f994d9103a1abc88c88d31edd1ffe92e8f6e8cc712ac04f91e5101e16948e2457984ce0124109452180ba198c2ed85210af21ffc6f987291ed9198e2ed85210af234146ad86630e523562331c5db0b0601722efca1d0cdd176e79685db0e2201749e78662803f007c2ef455f803e157a492c01f263d248600f8c8c824f007c093491b803e2d2a48ac01f2835244e00f913c9217007c5a348fb803e2d5a47bc01f29090c4600f831091b7007c5dc48d5803e483a457c01f2a5d225600f950a845b007c1164877803e4b5a439c01f280d201e00f91308943007c2504035803e00d23ffd3cf1ed5045e00f804908e6098433096d92bf6448c01095bb01f60d5408b47f58f4a172a330c47318cd017602e866103b63d12330c05d1e8a0a2c3558657017622a43598dea8757584c23a912281670d5c317405d8a4202cc02e87ff1e99017602e8f44812f14f41d58b0480bb017451880b300ba025c57f883f0d6a5794a358e768c5723d47bb40978a421fd404b85771a09025e3258b1f1aa6010497982b10bde1a3c3c880971aaa2e7c5e48a41192102ce7b5805d146202cc7a245db8d723da2059c66109563d94796828301661aec8f3880f1ede16942d388870efa560c7b3862b285e4c8202ecf450a4201742ed87ff9ab2191e5a280c28bb7191c57f861104b202242bb93db27ae37b4309828705ce23cc2ed8ab68c8f1fd43258647094e19aa3fac5210af21b446ad46478a4215dc682857905621184334864b0d1e32fc6ab8479069a2b6a02ecf6b0cc2191c02e47e3852a26b2323cf2d0c96001c14186b90d7622a49b38dfb1f022fcc9d5405d9e5a02cc95f889d101e221c92382832afa010425591e50d7601842178f652d4e151c5ed862b113217bc324864708b2115402e91268fc31a9c79647df8cd24a7c3dcd4eb28d91e8e12c80470bca4e842b4930e8f370964044930b05b60b9c89047978d46325c7e2478d8ba21672371c6e325e9003e14b800e82c31dec7e2400f86d614a40ce93cd103a20dc429800f02c11e1e878889a8ed3192c95b400f801e09da39ed31b25dd0e1e3aa83868e7714742d3854e8e4b121cb8746618cc23cb2391c69f1e651c462908d508e0b50ac52c46f78c8a148c1b586f58dc625a2379c76d28da1394017927324021baa377c71d2fa915f632592f32aee17e430345218afa14843558f688a433d5403a85210afa3fcc6898f7c8d03500c2d146198fba) (ReplayFast.packedGroup 6 0x15dc2ac8611046224aa2acc05b08a6495c02e93cb046240d481b876927a908c632582308237114c92b805d0112046c2ac845324ae01740448259008e181c70f8e5327b64f5c30996210426384c5e38287156d181e0448259095638d4a57889d257e028414396211c19046e229925700ba022412c804702361566308855915fe387a2acce351281046e25584530236394c6ec92a10d6a16bc72c82131ca21e945e38a58823712ac71a85b525423742040c0810ab2046c7e04091ab76024208dd35d010215647e0811b01021564865411b8102156408d8606928f0c14add8660823711cc130863305c6011c08d8e4a91674de4050460781021564b8345df862a4bb417245598ab2504c7e1455fad2a13c427493bd094a177a2acd3cf2826116635c90c688ab05f45e0830502825dca040c459205e116422a808105c63e549ae85591f3e2fdc9d58dfc8ab340c41308b93167e215430386bb1c51116622c855f12d2116622a80810c220b8c51886690ef6156433487810ef61dc451884ab08a611647c58fc51166382c14391e7128e16b402e93c91fa522ce5c98ea91c051166334877b08b220f635d90ce88b319a43c0877b0ee22e4c7548e7688ab116422a904d20723e742558453107a4d74712483d989e0b8cba1805d295e227495f8af10141115622c8f9501021164171935d04c212ac22988b31c4e40ec41e805d17c24f2422a8549208520f6255883c91670984308845310aa22cc02e9743128122ce2559029107b2e94a57445988b202ec41e85771c1120f6a3a896908b315dc040826108a6116441e8fcd1c1622cc02e937517c23a1241ec4ab08a620f402e8283220a479a41ece3511a51166040826105c6114c42a8459107a3e2c44c805d2e86380a44cc4ab050e5d948f3483d84c2215422995e52c423f1441e805d2e8638149ba8dce907b12ac71a85b9254239fa22cc08104c22154030861105c612ac217845308b220f402e97430082553c7228b6523ce4454abe85471026491c44c8881087d20f622c84ab039e38d435d8e45217601047fb954f23ce16945808b810f4a0a5461989ad1e19116613088552bca588422c93750d7642ea22cc45308b20174ba186bb1bbd116671a86bb1d810206040902d01024c6a22ace97170a5d0c6e840818102115422c855fa8ea3f0222cca310cd21dec22c85599152126e9c686bb29791166334877b28ea4f7a22ac08108b20b8c22984a7146219a43bd8455093630347038fd71f8a0264ba189130c960174213855f0ab2249cb19449b8cd21dec1718453107a126c02e86bb1cc633f4ba1483d8d7643ba24dc6690ef654d435d92bf1cc622744b595b121cd1156334877b27c902065c1849b1706114c22a805d010220f435c8f9f1f2e2efc73c86b51f8a1da47448f991f1648f45e4c28726b12efe25591fd2542203c2d285a7238a3e625c1c577010111560408455116651d435c904889373e7435c904688ab020422a849b107b4d747cd449b97ba016c9e584ab18a616d4b468b83113a226c0c792a1257e443444391192b5615c414a84ff0bde4c5441e8ed709363e6222ace3508aa2f2486c44559c6a115445482831f91115602d93cb1c6a1ae435a8bf51f8d0206171845317b6017422a808120921ae47cf4081895602047eb9111129f0a0c8f3408181021ae47054081808e114c0318bbf061a09340408cdb23f602da040c24d00c60c349e484ab26ea1ae47428c131fa647ec2d38bd923ce49e4b8182870102333c7c5445585c6115422cc0870d72253a22ac45908aa3134ba18e2288ab116432584ab00824c7c9c08e530d764dd47318ddb1d12385414695f72ade479c407881309b24424443888108a9116622c8e112e861ae45fb44598c9612ac98f86b90d6a38147e293751b9e3a247c593db2ade54d430984d9101e5b3c88488871bc224b422c531faaee5d0a5edcbdb263d253e4a79046a63f4c7c8165339a4da0fdc0c7933905a54c7e71a90b497b72f6c98dc6b91f292f6e71a8bdaa62b20f473c44ef89de50e2201c2b1091a096c16b840d08061bbc36148738a62128c04d8873184657b21d8c4ed0762276a987d61303060c14bd64e718132128c0278e70a6131eec2e7407f8a6219f42e0877f0e3e01fa970c64b094e250e04d85370941126e24d853d1285495e325957724ad4b5e29a804f2b6e5d5ca5f52bd813239c2388d5830eea1c422a5c5a70a95206629188188af344a40128578a5731394b4a52b78a4249aa947d7dd27694a1626b8c1924ab006cad94b478c9e2d1a917c64d2ead3b968d381e1245d08be1178ee48937168c24d8692a47b12ac40e8889113a50a2907c089293e36a2898d1311c8948066d791ef811239328f0c69f1f85474ea8d94b8973f36ec5cf8db2936f26dc72b51bb831e10d2459cfcd1c6a3e7a379c5310132527c92d92630f9e128491e874d298915b62e384a302ea14dca74856d19a21bca2e9c7bf1431132e255880f1026221c40588812be21a1cb6192fd251a087c1a585d30dfa539209ac03900ae12ac4078813257e221c405889d2be254dc03c921f2b6213040888135043e16e412088b3109237a48c384cb0a0546ce40788152d324504a21518d910e0ba4af887152349031604f92bf113a203c44384ab191a394caf880c523ca56c42f790db0b72434415886910f4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11721d0d5e507a9092602b84ab192209245d187150741117633d84ca87ab359435d8dba875754d4409880b00ae3fcc90f82cd09950dce6b286b91b69046e2559535101e221c38b92bf113a204c440880b27b655bc02b917107a903861418d1c81030eac040857902350206070811b0102076c229837300ba050489a80230d96117416189610526305caca445d892e0eac070811b08a60dcc02e91350586258404081db0142203c357910d22320a5458a92f718b249021b9c57b01c2020408d81db08ba125c04a82932c160eb440783731dd51176040811b03b612ac24b805b0dee1de41ff828b0142203c8d98699221a221c88c8857052a063c819902b20623bac29e95070f4a11723bcc0810236076c81446f78af6073c040811b03b6195c3dd85b913fa1744953457b823602040ed80750d5e126408d82590102076c819828b0c7e0a9c14a857a81c30eac08d85790ef200fc08d83ab08a6038402e86f70102076c04e880f221a446414a8b1520661abc04040e18dee016c040811b03b612ac3bc803f221e4fb40c786af01c240ac819923711671ca481840e1895602043bc86f700b600fc9f6818f27de443c0e780e10236076c229818d20563bac29e8b052a620484a0647798102046c0ed8e8e8def0eac08d8579092d15ee25589032232001489b40e182360eac12c80e108e608a2070c0e1023602040ed825905160284407910d22321abc14a82a72065038608d83ab011209640408047092e11ccafd961d0426179426c877904020bd4095828b0142205c40987fb104e51bc07086af198d125e040811b03b6125a1f9c2592fdd0eae08d82c312c2096404084ab08a615ec1d586f707e601740a091351166028440792bf0d5e443444e911910ae130414a818f0b4a0b7c97f8cfd24810fce1d586f7010212ac45980a1101e4afc886889d10ae0fcc0c786990d5e52bc86390bd219248dc85a48b391661bdc0408657200d22ce1d5857b0236096404084ab085e114cb098025226a017437b828b0c7e0eb4050880f221a200442b851b031e34047884613a6f2582a2bdc3ab0af6184c1d588b30af71bdc0408657200e3ad401f857a9167114c02e83ab01021bdc14583ad1e22114c02e83ab01020a2c050880f221a215c0c79119052a12ac35786f70236096445982a7032a437244cc6ab1d25184ebee811a8bb71aac816411b8c26046c2ed84732bf6098444c8b6b2b7603ecb6c489984c2251a2acc5cb13410eae1d5808100ea156237bc6ab01011b2e182817d2ae10dde36583768c27046c2ed84732bf613641308081250e184c33096d9102656ec095882705ea0382309c3ab1cf9176e1d5970b01011566355920a87571acc040411b823615dc7ca935d023702043598f95177202062ac80810756096430985e70bb502061d5811b0102449c75b950123f9184e08d80810be71a7c86245598236184c1d5c11b01020c2e3538fc08237046c18583ab0be65bac96580810d3e2bfc2ac45f3a596114c4b543ab86160204339879b06160964161811b010219cc023807508a617cc1d582112d2a129418283090602136427480fd0e6e4ed402e82e309561a7c37b828714ca299c5258a690de2538237bd00318563c3c9de935487570c2c08d808116420eac2acc30b01021a7c87e8fe11792311a1d5c25908a60eaa185c94b06161e5c040430b9256046c040830b04c2588433984ab08a615643538f971f1619141438b4b01421bdc7cc92bf12f22274a6894af00b91566130962108a615dc3538f8b113201745f08e028617020434f85590d3e114c2bb95350d4e4afc7e48e07113a5324b53806300ba53347e7411b810219cc171845302362adc12c89db12e2084495b8535064a28c41854b218d3e2bfa4b8c6730d3e25c2578c6a329864d9c7e24ab7823602040b0c6690d4e1a8c0b0411b810219cc229869f023602244ed8eb5007e02744078bb51c9125c622989db011243f44b88577007e0274407910d294244624edc08904b2011c2f2866904260b9cb6291af04120b6430782c10c5e0c7c1ab95e50e6925c6749857721f9046e08d892ba79e020418bc69f0d4e3efa08dc08108a6046c02e892b062e00fc04e880f12e24434040842f12962c84a348f99279237f24a5c6a7010115663538f9a862f24ac2ac411b8ce6046c8fe880f221a24ac4a580a5062d252e49581cf0d4e252a495d56f0d4e332208dc11b0ab31a9c73c411b9c6a1a9c73f40818102046c865808102360964161807508a62adc578892b09460434276805d23da4c3c7fe89db0ab23c4a309c0890c252bc6040811b00ea12ac8e78eb7007e4a8404e85a5101e4afc8e2923d217d2ade17180810236114c55b8af100ba32f412c914517852bc65788081023642da578cab70102046c12c84ab295e227495f80a1050e58847fe4ab78102046c04482c300ea3adc01f809d257e203c25592a10b4a2adc72a91c5247a434a55bc5a50b4e47b48e290be928316d4950492b8102022408d8613818640ba08dc2590236011ca098453279e17cc10889491576431a08dc0890236184cb75892b128125aeb7582590755250673086690d6a1dec73346138236184c495c5772061184e04484531c4e395c71a8aff0d6a0174ba98e6682372c5c08d4607828250922acc287075908c60238c1a8237114c92b805d0236) (q (ReplayFast.packedGroup 6 0x58615c928709560dcc26085a501c2020440792bf238a05821b9c89d257e4a1c15cc0b328260dca0afc15f087e026c6a14137810204dc15c42e9901e2ed46d7413781020ba40598137094614d4040845305c60f545918d6b24d64ae4325936c87ab4d740704373810236b209bc13701020ae64c080811b5d04de04082e90ce6020425582e30572130409b8373172636b405980812d2a12941d08b4107aa1b0497643a18166020422985b307410dce17180b30102114c1b985b3074235ac35c8dc4826f020409b954f01c204d401f92e90cc64afc0b0d23d1b5104de15c808102c204da15cc89b221a0384040850326760ae2281c0b30102129415cd3471ad5038628182b901c21a6490045038102343c05985030572038416189010102114c04c86ab0a8e2d24738454789460b0c480804f04b621546f645038572038434c85470a0648022a3c0811a1d140e28184ab01c2114c89894af2d4e483c02e4271813609c2281c89d257e4a1c15cc0e10166020422982b909970eac6d6449bab6236fa1d5c5350586240493592b904b6464499442b981c20b0c15c889d23da12ac26080e101660204a0983ab136e34442a3869f181632321d5c0b301c24e7c255808108a652bc02e83ab1a1d0ae60598081095610bc15c8d171b6e026421fd2bf23fa34b45a6815f1a8609c43ff8ffc84e3032c1618901009e0c142ef95272f89057e41b92bf0a463e2404e80a104e2000c0af43ab981611f215cc0b30102114c2c18f3e81c3020417480b3009e020417180e109460ae4070808105c6358c0598453010249ac25186a70d7636bc593843e81c3020405982e301c236dc1ea83731aca2d04688866f2d2a12943088b930d8217e4976803f1a5103860408dad0102358c059969509b212940708815228202043538daf1a1e192c48993bb0ccd0e86252969524d213a42788b3b1b6236bc5c986c10dd50ba63598d628573345c5a68d6b01321a9c35c8dcb1bda37120b0c4ab098202cc04085b31b5a4ca4334864b0efa3f143538dcc826f0e846db41358102349a070d28701c2553c05040e1a3fa020417180b3026a47f407080a0826b2c6468b855f1a05038617180b30102114c09b84a5026a0384b108bc12676157c127802506620ae209bc2831ad504d6252926901c102ce24d816101661acc01c8057095610bc4078813257e221c405889d2a6e57c490f80790d321aac260834b043e0444120884911ae461c2fb86c70c76408c28140b382c202cc24d811b8072015c255842f101e204c95f910d110e0ba440591190e2e57c490f82c90c364692059c3ab205e046c0b083ab0072126c255880f110e54dc27f95f100ae204c405921f0c3601e426581110696087c11c85ef08a604d402e85770586090442787fd026e035c2bd9381016617922bdd263181652e49c54577826a046c1d5849b0aee37f435386bb1c4e2cfc714457788a601740b084ab257e227440788872a6e57c42f784ff0756046c93184c10aee3f6464b871b20a115de253864b167e33d4489413582c212ac24d92bf113a13042d2880f110e57c402b88131016487c30d953709fe0b8c1d5811b026a56c42dc86a717e640c404c88fb18924eac81f44cb946240ba24dd2d102c10eae0b0803900ae12ac21783ab0d561acc24d88a90cbe4a3443e887f2319126e1d581db17710eae2bb81610af60eac0b084cb257e445437b816109964afc88a811b0cd21dec24d44cb8956202444492e30d0e5b0c45095372be204441a5821f0cf6132c1209673296a213a33dc8891012228434382cd0cf51bde7fe828d010d0eae1d581610af70b0c38a43ab823628c40b080870d720eac33d449784b60b6a0b0c6f70aee02040b0849701022e2a24bc57b092d058608d80810cd21dec0b08b170ef201646d781130d46302c6e44779962e19a43bd80810d3e155635a8dcc82c3046c04085550ef205846b647798cd21dec04086a717d1155608d86690ef6195c17184a71462020422987791646341c7c58fc50132244c9d588fb0a6e155423c8d671a6245ec2d68fe68ef319a43bd865705c6020435c86bb1b9210fe68d8b532755046e08d843f0aee40a221fc43f02361266968851f1e8e508221fc11b010215dc6c0411b823640a421f82c30932147e01c805709563fcc968880f10264afc443880b113a54dcaf8921f00f25a9c10f834b0222090442488d7230e140c363851f1bd217da24cc11b093210fa08dc43f0586076c08d8715aa6a3fcc265411b823610fc0408d1117de02040ed8db71922151c6058bcf1b6a1a7c6dc454788a6017408985af0b722e7c6dc411b823610fc0ed80811b5a10bc2559535101e55bc95f889d1922151c40088870e2e4f6c26d86fd08a638d402e808100c21c546878bcf24011c5634f8640887f10fc814871509564b4495f889d0982169402b88131016487c11c880f110e57c42f7953709fe3fcc21f845329ba5a9c2d9805d0ef212ac443953709fe1a9c6f48dfd1f32146c90247798102114c70e92cd0ef124ae0d8859d0a8315042d04779a07e412c7be90488e2b10fc37bc0811b0115ee3598b9688bb0a0c7c5443f977254d4040843f08ba369a21fc0810236125c21f8d62892f02ec68b443f8d7210bc2559535101e55bc95f889d1922151c4008041110e1c5c409888100c210fa22ecff30756) (ReplayFast.packedGroup 6 0xdce02c9020868b35fc9f1861b28410d0657f902085730ae412042d3a206523a15cc64b006e087c746896523f9087e32589652a690456120821f006e3ed47c981150c2e358208ac037043e3e4c7da8bff1802090402d84b700ea0ae406b804105a63fd49f695352ade4f6c40b880f102a136426f85e110de443444388472b56045414383411e565b3c76c9371114e31121a0c0371fea06641a087691f650b4e020803705a63cac0be82c5858a2214923953485a700dc1ff8ed91a7255ba15cc21f05710906a098657043e00dc16982411f6a38f4810808925e6367c2f78057068a3fd414395352ade4f6c3b38817101e204c26f87fb110e202caf8845b2d86121425984ff0696427c4e994f52c563c121a2c0371c7a3ed4229837325e509061698345074200dc7fa821f1366114c1ea82411c3634349ed82870c3e1d9a120c04b0c960ac49798bcf2aee523c5e382170cd2084c18487450f124ac4120806b193d0f56325845304b219a44798bc70d160d3455d43a1806e087c7d743419f8a249c3b094d50b6e0d021a2c2d3043e0ba401b8453060a20fc1b992f31c36343402b834486e72f1c5e04345808254d4ab7889710250ba601b8fae85a7087c15c80371d4a00dc9ba8e1b179e02247a194a91afd0ae601b8e7b26ea3e4a123c0371d49087e9ae9413006e423401b8e39048e0a0c01b821e848f00dc84488f70506114c23a864b2aee011c8eb8063006e0ae480d864b006e4dd488a8f59102e2054af2885d108e3fd49eb824685731adc8494241a56202641204247a562026401b845326720fdc2d582d3052a1a3492e80bd045e5d6475342418d1a497405e9759045d08f6182879c844b05b42e48a0e843f4a4c6cd41618dbe128209bc7450fb61e2209ac09b019600d2099c7db2a1d038667d868c818b00dc71c40b58412012c04c8b0d2f8a085448a80ef01e62eea059c04b020a42b45dd4081938618744e3407985023e4a01bc03701c2020405992cb016a01e40628a1c82371aac55340c5823602cc01b80b50d66240403c80390956031412d822505160d148f28e450bde44f2062c11b016a01e401b803900ae114c0998fed2722031411c86af00ba437463a8e5282670a2c05a411b810202cc9658136810300dc05a8039023604cc04080b50166058434c8453006e015ca53805d026a128c32b8039095610bc145863f2cae47944078e4d110e200437995370aea4302099c0812f4202d2040c0b3026a04cc040821f016a1abc02795b7006e00e4255842f08a60a2c31f965723ca203c727888710022d8ca9b85751c8d020605a80b3026a1acc04084531202380c6048e7082c304d40598133016a05846eb8ae5043f02642a34161816a1acc73e4133816a058409986ab19c904ce01b8057016a529c3598079007212ac21786730d561abc145922b27220d148f28e6f101e087c0998887048254dc424884f11ae232c2fb85bb0c76408a0b0c037016a0a2c7f68eb4826b00dc05a8039023604d4229813702c2017412d80b500f21abc34c8e45217231d485d416180f200dca548eb0826f02d435980791f75046e08d9656826b00dc03c8ff3216902d601b80b501c3046c96840b5816602d49658247016a01e4059808108a64b2c47e813702c202cc965807911a502d607080b30572128c2298037026a52a402e823d016a12ac96892a1101e221c72590cb2a6e1bcc6f48575217d038611e80e11f810ae611e824780f242da09ac23d026a038405a8ec71d06377408986a304b6305211ec0b3026a038405a82e30102114cb4a823d075630245788fc2847b02cc03c808102c3114c2c18fba82bf33dc7ea413582be02cc0408f3e81c302d41719721016601e4b4a86a70d76331485c8675219d02d61718079006e02cc0408453016a04dc15c94a900ba4b44171816104b621549c48e4a816b038403c803701660204a09823d08a652a402e803909563fcc9508fd521b2397c67885a5293e02d409a90e2847b0b8c02784530479038607080b3058600dc01c94132bee058605982e300f200dc02b804f0102114c409880b243e08e442a824702c2392a15cc04f047b3afc6ee8b9d02c3128c95e40e18d7202cc040845301c104d694c8f2280f300dc24c8037026a0b8c03c8453006e12aca6e805d0a8a015c7f992d10a3e203c4098f2f0d4e1aec443880b098254dcaf8921f0b4a13fc2f78239218e18bc72690cb219e43dc395922f125501e601b8079026b1acc28f4079806e00e403c811b013901e609a80d70ce6058430880370956537401c805725a2147c40788131e5e221c40596a72a6e57c490f8079043e08f44164161826a114c04080b311fa057e01b8ff3218904d622980370956537402e813523fa1524950880f0b66221caf885ef026e392c866974d217d04dea0980b2826b114c01b84ab29ba017402b92d10a3e203c79786bb110e5a9caf885ef1bae325475940e19a26431201bc0e108a602040598137099600dc070c16101025ce201bc0e10572311c09a80a5026e00dc0598081095610bc2299469103e222c0af42b989560ae4260813502c203840528137006e02046dc83a11b950ae609a80e1014a04dc01b80b3010212ac2178453113a226c443815f8ae217bc15c815f1b6d0ae69cf9695094a11f427484f104b6535a09ac16101c2020409a82e923f9))) (q (ReplayFast.packedGroup 6 0x6f616189b3117606f4a6882d38c9655dc1698947122506f60de818d0f72234c47e41bd917606f404d864b2aee0b0c4d9804b01964bc44644155873a055248acd5d08c9232606593a1119106f615781bd090923265f183fc91770b0c4d988bb11922454495c94712551c8696893810e42203a4b0d3db208a40f474c8549895a15224a5c0592095251e18f86189257192cabb89138cd253ac8d7891305c1245645d82c313660b4e47e864b2aee19a4a75821112260abc0d382d29227327c43d93e891fb006cba248c9819605c43dc48bb9176063446488d38cd21ee460c8257253d1ee63dc8668919322ec0c68095073f26444538995073e0e4c4d4887b132d22ee04d96230c9655dc16189b328262dc402580cb25e2234c464825910ba22a447e830906021c6c0d0833901fa19a41fe8759031e04949cb86eb0e8a1a3c14a8913095a130444e889b1176443439d95852261244e8598e471ece317c81548a9855e22a247ec2590421235eae9959924a10e761f8839d1589232604d804b01964bc404a82c31366504c46448d38136012c06592f1012a0b0c4d9941300ea232645388c906020ff4465c47f1141232623f88b4916f27c44eb839f0726289443d89f6916b27444f7839f0726285c43d89f49153523c1f082d8914f0abca4783e105b9228632595770fee0abc54647f796264fe4232471b81960c240d0946d0cd1186660c8668838f0ac48d0948f179e022404c94130e36012c1f681c7124a21b410586690c320b62315c7f70c55206e02984bb2aea206c05647558eaa49da244c4892d4d225e7d28fa72b624a2439d488ba206598c93b48899f8a16cc7dd487d83661ebc2d0486b88fe119242ed20d0b4e2c0242bc5b52e95213e1f6950e8ed34b3c0c787689093272c4e6838d139d20de301868a905b48ac9c8880f05921c8240fc03d116d1ff60cc845a8ef31f4c9814769a9d64be23b3c4b100a600e475d473d80a64f0430f93908e3716645584717878a387238ac59908d51bde29188348d8f530496846c180a65222343c19d0b4e52c233dcf91279e3ea2337cc3f016d198e256863b8b4e232230dc0891f45185e00493ec8bf3011409a45f78a7a26d48818c628bd316e42d7907a8997138426545e18ff644245f6400f9c323e447ed8ee7001e40422ebcfc51f6220447d945bba9223f722dbc1ad266515f676f93d91f9d15ee79390f121cd15de77b93d11d3515d635d906a8a97152c04f4571831624722a5d2bf113a5a9c831436f895a12c4718406584b2011c032836e85030dac1404547855e101c16e451f8b52140e28e88bc84671714325925d0f4a29641198ccd056d122644e88bb0a950a0614084892fae21aa26fcf9308c23b62255cb0921a9118602089ac88a7192c346948f178e1e9c49290fe8573126415c43ffa2861cea1fec66929d64efa1d0c4a702fe199c647938e84ef37847028dcf00863e2a08ac04702825b3c0b89195034e2a0a084c57d08c1015e02b80370c9609dc58f81150742015c3258277163e045412d86690bca0edc16c95e527325eac084427780ae00dc13b851f0743504c32586110cd60ff4253846084ef09dc1ff83a10a3d0ffe32580371fea504c2298503022a11d42538895050e25ba1d0c277006e3fd402b94130c9619ac25384df1e8640743ff83ff101e3ba488684aa84ef00dc7fa80572826151c1d0827725c2045213bc6110ffe203c88682768a8f140c28fcb170229140e02b941308a6192c335866904b6129c92b847702120d3431a43a1806e0e8440e92bf106e54d47a18ee9270a407a169c2d302dd087e02d803709be3ba46bf821f203d137e30880a500b1132eb68855284ef016c052803704ed0e8642b8247006e0e847ae44ab90ae44640c784aa898b18441fe44ab852a121629e948f22065a3a22dc5b1293109de02c827687fb016470d42e98fa62a4a123c199296d0316a3a82e880af015c58b80c48483471c9c24057806e3ebc01b80571b3508ee18f950e81b3536caed4057848e090401b83fd00ae423401b9293051a19a43c28ff480af015c01b842f0c96195c3398611163e3fd414691150ece4f04abe880f102608ec37e888710164e0cb61845b2be2044426284b3282e503c45a80d91182175c2f443fd848e090422983fd24d600dc3258acd0ee21e0495c8b9319022cc2123c0371b3615141238453090a10f423b828313a1121601c80370956121471c44ab8072192c04c95f7102a45041fe84a5159a4b9c9d2875909b24ee2242d36f2bed09a6365802f1781031601b8faf04d24d7406242779e864fcc80f4269822a4f3c01b901b022a12141208283008a026403188d50c9655dc13480370082445440b88150ff6211c8a08f5904c21234b108ff504ee523c05e818f24da535454d87a5212509deb108ff5008a026403188d50c9655dc14a82b5135a4a5478080cb006a080413b83670f6e05bc845849126aa2a7a24cc4a5159a5a5445792ec890b00dc8448247806e3ebc9ae8037048e38e401b80990c960ae480d43fd806e406a123d375048d02461ab8090868b0ff42db81dc85734e945668ba12d29045608a8241806e422210fc03908750456a098241014a00dc08a82b906e600dc10f834485730ae408a8241006e192c41f8ff512ca1ffa21fc36b07ab067439e43a180b600dc9f9913f1e05) (q (ReplayFast.packedGroup 6 0x9e00c810105da009c0eac64b2aee2dc425296950932199c274834123b61a3a0e3c01906020bb43259577038e032419c847f1809071e080801905da0c040e3864b037a46dc176830103aa192cabb82250056081c47e82b70cd2523c8808a7303fd0756325957703aa032419c943b0c0a1a320eac09900964bc48fd88fc838f192c080801905da0c040de957716e20cf401341bda9b60754135402780320c04176864b2aee04045b886570ce6009c06480f30672267410d86051346269437e882f2705009e180842105da4fe402581bd005623f4334871b07b20e144cb89991512009a0dec91d006900660e38101037a0c9c00c823700d2087419f808b13350cfe7fa804b0c96040ca23885b0e0e222c1ca4237919a08420e3c101038e229400c41c78c9655dc11b81c700962c7411297452ae108de9b28243049a097461486d500d2012c11b424380965c9c10a802f040e03fcb8a93fa838f084408086ed038d06f632581010cae0b8c00c81bd063e151c1218b0f028207d417dc40b2f0e0f84a474245af0e1a3a121c1bd063e0cb419781010cae0b8c00c804b088601a410e8669042e00bcbd680ff1062022caaa421d80ea012c06b8215011a5eb4b268bbd131e26544d1833f0dfe0bec1228861043a21344c9824307ba2a222a3c3ed07d21a3a221c04b04d60854017924a837b040432b82e30032192cabb804b042e00bc10381bc8033192cabb804b16e21294b4a93630932199c274802b00320d0410a8f3122d9109648983fda67e21aa0ead0ff03a90e7e5ca8f8a86831c1c4be433d923a126211bc0c92c3e04f44368128838f035c0808657038b26544d189990dfe0cf417d886110be230447c90f5134a18148f889a70faa508a0dec04b038a06f445d41c590da0ce40ded715161d04060e381bd0202232c33441bd838e071416189b3037a24ac0c541bd837a071ca09823684ab42747578443204d08de1ab82f51fea19a446987591832095c5de90211e0a010449a4101838e071492b81bd02020b0c4d9864b2aee0c049fc9413179e4cec24a8877041611fc4a48abd06e5040616189b30c9655dc0e3830127f2504c0e28225046e012c92b8bcf037a04041f782c31366192cabb830127f208dc02594132676125401a820b177a0dca0e3c1c50a8e071a125c66925461e720e3c1c7038a495c5e781bd1fea192cabb82c31366504c33482d32a4e084443d818b193e29e420f91b9291e20d4a874225942608920e3c1c52826192cabb925704aa0b0c4d98237179e06f43349527042208e41258c9f0ffe48c43ce84d90e0e16dc0f182dd052a55bc6bf8e1b203e00e440d41c5837a192cabb82c313662dc445381c50312063404d80cb00964bc40e380fd06120c040d0866907fa232458993970dd61dac3a2842511d617345769092838f07140c4809b031a012c06592f1114e0b0c4d994132742084445183fc838b071c0e28669183246bcaf04169834205a20e3c1bd073e3fd20e2c8a7058626cc3259577046e012c0de941326761ee49d08495038e4fe447e92f1006a07140e1811911422eec195886d2a76082c5de834108fd16de6ae812887df4c44435439594ee29ac1ca8a5a84ab012c16189b3046e03fc23f8225980a48c20dec255037a192cabb82c313664cec334849522f60894390818b00964e841f7823725e216dc19c43ef855e06cc1f747ff8496327c2dbd2310b6d1c8611286692676125412a864b2aee504c390870911961ffc8d195e11831244e3d285c50fe11ffe16189b300964e8411b92f111fa06b49544721844a06f4334917b04aa495c3259577058626cca0995270422095c39091b50ffe101c64f88358a1e21aa3ffca79200211fc41a47218c964cbc2e2841f1122327a112c1bd0cd245ec12a92572c46504c112818b0e421ffc1578407291e29e43d390010d6a2a92390c18b05860d5c38491a31832095c5de82d9052a01643908d84906b2a3c3ea8a9c8fff06f4112818b0cd245ec12a92570c9655dc16189b328262dc4a938211193e1ffca87868f05aa29e45f290008fff0b0c4d987750ed616ce375850d10d5089612a85470ffe4e84025933b092a19a412a9257037a588c3259577058626cca098b71046e4fe49788877067248c42d981290a1a11fc41895d306121bac3b5822490631c1c6ae45b38c9655dc91893f924ae504c0c781e503c659ec45082e105ba11ac11c820b0d12574c26c953b0fe2244c45b88310b5a16ccab79034906320c44b285a71e3614a441a49659e421bdc86b47ff8cd2504c1ce88cb0ffd244e576900091970abca4787a723311ffea0993a100964cec24a825524ae192cabb82c3136608dc47e92f111950e7602597450739095612a9623114e06f43259577058626cca7587ff12262e9c12b8c9f0a1e0cac2d186890f4a109416e49478d16117c2d149138cd2229c16189b3282647540e18c1906660844451c8a104b211fa3ffc1c5031221742e58de7148d08de0258023005e032464f820f06020ce4643823684ab012cb1188a7037a06243259577058626cca09933b274219a4a75849512264bc447e8339038a2c4c08c825509b2216c99693210b4a0254ab787ff1146480cad38e1e8fff491c3ff49138192294a47ec04b25e222ee19c93f92c3e1194989847e873b012cab895270422041c12c917910d5) (ReplayFast.packedGroup 6 0x1adc1a04139a7ca3fd209bc0e90166192c03c8547004e0504080831f05f607f42e487a70d1e0f8c09b40e98166192c03c8547004e0504080831f05f601a4959801901d221e409c87af046645947fd90c91f7e0fe419e41398202009c9b280690c9601e42a39577064e02cc0a0831f05f607f4959804b16e217243d3868f07c6091426c8105019a03d4a8c81551ff503d657c93690fd902ce32580790032009c07483270a8e012c0808b710312032c09e80b30d9e0c24082888b01164d0409184910b96199c38087750102109c0b692531ff503a632583270a8e01a45b8924d17ae0624074813d0d9e53ac445934080f3009c03480190c96012c03c80ef01ea086c0464079804e4d94080864b00f204e4025957701e201a4959924d049a038422f93132e121b545a841398096192cabb802700f203c400c817122ee050403493650202078c959830d049a03848af810509b21b540d68245026f04dc22e8139072656b209cc9eb073227ca09bc849026d03c65ba974280f3012c01380690032192cabb81890136032c2fc927f25e2235c03c8189013649fc06593650c9655dc5b8885b111603c203cc019004e062404d927f0c9655dc065804b25e201a42fc88d701ee13649b281010272023412e9709235206dc2e58245026e22dc42e88492ade01e209bc75d1fe9009e00c864b01ae04045b881c7004e0c7c2a388cd2df204dc18480ef01fa03d4b4a813d03120bec4a4808103aa1a3c14a822501d61f343ac94eb067a08dc4a387c7143108de10e828107f208da19eca070f7e282a11bcff5067e400a112c1cf0f7611fc4d88a1513120d3c50641d58c96151c18f82fb03fa1e9c3d785c8827b151cabb977906fe222a09bc101004e192c2a388cd063e0cb419781c7003255dc0258b712b760854017802b093204dc17d81d5027a04140f787370e721c047ba41d583aa03dc0fe847f084a119442d883111160cf20eac0d7020a07bc5098a0f13de28543e98390826f012c0808027119a085401781c700322dc405995bd020902ce0c4864b0a8e55dc059868f07c603c6bbc93410e0e5602059c64b0f4e440c3d6934125465602013c101038e0064325957716e202cc0138309060203bc07a93f901e2062433481371e6228a4347413794e604dc0fe40f18612245cbbc40278202071c0ea864b2aee012c013822507fa03c48f8813d2b6903c632581010096071c1fe8019004e05c48bb81d52aee0894059838501e2241c15b80e1291e08dc99982330f560ce4951866709220cf42ce84fd08be02045078a150ef227d219ec1f1067908de26c9177073e08dc1f743fd8642081c0de821487df0ce427e821081030204311861f145508de48394db08fe2af411b89b11e0a427c0ce8e3c873f13640f8813302aa3fd47c583958d7208da075c0eb20010e160138101038e07543259577044a1e721a0cf0b08c2409a075cf271b92412c01e89ac816704040e381d50032192cabb80b306024fe40758189017221ac176cb132cf6166479840b9817229f2075c1c70c9655dc18080ef03aa012c04d92f101d502ce08081c703aa192cabb8027044a02ca0e3c329038d02ce08081d505da02cc9888083027902ce17680270032078c0b891770202192c05981b104660d041b6cf31056e1a3a1a0c7ab25460cf60aa81e5873e3fd2059c01905da04040ea802703c607940b891770c9655dc5b8833d29b60734a8b806f052a19a41a080b31fea137c7fa828d109102ce3f884d901650d063448341099a11aa19ec1d50096192cabb821506ca081c07542ed8202075400c802702e2012c32581052b6a008c06480cd037a0c8417682b7039a523c2cc886a85db57a42898ab084971fcc3cf9368804f012c00c810116e2062404d80cb25e2071c01381d5120e0adc125948f090a0414267916d0da656ec23f86e708c9092e0c480cb0096026c9788b71056e523c88184cf26821c1cac14027820200640c480cb0096026c978802722da08420e3c31d04d62e1a09ed1f12b760fba013c01903120404065804b01364bc401382b7291e0844a6d81cb0f561e9412540eb88fe1fda059d3e5046d009e325957700320624065804b01364bc40598165274a058c037927d036a0ff200cc64b2aee2dc400c82ed0612009c4b98547027a071c06680eb0dd61eb434783dd03ea0cf219fc73b0d7622e42bd8e6285033fe478e90e70502434219ec06927fa117c33494eb0b461dac19bc5cb066d071e00c864b027a01a402581010436071a122c2372ade408211bd56f207e200c81b421d9f3615f4703421b841600d424a866a838f2524034808d177a15a45448fbe827b009c325854700320c0418482ed2aee04045b8813d0436071c06680eb0dd607d40e8836d0ccd086e32584a52d2a199cb3f81d0838f2dc400c82ed0c9655dc0138547061205a408088cd038d07460fb81f50fd204dc12241c785ea268c4c7861f0cd226443ac82cd1f1635a476f8f9b007a24d209ec101004e2334325854700320c24176957716e204f406680eb0dd6260c4d1898f131a1eb430f868f07ba266454481d11e6504f648382ed02d2263c4c689a30c3e19a41ec917b059a27a476f81911c0d009e00c82ed0c9655dc180810103aa071c09e802727f24aca09ec30105da4fe4184804b04165c2409e97190cd6125406489250b6d)))) (q (q (ReplayFast.packedGroup 6 0x19a43be8101114e543a11bcaab0faa2a420f6c7d50c3a2baa080c66900321df42e4810082ab124494f961d09ae156c2324101803219a43258155046e08cc3be8101236a07b410883bb02da08f65768fc514a20b345314101803219a40aa877d094a0e2c24082fd231e05b457681011446460c4f840ef872a03bc81342378c9619a43478f312aee00643b98783094a2dc416195e3055e26cc9fc85b30671089eb5e96b283fb287c4f88a231442185447441ef89fe44ba0f6c8cd29b609ac87f82270d2507260e489b883cf216416689b883cb1b6c2d7972481b3260c06c89a7131e188c14041d188260efc1f3875103a107563e987c5145d074620984aa82ab00640aa817d060a012c2528b710c9655dc33487830ee658849d795270dd621ac26691630479072616682c7137505563348019060a12943c18bc1073a00bc0aa40db932a269c4c1899d133e0d0c06d416790ba3fd20b1c7f30fea1fb20aac04b020e11fcab88c0522da083c01289148203258412a40eba2060db206cc991059a263a018c99713220e3c4cc402d919a0d640de401981b201a400c802d0c32011c12e8355011900b606c806900f2011c01680190202192c335866929d6085c24a802f006206340c580f102ce0752018c2110cd2463ca75864b28da04e44c889a3132a269c4cb861d0061036606c864b0202006411988cd037a0c84075802d02aa06340c58167120e058c27e41c5867a1f543e38a2e82c70adca4781330e8a16342c794131baa11fc4bb415581b2040446680eb10f603643258101003208cc46681bd06a600b48b3916b1332269c4ca89970faa5172075c64b0cce129406c8101003208cc46681bd06a60d7c190802d22d6195c0f28155220649dc34786e10d9e0adc27d806f016e0e040b181c481b300b400c810101b203ac0e492ad03ce07cc1ad82fb2535072607581c903a219a20f0c88b0ea20dfc7988d24839303ac080802d22aa2a244cc9679134d03ae0758019061219a2075c101003200b406c864b2aee2dc4075818b0cd2059c11982110e12466c0d0874b253e05ba0b3c64b0a8e06a40d2950f02cb3cc48de868e81d7040400c802d01b2192c0ff81f501d64404798868f0b9257a48de40d9884e0634544898f1346266430f89271e6500b600c864b2aee00b406c804700d205941af824d01164cac232811d2d0a07240f681e7081648448ae82ef253a059c2b841c981b200b400c816506be022c03484652d0a0474995864b0cd21dd43b591531226222c59e85130dd2134c87f854719d2266a0b2c0d9008e4d94016864b2aee00640808c3102ca04fc0e49211003a58220e4c101003200b406c936502ca192cabb81fd031607bc0f081c90eea1dac11b41fd820200b4334877522a62a245de8fbe82cb06340b28a8902a233ba0b2c4f51992267206cc02d0202192c06c916d06be233419481bc81b319cc32b810100321eec01680d90c9605940f3840b120e19a43ee836c82cb19cc32b810100321eec01680d902ca062c0f781e1039207468f982108393560c3f987ef06ae1e9c3cf92551ba9059600c802d01d61dd4a1f821081d7192c179866681b306344d192af01b2263c544861f1ad23ccc7e48fb51d021af440685eb11c900b632595770032040433487750ed600b49b2804700d20234047825d049a13d407580f101c2117c0e481d102ca46f43ee948e8393097460c80470c9655dc5b8818b01364a74a7582170dd600bc26b41658eea192c0e881ff237a1f6ca4740eb8c9619a43b5802d008e0064034808d04ba30644458775011e19c4080818d01d61f74122842081d71eec4d18999134e26544cb861d0e7d00b6334864b0f76006408082cb005a23341a780eb0316026c1c281fd02ca06949d28233037a0c841b0835301c2549c19f8327116a28540e489ee870b233432587db2c020db21a7c7dd083a3cc413540eb805a0b2c334864b03fe1f6c3f28f3101d50c9e4b38a10838b56a40e240eb82022334325957729b62a043b587bb11164ca453c847f01d500b63348019020200b4193818a867f117c435432781361dd4325957716e208cc0d093a509ea11fc50689c10c922742016c2cb0cd2006401681ff061346bc108402d859619a432587db0fd21f94798868f03ea04048de802d05e7129458742cb8cd21dac3dd80190202192c0c682331346260c16588cd037a0d841a98359134e26544cc861d03920e3444589968597268c4c7861f05020b344c842819ad23ccc0988e80848b0f74347423796e2192c61881a10dd6222c6fd42338cae22941718c3b171a4dd46424225808222fa075ca7b1532460c54e404395a629b2016c64b00322dc4abb81c710f600b45de8043282611fa021c099115e192cae4806f2aee2dc432b939f08ca010c26985430dd65ebc2ca8775052a03ac55087bf153900b60d28d9302ce14fc3a482f3005a495210dc9bf00690756978816f2206222c347837f056d071e2a396f882e305c416582c9149d05c652682d114e104e6881966322ed010e1718c3b17662e347fa8043190904de370851281df3c2c55c909c81d314ecba440b3837221e203cc71f0db9009e2fb88068033012c3258019004e01a405992b300f203bc10d407981d2009c03480b3003205c408080790282192c2a3887926ca04dc3d782330d1e0a5409c93e51f5e) (q (ReplayFast.packedGroup 6 0x11e402b808f050219a48c78326850308444758abc846b015c00c86690502463c32582352d2a0bec2ab855d20d620cca8f42fb846a015c00c86692d2a13643ac82f1a0c2414c2449062846b2c5c11a42ef85063f1211ac28100ae006433482350b92463c077825582da0952176c64b042e2f1c0704235803219a4140918f0c960b0c12c847905da2f3c15885cd046e2b8c3478ad915ee2bd45749193046a0e3c57342ed80320a0412c847900ae19a48c7808f0b9205b457b861d15e90b2ea8783ed07d649ba140d41305c2015c00c866902d203bc046808101f1023602388eb236a56ec1b1808c84bb011c325866b253e587424a82e7045e0382125c7d521010916add830c8467109c08c8428844349540798b38843b01747a9420b83625e8a0fed08101f303e47d441bd9fd63f6c9ba8e8683475f14a20417186de479a05cc52f2aee107405c416988f2049e5088a011382187c1688fa882230e241e196f3030d03e635b86bb20b103c682b85771c55036e26a80da81df417c84086b91f890196a09801900c9036e0938518811f01648094029808247a200cc657003219a44b185fd14b21d1432589732aee2dc4014832b0f4a145431793990e0256ec65886ea8053192c2fe897314b255dc9ce8b712a1e04cc43287dd2f56092c12f85150a1a00a2045c567289245fa041c52f06d9006658b864b0032020c9b2804700d201e4af280db011e0bcc045811901de096412240ef8c960844b10929f235e0ea427a958301d221a4402408babca174402393af00d201e45b8808b0f5e03c407786eb0a1258f2077c3070f060efc1f280f8811757942e880ef04ba09642b98047275e0b9c034807926ca0e2c5b880570672143c232808b0cd21e0c3b986eb0a72034443484f5060a07b47e281bd059e0bba077c047275e01a45b8848104225884183808d029a5b9428785410465023e06d80192bca020c2e68237011e04645b78259235a10a44f383db1e79023e00c95e501b608dc2e68083008e4ebc034807907162dc402b8169011e288c077808b1316068c50d866902221e0c3b986eb09861414458885f2ada05c44f841a388be2cf449f820b03f903be00c95e501b608dc2e68a0e811f023c18f832f01b6020c034804700325884b9f408f82d20064af280db046e17340418047275e0b9c034807926ca2dc432b867303460964b84808f08ca022c33487830ee626f437580d129d6135c26c84f515da088c0778fc4811f01a4023811d024a023c22f8a291442288c50f89e704421854378938283470064af280db046e1734108866902e30eec4d041698032579417940db8106011c00c93af05ce5794034807926ca2dc422a80db09ea0bcc0a3816902e2442c19c81ad266603440aa41718f5e06cc07886eb0a12190a078c64b0ee60dec07440db8032020c02393af05ce5794034807902e203c4202910b2e12172406d804704160ed40ab892503ed036e0788083008e01a403c801926ca115417393af080a13d4af2915b221601d41c580570cd20ee406d806900f20b9c02393af2216023c0b685c908be07f2078c0192bca17240784169860e1e0c38640f196e20064041806900f205c40b495e502da03c20b4c047275e026c0b98169060e082c0d0890b06f2069c0b5416982e6011c9d78217078e0ef4017878306f205a40d1970881e30064af28083043a011c034807901e2430c85d8f1721261e1c727421d843a095650287d51445089e32594eb0a8e0bb426b421d82e20064af2916682e3020c023806900f200649d782e702e2101412a41718c9619ac00c929f0902020c02393af05ce01a403c849102e205cc11341718922020c9b280192c42011c27a95e502da172410888eb060e4a7c034807901e2495c9d78b710c960a04334877307761bac4b9823d09ae117c1f58abd02e20872140c08300d2011c03c82e7275e0956885808c848b14bc214423784aa08dc1228d4f1eb909ae1358e211e920644776426b848e37bc0c98de2828f097417e840f028e0d92119c50f2bad04060dd809681b30ba47e2401d827e00743cc910a8107192c335828116e2006416582330202036404181558c9655dc33487831559020e284808304d658840aa428180320bf4a9382cb064a08cc252810116e219a43c1877305010bbe4c289dd13aa141c4e541bd9406281c4f68507130d06de0db87d10faa28b20dbca070f92282206cc64b01b219aa08cc3590901036616582f10032579417982330202489c2488b710c9619a43c187730dd61424041859d0a8e0bbc0de83392c4206dc08c80d885df04049138019059608cc334878316e21dcc3758509094a0bba179c8eb22ce0842178c019059608cc0809227094a12445b886690f061dcc37585090106167443e81ad06720bbe17e952710d50ba64eb82c713cd07b60f687d70fa6281a0f6c9f1144607b447440d9830e0362165c01902020b0c4d988a70c9655dca098b710cd2578c3c1877327f20a06375850910d50406080933a84ab18ac56e8f6284670bc418e8329046609acb0942458b6216a47ad42378b7223d42d68f70838f095411b41018032192c33487730efa04041db85bf04223cc4347835905aa09aa080c0190cd21e0c3be8731094a124432581012a1e464c2a381c707d60914466929f039202040b7821c84ab1f5c17442458032) (ReplayFast.packedGroup 6 0x579442a8b930cae015c00c88670c961cac07e80e901d604f437540fd8fca1dac89c8e6c81d757946138189131e268c4cc899715120be44d4409180ae00640b280432bca553c04887590346553c83080410a96414a048c02d0272010caf280fd22061e7c3d38261012218bc2ff816510aa2e4c32b80570032219c3f9958302c6169488580eb0a224fa459b833909ea0d9418181e081d70684aa780eb001d03f602b8019034200b409c82610122059402195e52a9e21545c9865710ce192c3f68af90fe203d43ac87750b4a172c0d1888b01fa03ac06981a72ef106861b79057097638aa07ec64b06d903aeaa7911523ce203c82b8e2b21e23bda048c02d0272098402195e502ca21545c9865700ae0064433864b0e5e1cac048862514b21e9c3cf87d90dd6199cac184950d1a011c15b9125066608b428b80cd036d0246021802d0e561cbc09c82612bca21545c9865700ae006443380eb065e1e9c28b80910ed61bac0de81a101a606dc26b946d01ee03f442041bd80ae0064016813904c2059402195e50cae219c42a872f01d61e9c04887e503ca553c3ac81a3008e192c2a3948f052a06f40a0818b0f82418a0ded115101e024c0288233037a414a0dbc35709ea495426b41a3a016403c80883ff014103ae8928c668123192c01681650086579409c872f01d6560c39580570032553c13088551726195c433836d0fde1d5c19785cb0dd6145c09e800f0346011c0a08090834724bcb5284d6827b034c09e404380ae0064016813904c2092c021906b034607143a296c50f11068e02b8019049606dc8354171a0be05c480c4043805a04e4130824b0c5e17fc02b801902ca215402380750c22195c4338669258e4cec3c1877309022014b1083bb29d64a7cb0e849509ea332c11381a3038e083419c83c90f5e497c2e881cf049a292c5348a5d14ca010c1688400849b5294ab782831991071e0b685c91daa28dc4b68a9114a2298c55581c706960b3c909424b82ca00b409c8261008e192c9cc95bb042a081c070862518cd08ce7078ff91dc6010421d422b8e0209849cc873523b20c8418f8841056e1894348416983ea19a20b2d603027304e4016824f02ca05a4aa7864b01c218a44e841e583122a244d081e51f4107f644b8fa0827304e401680192a910786af686ea827305a40b281ec81d703ac09c832f03c107b601686692676129c1a68a590c4a553c4e84165805a05a402b80191726195c433864b071619a458f95e50ee653acabb815508ee05940fa8635049e08ac18281fd0ba207b483541fd999e53440fe422b805a006423b86350cae015c43384f5041a14543d781c520d50836068941e83fb0e24b3b933083eb4e64895825f04210596af2864b163e05a402b801902ca07d42e4825483eb417c8398e371b323f143b3907a82cb00b433495e503ea189c0b241f58c961c120b2d5e50c962c7c3348211077605940fa833682cb213c0b241f583ea4c140fd4169a61600b2093c059203103be016825b115219a443d805700321844325866b094e049c94f94eb02d2138c077416980ae006401686110c9619ac25381270cae219c16980ee824f016480740ef81de415c82f900b024e3fd2077c36f00b203ba093c287102103be70c8ee71fb635f48088053087d00b6a0980570032419400c8669005a1ccc23a8326805b504c02b8019005a19a43be80ef2a9e049c23a8adb20c9049e0938669005a1dd48ac412782d2049c02b801920ca011c1834169803219a4016877d0c961c643ec8127008e05a49588f310d162f1c3058215016a0d5a0b4c127008e0064334802d0fb203bc3ba8168837b4434acd97d71bc905a64a48737042a0c8418f8bc71275049e02b801901de11f409340ef803219a401687750efa192c07787dd08361a2ca478bc705aa2caa077d4130cae015c00c88670cd200b43b5877d0ef6192c99d8495111655dc07792b105624bcc170822b04ae3e3c229852d037903be016864b26761254a098057003219a43ba877d01de1e943458bc711e611e4047816922b20c9a077c02d2826015c00c86690efa1dec3ac81fd04b223cc5e38a59069a2aec07741fd80ae0064a098479011e07f419341bd841a012c0c58a79037907f63258057003219a4016877d0ed6222c3bd87e513a227d45008a0f071e3fe47fa85a71fd505a6108929f2c3a2af437d822f0dad03be82c9075202641b4032c51d00822562016d4130cae015c00c886701de0194581802d01f3192c29795772e8608ca016c0190cae015c433866900ca03bc58187330c9611e40fe802d1579019607780190cd201940b4804701f2097211ac02b042905a602b801900ca195c433866901de1ccc3258479142a28440b4802d138105a6310906480cb03bc00c86690c9614bcabb8281008e096492b80651fc61a345e3820e81f309341ac864b05da0edc297842281df504c58b82350cae015c00c88670cd20bec0b48047049659a407780f9060e018cb78864b2aee5c6a183cabb178e084a125c01908ea006417d80570cd2092c32591b5231e0c7c240834d06d905a617d8057003205a4334424b849628020b4c479140205a48c7824b942a0c9c12542fb80ae006417d808904b223cc1088bc711d62aec04742fb846a192cabb865700ae0064433828105624bcc170822b266e095c36142818032))) (q (ReplayFast.packedGroup 6 0x1e6c30887730bce43e46658029024e07d431786350bf6117ca2886ea805300dc01441c784b65b142098419080e2cac10382c105b506b601c80411afd023e00e800f0cd246c40fa81ac8053087c262401d8cd2003c01484a70f0a1e040f581c70e6219ac326808f083200744a581d503e1023e253866b0c9a1e0439881eb0f0a003cb01894b011e075687981d483d71e14b4a84e525964ed4804926b03c30c9403c8c192a4d071e33481c70e6600740f0837308fe0c9a0f0c00f02d1071e334800f2362071c0e241d588fe25ea047d60305b207842648b2b08fe586c0474029801e19a48d880292d2a00b499487470c9a4cb42099603035a075485890ab1c8642946d2803903c20a8c11c881a83ab003c33491b100525a5401693290e8e4cb420981ad09b21d640ea8c8b0d3e122487341d5a1d61224870402983aa003c0f58029003b096400e823083e3084455d8709063507aeb01800f005304cc4a5869f21d6399c87090511b9a00a402084ad0a921a1c30f8ecb0ed23ca2099d0b12156390c0999026805343ac870802920a1075633481d5001e07aa0f6c9a70f7e26aa0f5c73303cb46c408c41e185b254cc55d41d58cd2003c8d881ad038f463c5cd91b4836f408434e9024835b172457641698d6a1a8c02c904882cf1a8c7e141559c6e421c31e901882531aec352905d0252409209ec6a721d6399c87087671b9904ce2458da4803b101c03492d500f20072048c09127ca4322094d4751c8104662e48042821300dc85890ab121a390a07cc69d0d6e3ee205cc6bb27ca1a8c7eb4091a162390c31e9026811f023c01b837280af1d548bb809b094100b6b4e9694804f38a4822903d0f0e3bd200cc17d02825dd2007c6570c96006401680571726219c00781092aee4eac04180fd004e5794aa780910cd221ec93e83d881231e9404c864b0b8a06c493889b50e21009e041802d001e006432b805710ce192cabb93ab02120244aa780b9043a109c49385d101f206ec01340f98312297205cc00f01064f2401680190cae015c43381090122553c32580fd17260264abb93ab057219a40fa84770c6a2b7c12f8423159e1f5483540918c9600b4007808301fa006432b805710ce55dc9d5848d17264cec0aa80910172124407c40fd856a4cc207cc1bf0a161e3205cc3390a2a1202048c02d267612445c980190cae015c433800f02aa19a4041864b013255dc9d582b9091a4f240d8847703ea18d4316825f01221ebc34486c28123523c2d182b50a163cea041c02d001e006432b805710ce192c08480830a5e0244af280b908420d641a882108173192c04880190cae015c433800f0172020a048c02d0c96003c041852f1726006432b805710ce0264abb93ab0572042407c809108460d641ae954881a302dc0f580428123006432b805710ce00b4041800f0212192c29795770232499c2144083805a003c00c865700ae219c3259577275619a43ac80832bca2e4c068806304c202441a697ab017a513c3ba876b0dd653ac94f84d709b20bc2068c0190cae015c4338669010600b4325800f2aee2e4caf292b101324eac15c8109012204ccaa7875901a208744eb89cf02ce0fdc0fe40d1869a12345c980d104be14548fd806b017a11dc87d862c81a30d34b0e97ab22a1024601680190cae015c433800f0212020caf2954f0c9619a43b5888b0f7619cc04889dd139e27844e689d9069250641e7874111b10246016800f0106006432b805710ce0424af281ec810719a4016800f0032195c02b88670c9655dc9d58109010604f411b821d0b9a0b2c048954f124e2b42048c2610ee605a49638a750479020e0418669001e00b45c9864b0032195c02b8867013255dc9d582b902120b2c23b816d0b922bb41778ad8810705a4016400fa8262c5c007404383aa289c3df8a22801f00b432581b7001e14bc02b80190086195c43380830f4a03448ef842306b20d441ad86352b760242068c7a50c9655dc2978b93267619a408c8155092203f421482112a4e145428580d1035a16740f98128836f010c00786690c9606dc3ee8082836f19a400780430c9606dc04141bd8ba628520dbc3e12a1d068e6cb97c682bf4edc0af41a1840614820b8c6ff07ad036e49e8b7c8037006c06d41658ae62a6a0b1c8a50abd019e2398066827b23dcba141398a7221a2074c65301d1043e04d82ea81fb0d4453940f18072043a077c32d266d03ae236844881234c9423b4043801e00b432b80570032219c33485e504b653acb6291af076e232c42a804b1582223c0488fe30f12010c91881ad0e8a168c2cf883103e24dfa048c02d0bca096c42a8669235e195c02b801910ce1f9c31a87a308ed010e016800f0cd217941db88cb1fc6495c077400fa82600b409c804704c2010c0078abf11f5003e02b8019005a04e402196eb0c962cfc13088551726195c43380910c5e17fc007809b2725003e32b8867094e199c3c087710dd60a3c58f954f008e003cabe84d901fa1ed407580f081fb0cbc18f8517272e4a12078c1c520be3d5c2f4817081d7129c33387810cae219c88583a101e215d47d14091805a192c2538667167e5bac115823b27a5010e016813904c221545c9865700ae0064433864b02ca010caf2954f01221e945c08f3106da59dc07589130fda03d43ba813d07b103ae1e48b81005a) (q (ReplayFast.packedGroup 6 0xa1c56b4129a6121c9a084c0650036049c05c80810212010c3c984a70b621eec007866d0252109c4938aef152a15843344129963e18dc25c8793085a16c409486a51db104260408065001e04ca040c0b9003601940938109001e28c47fa8081094e1eec3c985b10b9e003c3368a2681030fec2d880811c8202246d19535102a211c0ee81df031e064c0988f0924663ab2094c5290326465a084c7bb0036173c03281270f7616c405c800f204a1e4c5188ff5094e06dc09480990212289a094ce1b02765bac6bf40b98252049c03280b91fea422409e842d0ec2075a09ec5b1001e426c28e8761044904a609380650036003c094813282770664b51882108b502e60328127003602e400781330f76173409d84b90f2616c43528fb10a3a003c2818e7b270e230c2c2858909fe063c0c98ed902ee5a0c522413b8b62003c84d8fb90a3a089445e95350eb23ab440a884718060d14784818f2b063402099cf930d4a409205cc13300361eec2e6812700ca003c09d813d02aa044c34e85b10f76003c0ac909720aa02e487c8aae82b34f9c79c4155885a01040aa8e3b0cd21d640eb41558972066415193eb015d04f6007813b0b62426c28e8041027a39040448da325a222f445f88151d5a1d643e888472b0607740c781931a023c2209ec4bb03325b4ca9a413b8b621e4c3de909b0a3a0892099c01b024e0194094c00f203a1eec2e6851d204a12e43c985b10f76191409480891afe06b496888bf101e1f44400897f2ee225d2094c4b91c3606641518c70824f006c0328f588233365c63b4109a8221ec43a784a081f3317425040d1850e3d02066c471222d02068ce87fc80cb1a8c0079031095a16b4019d1e32a6900b673090f11e4900a6143836b135a028c14a8817101e2f643fd9109031e056200dc01b21161aec00d8081001e1a8c0198c0b1fa5006e03286a50102019406680d1005203e40168ff5085a1e4c3dd800f008204247d084b901321914143811902ea5e3c0d297cb005e006ca2f80a3155229248e4880e82330a1c3228ed9079614a437a4109810203347fa80650f261eec60582870112129c00784790cda2b8207cc02d1fea455ca8a8295008226b4780402d801e00b47d74029819a00a47fa80d100ca02043dd80f9050e175a07cc42d1fea010460580f8805302044d980cd00ca00a46058fae80531a74649802881f31a748d5909681b330847bd40298f76003c048802881a3406c066c6a300c902e6b33951480cb010c35d800f00ca4242048d54d055a0aa4af18a7c80cb020405c8065001e024406684ad0b5a0204044800f01a2302c35a8dc681a3010425387bb0982227c40586690cda302c3c0873126a603440e24065801e024406c8fcd1f161d8403240d9811212b42d68b6d1b7235ec8df88108173003c05c802d1f8503360078fc2817302044d9800f01723f0c2d6800f0d6a018404486572bc6302c7bd8dc721b6092483f40b9801e02467cf8c0b0d6a4122040c0910d4a1eec040409181221eec0078c9b003902463dd865705c60072046c00f1c9902064d9801c8087003c84840338d6a4482016c7bb0f0a2c7c0c0841321aa50449cc87cc805302e407c802d1f69007600e80330cd2010c3c2938d1f8a00a4023800f010209849e780cd006e055423896dd1759020600e80330cd2010c3c2938d1f8a00a4007809126ca042483540438066007400782bb1f8a05b42e482e8806700a4023801d001e19a48d8808d0086050408c878502fe323c80480330389010e3348029011a011c0078119094e1e143c0804304c218bcb1680d8808719a408c8029011a007400791b1001e010c2ae9695010104663348029011a003c0f2408d811a09848959399048902368c7808c81b35054335864d0c1d020605c81b701f242a471e8b791f6900b635290a880530074334800f057600b43c28127259604f401681272596012c33487810f0a1dc400e800f057646c404080d9023200a401993bd0dd64e6c09441198276071206cd2cb0f0203640994081805a049c02586690f0a0074040802900664022040c669003a00b4040800f23620462040c7850f02003c8d881330e6645ac0408fbe82671cc40e241278cd200b43c087850ee2007400782bb2362049c099804f273e5a5427285630aba24140218fc502d646bc01994c30dd64b5c1048629042905ae0f381ff1122097c0a741338cd200b43c2801d001e0aec099813d9f8a4e3406689c90d4e0a5c733413b83ce097c8954133824e19a4016800f236207d4021856103d9049e334802d003a003c15d91b10f0a049c7e2938d039227248b58844824f1e043c28731038a46bc8b5821081b31ccc23f81bc805b00b400e800f05760364334411983ea071206cc00f236217240b681f500860362066d02721622de4721408f932a265c1c98990805b007400782bb0cd246c4047802d0b92010c7e2816d05d1023e00e800f0cd246c4b3481191f8a04f4099402982fe323c06684e70276041a013c17302d50076334801d04b6179442a802720124c2c8d7817f009604ec6474027803a096c42a86692d8a003c013804f094a5a5495d8ac1290213a40fa8cf316ed009e334801d04b653ac2f2800f0c22071c16c808f052a1324014937718324004362834100b2009a014c00f0cd200740e3808f04b64a7c42a96c529d6) (ReplayFast.packedGroup 6 0x307473e4115829e195c01482e3005a08cc0d78037201a00a40a7802d0466045401b865705c606bc64b906a822b00dc32b82e3022a07f20d7c06308e2365c0d741fd80c632b48318471035d045604181fd022908ce0168029029e020c0e697f1006e1ae4832402d805208cc01640c78962031a119c14f0cae0b8c0a0cc97003900b6014802d04663ef47ca8fbb0a3a169c0fb88bd1cfa01140a0820c846700b4014814f010607368f08fbe805b053c041802d1c8e072c860402d8052053c041802d038b1a9c818402d8052053c041802d022a05040228037041a09a4aa78e2d0c7a41a2016c029029e020c01681158d4e3ae4a2290b8805b0454353802c80533ebc0a781c5039a08cc014824d204d00a60a780292125093677297288053171c253877b2dbe010478091a7030200a47fa4233839a0714119901f212a07f49ba8ea6846707340e2814f2126018ca9e8f0103fa3a94119828d2bca3fd2119d69f258507f60318c1c839b053c0e3c1c70d4242320e2c14f038a3eba0e5c29b097a19141418853120620740fe41c7810642420e2ce39010642445bc901a805b010404e880f005a1ae4872402d8d7200b20d6c77b094e123c463416582f2072a0a7c14f01c23f020aad2fb0cc9053e0a781550466038412681f702ca3cb40d686990d563efc4848fc2835b06b46b1970b258a380c029910f1cf906b625686990d5606b40f38e02835b35946838d691ada11b40f7931882cb05940d684ad098106b644e92bf163654d46af41658b5e3cb20a7c24f049a071c07089b31f8a09540a780bb1f2a1dfc20b85c7061e06b409d414f82ca54b4381877f082e171c3f7830f030207340e2814f03f622445cc8315284e1cbc2739503267e4fe4ac6918a84ab093c126823302aa071c07082551f7609740c9970a84bb26cc12e8d63007214747018e7d220e47f476d895b101e05cc32d891f2fd109766b180391c063024029843b1db6026c06596bd260d09567dd8f950b4e12b402091e70cbe47a2127c23301c207da126c23301c208f211dc6ab0475092e7df95211f8508c6b2e80bf260d071e0708155038e08c2124cf2d1ac604c473e423184623ebc7ca81f717d65c2a122c71d08d107de01b8fa283d3171c0f48175034a5e3c0fb81fb083a4612118cfaf1f1608c47dd41c781c2055405d81c71f5e1aac7df828b222a4afc44e81f1048a56c46f5424585164454407910d1e5a5a8c6b141f1806e03347d141c7838e03847e28155046612b405d842d1f160a2c88a880f047a09140ba81f11bc223c432c8b6883e307c476d42458516445495f80410b8e02ec6b191891c0508f635580371f4608ee56a8fbe846703847d742318516087e28e85a7228d071e0aa80e1038e0a2c88a92bf113a5a9c7dd41c7817610b47d88e010a3a010414584bb014651fc40740e181c2071c10f902e845b04c474741cd8302171c3bf841703f622443f783ed039908ae6cb8c38843f1acc10f42278b5e3d1210fc0e1038e406a0f8d0f1101e582a0e3c21f12d2089c0e381f1043e05541158d590b5e12b44a7422b80a64f2c7b541c782aa071c0f8821f044e433405d80370b8e08b41158ffd03021dfc20b8a8b0fde07fc0fd814f07da20ecad0422b895a36b401e822a845b171c2568d9518de31cc0298cd525fa1364a968ffd051a4c749b98b9127a2063c095978d1dfd08ae029828d013e4e4440782c907e9089e113826103e2087c02380372c5a419a113c1f1043e5c1a112c1ed2a42432a10fc6b303e108768788ef883e307c4847420d84c22eb20e5d2d327525c640e541f1817638e40de8154838f03840e3902f038e07c485b41fd800244ca0f8c1f1038e07f405d81551c961d9c6d641fd83e2071c0f9c1ed0d72033486241f1838e423a0f2cef310323f920e3c6b301c2406c84480bb1c72055421684bb0a3a18fc1428297261a002c96040e183ca071c07081ed806e419a0f5c5af1ed504f62fe813c83cf00e436041e583ca03840e386a708da013c22781ab2195079607081c72e0d077e366847a83af1be4bf541d5ab8a5e9c8d041c78d6603820e2c5c70302105c0b2952d2c9a07fa070d08f01c25cd20d3c5c719c204ea083cb3d2f02041a0b2c5c70efe0d1a013c1a706f2009a073c51d0b565562070c0e702aa11b40b2869b01c2071a0b2c9092efd039e0e281651b360754922880f22121a6c63e8c810a6a4b2c8488e7101cd07560e28d9b248a203c82981d502a9053e2e38181082e1dfc44881ff0fe60d8c0a741d5aec242220b2c1c502aa3d640ea92cb0b96059450f865d211214746cd8039117d07566cd8ab320a50726bbd8d9a838f06f472041c582aa11ccb2781c481cf424c64080e70ada42420e2ce39037b12ec2f641b7a4e632920d6c4a30782334420b8ce101d506ae23685fd19c64c62070c5fd180a1be4070419388da2424ae28d970dd245f4266851306460cbc0d5816ba8ce3e3a0aacfbd217e1acc845413d980a038209dc77f0a6a013c251841719a254b42e3828f0fe608244a49173042904ce8ba845082530b0c4808535094a4ae4a40412781d6312c4ef4109801e431a032c28728f5006e00d8065211502e6a9a91430995019600d800f00c90206215961280cb1a8c860401b810202e4093806500361eec0218793021204a47fa8427124e129c3dd800f0cda))))) (q (q (q (ReplayFast.packedGroup 6 0x244968880f221a04440f38497052a1c5a0f3d2d1257e2274007902d0d565a347124111a5a2203c8868e270962079cab294552086063c8a48ef2810326cc00a8091010203742f38ec481bb12bca6e4081812216d401b8305009602046be8d8900de003c15880bd1b0e063c14580a1101e205488488472282076409582231a6a5bdc924955c8103179c04892d1102a211c01b822b0b6a0204824901305621c4c8d0818f03b22d6c2a2800f09524b4440a9141013216d40e78eef1c2e47ac81f8759038250cc537840d0221020696892bf113a00dc35594dd2b621ad4040800f05624054820904f10860a9a040d0172bfa210c04086d88123024406e826f04f23d3a137cdef0962352c01c800f1e9a18fc14586ab12060b247a540dda236104c3ac8ccf04de179c06e8d850d56361c0078e891b121a8c6c540dd8bce3f7c06e426f806e1514a6882e504de404426c848881bb179c06e426f8096026c17280cb04460de49788501246103762098ccf06ce035c06e800f2c4208e41378e231dde411c25892d10c7e4b6c407426fa8421aac71240dd98aa31447138ef309624b44407910d25b603c413783c48123024406e82798bce09ce34f8f4a81bb446c2098ccf0e9603742f1803703471a7c80940dda2ae5994a8a4091806e02447a7800f05623d343578f51082a0b5c12d86ab1e950246115911b08260ae4667949d0e965994a8a9016802b02444d98015095e01de03b94dd1a4101de257894080a3362c6508d84802b005474780511b12003c13c8d870d563612028c0511c4e003c13c82e880a316d40988ab507e247f4409880b101e443401f8053078a4a9403b4015806e08ac00a80511d163a5c0378713056202f4059852d036a327c4f14051802a15140e78037007e40c400782b100a235f438991a1034606ec20682fd1b0645bc24e4051a3fa20544238813101600fc2da8037223a04c40c791a1017a405402886af00ee334c80c40158a8a073c2da8037030e005474b8d21001e385c74a8e910806226200ad1fd101e204c40a9109104e450406e800f056209b40c7801484db47f440a8847086a447469a4015807e468405e90151dce014414580c124f6255c52b82730029037601f8d891de604c406091eb156a03743ac85f0812326cc048826d05a60b2c16a86991d290b5601b86a305da328480c82d51de90bb634f80371dde0b5480942d3806e0b4c1768e8b2c463a5a176c2ed00ba3d3c767806f0562148ca0e921c85db00dc115949d05d700dc80b8ef305ab46ec48342d381221514169841305aa3a5474b8dd11a4239a431f828b00a612c401c843b0006240c3578e91031e0a547b28e9885ab09e416a42d39e9a061c16942d59b020b54174ce250d56388a16ad1fd056f204c405880f221a0ada136c9b3012200dc13682cb1e8a05cc8ab901505a70a2c4c842cb85960b4c74a87291ba10b4e8fe82cf901e44349a18e1c8597342c3948d8684db09b47a242c9852a125a136c037057226cc048826c8573455c0d291ff202d09b60b9826d04f23a546e88d21055318fc1458497096200e4bf34279a3fa203c88688170ff6125c14a87171a16361cacd828b2f7109b613688991d2909b613682790962387213cd1fd101e0aa48fe92bf113a09e2154d0470d5e18fc145904b12ae4b94400851d207d09e6b5386b50d5637da136d04d0d564122048c26d057209e40b9809105960b2415442cb8cd2096c5ae42c9a3fa203c8868ec505834d0c34f8e228573003c01b8d891e9e3a5c80b841323fa455c40788131c4e443440582b780a60f1414a84dd243d09b614d826d04f31a8caf28f5084db1914257800f01220aa48fe8817101e1fec88682b70a4609b4400801312ae09e487c869f29410ade69a93431bc50aa66e888751a4109b62918645095e47f4407910d25b62004136800d2b363872048c0370456024214dc00f20610a3e3dd814e850314f4631425da8fe203cb2b416784c24a7a063c7fb221230b2021c4ad018d00a6140825d0052010c007816685033ebc021c0290d7600a4352804304b9097e239825e84d345549cc91672b5d097e130917d0c6a4e64543884084bb097c7e0825d0d5e00a212fc25d0d7600a212ecfaf211e1ac4014424f806e38b20fec037201907ce01b8e2e838f00dc7d586ab1f5100a601481f3038e003c9e48e4f1f8a072c86741c7849e071c0f9865705c6003c01481f703fa0732127c02903e6071c32b82e3049e07f4007825483fb01a403c85c503f909563538458849f071c0f9824d801e1a9c016424b8e523f0a11ec673049507ce0f98fc103e608f40e3424b8d56092a001d65d0006185a119c4b127d907ce0e381f30d66071a10dc4652c36086a0e3c1c71f5d07f623888dd03fa4caa0f1c5fb11fd071e01481c72792078c71c41fd8a1e14242fd81fc83c7003c0f141fd8c0248442c98ecc838f3ebc01493c91c72071c0f1c1cb2121071e84780292e6e4f240e38e3f26ba416a0e3c1c728fa414a0e3d3c91c7106be91b889503c6159461341ad806e418208ac5230a3a3bea041ca8b022900b601b90688053053c0149365005a020c7d180370059020e9e7808326ca1ae401b86a720fd045633a8baa805b3ebc014814f279e071a014c14f005200b411981151f8a3e540d785c7234e0604a5e81ac835f3ef40318fbb288a) (q (ReplayFast.packedGroup 6 0x37476782872cb9023e04c806f009a00d42a2818911ce03cc047843885f70e040378d9701321514215846b0b2e164417c89a1132e16d476942f9894a2d1c473843725d90bc62a2818905df21742ac42ed809a4584274851285d701bc05384af0a8a00c4174c85d16d900c68ab806f19f245dc7bd84190a8a0ba40c5803108710ba69d08f7a85cb549c03c42d588da143c129863105be180420442b98d320ae2169c4e926f50ae615c817305aa0b4c34f8e4885ab0b4c236939f1c950b4e01c84af0c8a0a8c481828708710ae634c82b90be61a7c35195e521910ae60b989b30a8a0b3a131c46d094a277c49893e103be005c6348c24841706c405b802324b614f493e8dd522061b8410541738d3205cc0f684a51299079e3948e2c82e700dc3fc40bd802a05cc05e82b903ce0b4c35590c703ce0b4c4d98f6d25a220548a085b50a8a11b4167917d04c610e2169cf6d25a2491c2da90cb26fa480a15cc02d017b05ccb11801502e6079c02e8037197e0ae44d992d1102a1abc8a086ab262e02f48318ef920ca100c40c8438817b0ac4831906b037614f492e87a5017a168c249806b0583470c9a742b9ac4608c601b826c83cf26cc0f38099007200dc08c82b9005a01bcaf49515120e455c67c8295031e0b0478f8523135a48741458ff904623b0a160c039095a169c28e82c10d563c9431f85bd2cad0b06236917d09b20a2caac42b983b200dc84185831a25079e4d981e283cb01dc7f741e39cb64b2403595252c460ac40f181e518ea1bbc64f41e58d5600dc357908083c700dca4f9623001e254c83b4173802a079c0f2817305722b1c2a289b304b600b42368633059e1abc16082d30352078c86742d389623ffc03b8f14859f4aec249939b04b611b4319917d0bce1794b0e815308ca1c2c94b42c18516430410f8ffe83c71714236853d2a8e592c2cf850f0a12094c3d0863503c618c215cc9b321965a5426c84a50072014c2588545198a09e433494eb1d7257ac42592a1099a4fb486085a52ac1075e15c81d682e7003c01b81e702e60b3c86282c120cd0b3e00782a9001e0b3c01c8053096242fc65e85a7087615248f28f131d6e0a1c1388ffc859f00e402984b125a24fb4407818f221a5abc7b242a98d6a43320b9c1e70d560aa401c805304ce0b3c85e85a70a3a0b240298039087618fc1459657101e5fa47fd8f1102e6255a167c4b10c7e0a2cb2b8903101e0a5488693ff1ec9075e236846303ad0ae623693190bfa118c28786f912e6094c31841e5802a0ae40f242cb9c9238b45b381d788da24440eb42c98526451a0f3c2c903ca290c0f342c985720b245218f6c85930ae425882c929ba0172164c2b914861aac7b482c188da17f412d8630857326cc726824f05372d9c35586af1c922444727427986d25a52137c00f1e2509b6007906683cf3db40078f6a83cb3934088c00f1c95020628e928280ef0a2439240518bfa1c543484015802a26cc0288d810096044403b81e504b60204339930b14820b6a040c25b25a2203c8868081001e389c4e282da83cb4b4495f889d101e44340f382c12d1a389a03bc11100ee068e16792d080ef044401c80770102003c2f286691e9e3f9417a875912b624d45884081806e40c4438900d0bfa3f74817922b101e443470e89c50101044608880dd02224b4440a9141102e21bc01c804b04da068c00785e50cd23f9417a8759050e0e9449a8a9f06ce3bcc3db904283474b4495f889d102a45042da80370a8a12a40f28fdb034640520f2c5b500de079415885fd017a11ac34895b10b3240aa0f2c06f1fca4134afa81e5208604d43db85dd18ad09b601b826d202e404c00786ab202909b6968880f2212205c3fd804b00de09b40078fe529ba0a1c36c842b026a20e4779426da5a24afc44e880f2212205c3fd826d056202f40c7826f0bb60194ad88ef103764102137cffd0d563f82136d2d1102a45042da8fe5209a068e48794dc822304446058f448223044401b81a3022209cc0eccf7b08325782088c037045600e4088800f056221c40ec938900ba3cdc7a6806f234217f410f846b0d2216647a441d9801e588cb1286ab2025044680b8f4f1fca01bc8ab91510fc63bca028c01500a204442da81d91a42342c25892a083b304440e78545031a073c11693f6822304446c092d10d3e38746208c3d054904460888d4b1ade3624685800f0962361c43887250d5e087c6f98d34822300dc0888fdb00ba405c70c800f0962405443887250d5e087c773901925ca4042088c07705364b44407910d10e240c42fe8e1d078a0a547ee902f01031abc8199507043e40aa03bd2d1101e443401c80772092388c7a58fe1001e12c402983c5200e411c9f682950d5e087c0c7894b1eca40fa03bd2d1101e443435a8be7001e389c7a79051078a508420f92a480a3005402884af00ee0202048c25b0c6a0d5c2f24081806e40342a28f4500de455c67c818b22ee16ec4cb4051806e01442da80811a4235bc6be8d8923fa01bc00782b1102a02f46c39141031e57d449b826c8103014401b92d1102a211c81882b1201a16d48d0818f045a0762028c03700a20204b118d7c810300dc96892bf113a5a9cb11805d293e4042028c0371d2e3d3c15c82ea802b00544d980810122014406e8d8080a304446c4800f1b0e1abc35580508223) (ReplayFast.packedGroup 6 0x786965812903c219a2105c043041607ae0f58ffc8417129495d804305d2091c105816d083e0adc96842479cae1a7c72941f99026202c407910d00a607e49ee420b80862db20f5d0df1caa00e45bd40838b4a1dec04141b7848e248a06ecf131c963adc88390be806307ac85f4015802a358c00a81f7006200547ca4031802a00c406e8909001e35347df419385a64d3c27881b725d903760e6819301ba04f423695c527c2277c0a58249099a241c6bc898a8327073403794cd032505ce92392d0825f003c7e040dd8b6a3cb2018c01500620374007812f1c121abc7e286ab1c0e05862fe86f90d161e940a7412f896253747964031825e00c400781611c0600e4007805302e63f043558fbf0bfa08cc357818f26463f120b9c00f022a3f420b0c57302c200e42b98053087604547704031806204f6bb48fc0825f0374007812f041605cc37c846d0279082e00792e502ef3f143578fc082e73f443558fce825f003c097857302c30454704412f8ae6045401c85a7095a1524a5691e51d0604ac1118f8c822b1abc0a740dd8062380c1258fc08063129495d81cc802b00c400a808e81ab0bec6e540bd8d920ab41054023801e365459792c923fe527c9338023031e06945ef81151a6e0a2c03b88ef1ae2348c0a186ca812344340b0408f806e363a00ac015006202f4b118015006202f44d980dd0122023c6218dae811f023c2a28263120e063c06a8d45086a34ba06ad79f1a7648748504091936602f40478d970a8a02440b18dcb0d560b3c6e34091811e094c34c85e71fe1023e0478daf012241f2047c0d5011e0b940978d451af6148c1648dcb11ce13648df9558825f0b946cb8099095e04bc087810b0611043e6a18523021d04be257854505f24f84473851b09b2153445c869f02e5023e06a808f025e35146ad8dc11f0a34ba097ccdd0d3212bc08783031aa1023e6d7808f0d3203fe2578cdd021d023e2a284a527c2023a06ec9b3002a00c405e80ff195602f44d98daf01aa03746d681038216354206ec54504c6035406e81771b5103fe6d780d50a8a1a6407f81bb23420a04156812f00ad03fe06a82b900de029c34c80d510ae03fc7fe8dbf050e1474aac900509b211b48be40ff894a365c13c40d58a8a57a47bd91572a2a241c191818f01fe040c06a84ff04ca34bc6e086631a890996af49157120e063c2a28f7b01fe040ca8a832301aa13fc25782650d3236fc6a1863b1a5909962a2810322ae57a4a8a82651ef5040ea8a806f19f2455c7bd95e9020503fe483818f22ae57a403780990a8a0c546e08d451af612b414380772586372c697814301fd0c568ab95e919ba12bc18d83150a8a5454132c32301aa0994289431b895e455caf48cdd00de02642a2814301fe0c5634c810e81ff013449880fe821f3ff46a18645050e0dac2438c3681ff0c8419184a5021e03fa184cd4900ee3b3a178c2f1060f003c6d64303ad2a175433442fb80ee3512178c6ab03ae36aa177d443010102f64d980bd05de36bc0eb8a3b1b59000e2588dbf0006350a177c00f1b5d05860cc8161010102f64d980bc85db132449042e58b6a35420e0c163060a0b9205ec1c1017905de34f81771a5507062a282cf20f902462368090817b02f40e084af1a4e47f44078d3b2c4e35ca175c2eb1a290ae62a2818d0a8a215c2ac41c1817a1a646d68d73094a070462b863705710bae5bf9788857312bc693803f1a1e0a8c5b041c1894a1a7c0e092bb1b7907062528177257634aa0bbc84b19fe36aa05ec6990179000e878819d101e22e4001809d0e7600041cb83d482e735dcb138d40817b02f46d641618cf2561205ed3e120f9023e483806f01320702018c015017a0ae40b989b300621a6417582b902e626cc0bb85b5136605cc15c808f05d605840a5854505d905de0b0854502ee3daa176c06f014e061c4d089830ba257940a442eb8d3205cc15c808f136605846cb8099095e0baca6e8f6a85d71514a7582f8811f1a6404742539b2e058a06ec0dd120d023e4d98173057205842a285cb10ba19cc047814b1316094c0a441c1838219ba129c545136605840bbc907031e098c129408f80de2d544838099009a5d6401a80dd0cde049404740dd82ee06d406e4161abd23dec19185450ce6455ca8a806f19f2040c06a869902c1035603780992b8a11ac2369533085632e437286df09420354223803482c3151433995e91ef6455c0378cf92a2a040c483818f064612bc27f8513099a5a5485f8f130c763ada081c321064601bc6cb809902fa0bfc91882eb02065714235844508da0582175d231021d0586a998cb902c109962669694821f013459e8513006a13a418095d280631a6401840dd80de48b408782ed011f5714235846d085500c60188545011e0374483818f04a603cc75b84351e2503ce23695c5024a2c943008d9713be03cc26682652866144a129c69f1d6a3da42da813119510706199812501ff11ac3048bd102c103ce23689df15e618d206ec0310a8a063448381bb05dd015e93b875300ad023e018806f1b2e02642a2804d05d60624047846d164a571430080dd0a1e142448381c12866094c07980350442113a079c50f009a11b4017830101fe544c76840dd90ba172c54b408f8a8a00c41758189009a01bc04c867305e2241c0c7838105f600d405f808f1ffa))) (q (ReplayFast.packedGroup 6 0x3c00a89b300e600c4833807f00ba00dc70b906280ff00dc03f81bb0116418203fc1ad0132022c0c7803725a2205c4078ef90ff6442403286af1fd201fc835408b8a6248a473840319366005400f806d00e6003c0458095006212b485f4031801e00c404acd970132003c85b84a318464d3a045c01f00da26cc00a8073011624243558f691c2e42f2045c08b0d56026415891a10376063c48480392cae205c40787fb22121abc78890c91bea01fc04a408b9212022a039d6231cb611f496480172c46447c0d6406d80da007c007902f00e601b470e828b05ee3d12039c06d006e40340368e1d002a007c0369029001e26cc81785db00e60a2c25880392456203c886928b20561abc0ce90331dd6171c20f817503f101ce01c8c5b172617f429885c3244a4d2419584b1078a4a2c14a818f244601cc84286530e5901b601b801f002a01b406e805d035a38b4968800f006e419c258880f221a5a8c94586af20c6063c91b906a81bb005400f806d01ba00dc0079067024f00dc075c6ab20c9037600a801f00da00dc716801f002a01b40d68037001e26cc833828b096248ac407910d2516063c01b8c650072479435785a520d6107c91b8ac920c615b410e406d801e26cc036829b1c9501b64d981d700da03ac007805301ba43147b582f72976529c35a95a71d6e43342d284ed050e254206ec9b303ae1aac7b4807185160bda036c9b303ae003c07581271c96003c0eb806d218a01c41438ffd025a0aa2038c00f197a32ec65b853509624314251922b01e2203c35a80d7221a433406e928b0276063c038412d8826069a036c1d7001e4314007806d0551049e4d981d701d6049c35589b303ae00dc1658053096200e46598caf0c7e0a2c6738903272203c414f829d069604b443141278d56075c036826681d7003c85b808b8d5642d2038c53701365e0caa5805701a60cc493a406d8a6a013c29885c3244a075c20f867d0f4a5ccc284951b129208d45ac401f802a26cc00f806d205204c40fe903101d600dc115847f164a571409384a7011604dc3c28f45034614dc0bd80710add04de23f84a7164a026413981a30a6e0c44250814b045a193c65c8bd1079a04da0d1c03920562f14775408b894e026429885090942193465c93bd21e646843c0859101160842093c12701d700dc01c80eb016f11fc05b413183fa40c48148c0b0262068c00d8c972065068e253806f006e08ac04c8531094228c435190330ef62fc4a4b84ef104904c66058127a05e042c7a240ebabd202ac36483131fb60a544d68ee6816f3dec59295c506460c849d140ab8302104c2e194ca8107171c20f806f2bd23dec67c872f269901b600f81a32061007e00a89b30156007c0d6806d0756017401680370216419a036c3ab006e41a425186f30706128c3798037259601b405b92a10d32020a05bc0370d323a8a036c0370d3241da00fc0ab002a26cc05b801f00da03ac09381299b2e04a2093c0b5024e00c60188b6c824f12bcbdd40eb80da099425180990a62547c6cb94c30c9a14c46cb806f013254544838cb908d614242c888db0f02159a036cd97013211b40758127164a5714a8f85fb00da04c20b6cf6b19523ada09bca3f0cfe28f2036c0991b2e03aca8f846d164a17ec30095c5024e128c2878655115e082c2e084091d99007e05b89b30cae2fac01c801f016a1a645af90c1095a16bc14591e4803f195c03780990a62547c0278907037e06ec965821b003e11ac21585d9166a00d200fc1bb0a6a013caf484a31b2e01bc04c85090b22117c4df806d2f8a50cc00f95e3030902d60278d9700de02647bd8cf92a2a241c191832104ae04dc235842b197254cc01a951f016a14ca09bc59717a504c632a86e1168503ce2368b250bf602646cb80eb2a3e5714af48f7b064604dc32a40b79366287405b8cd703b20ba205bcd9700de026442180b7216e013c2528b47026102de85b806f27c203cc05b4131ad2a2d3c279842b196102ae00a80ab0262093c12581e0826327fc01c803720e238bc394864505461a7c837890320da013c12d84a5050e19a43358ac11fd61df40fa864d16ed02ae0b68015136602ac0988e450a62128c725804f0a6a4ae45b393bd2a3e4c9c48e4131802a05b405589b303a214c409890cb2d2a59846628c4a826300e45f5826325961a7caff8eb502623da2131c5310b86489409485f283a302ac4d990b90962074434f90b483d71a7c86c41d1809e0b3c49881ea815750c44d981d104c61ca4055828b0d560bdc7bf40ab8a62128c02984b108da118c145922b101e44341e280ab052a063c3579661219e12842e092390f520b548fa42638e522b1c29885c30946014c258865708da0a2c915880f221a02ac0c7923b2cc212843a68655089a17eca86424783525e0a0b6c01502da091c127824b806e1ca48344247835a07861d581ec810716b4833808320d505b600a89b302da50c40f087290d562fac86341e19c8a074639490b882db07840e8816c848b1c7c12241d194620744105c59b2195074651884a30efe10541878265258a03ac668803102923adc15f8ca91ed505b685b8263008605b410584c082db169442e816d08261df43f987ef12920742105c24b048d078610584a303c24aec132d0c50d3e432a129ce650d3e397a125c89f1016226c88680390a4d) (q (ReplayFast.packedGroup 6 0x8401b8015087a3e94a8a803329a23324ab74033852a3e2c01e89ad1db9008600f8017002a0084012cfbb26ea3a2473e4021801e3f0c7018b2d1f15007e00b828f03ee005400b80bb0b8a007c20b843d1c0600840be8cc92be605cc442402183f600840ff401f802a005c05d801f004a5efc7e540258d3210f47e18cc925ca57cc13b818b0115007e00b8015039e10f406b801f010e304460786c6803f534400a8017051610f405d8f8b0d323f0c3d285c5095226cc49486ab00da3efc2fe893312aa4c8c95586910d1610748d491b90a1249ccb628a84802f010c03980151366005c012801f192e10f400d8bef2b62430a012c00f004a017401b8c0b20d2325c01b869f0d464202012c01f001e009464b819300663dfc35a8f868067003c00f8025192e064c3518f6e804b10f400d8c9701b23dba00fc025003e501401b800f166600cc01b92428077129c3bd8825292d009629884a7001e007c02e92630f9e170c364925b2386159c1568bf10579007e0078d97094e026429884a1168e210c3348c9720124a7c28481390aba522a00bc9b3002a01cc0218017003e076c6f890be803f007c0ed81ec803f076c00f843d004a3daa00fc01f1ed60c4cb118083120e063c85f8f130a52487476486a31d8d007e00f8f6a804b588c05b401f8096096c0378f7b02fe050c20c8301020e0d9493295c4802f005401b801703b6419a00bc017008600544d9801f00ca00ec6558051087a11fc0e781490296365c8658a33004a061201dc06f014e073c0a493db2a6a204c405882700fa5674005800900aa3adc789803b1a7e05c2032c01f008601cc00a8137002a01cc02197d3007a432c15891a1031e3c4ca9a8817101e204c3fd9109110201945c78ffc80a301448654137afa612bc06b803d085a19147898cbb196e54d440788132ade4f6c40088810dfa14ac5c782051a7e3ff206dc36b051230b200bc04300e600544d9801719d9009603782b10e265bc4af186c2802f14c40d885c323961b24a66925b28a60ab400b8025193e0ce420c925929d9010e0398015136604dc0618059001e010c09d80db02821b446f88df88283003c34f8e5c81b7003c029881f2516063c64b8141279606dc919869f01b64a8473a4141801e1a7c0b5413b8282030a09bc073002a016406194050c2210f423f82f3064d047e28481038dd649cc41b408b896200f4440887f113e4b648c44073802a26cc045800f03b6030c03981e30206003c7b59317217d040e0458015001e00dc0ed9067136600540458073001e030c0f181030562076c01e843d1b2e468436c818f0376181404e943327b6203c40a92bf067644244239141113a047c2da94dd03ba20ac24194e302ba09ba08fcecf25de578c7694103801e030c01b81db00a2419a039c1db00e50146158806f00a24682045c08b003e00544d9811f026e05a409d81030356068ca9a8815257e450444e96a7119e3de20d5c05d197e4b44a6e881509064504b68854e834710f436c842b19564dd475c8bc1007a0274409888108824afc44e88152282203c88488170ff6068c4678ecf1e82069e1b582871859068e04e88131016203c88494dd1efe3b3c7a0892d25f5040e09d8037020641a20c9c43d016d05ae35a90ea8207040c0b4c03d181605ac02e8cbf29ba120c0b4416b827605aca9a92bf113a5a9c860416b8276302c655803d1eda3c542da852302d35b4445f413b895e10b4a9a956f101e4afc44e8ac3098104de09b811e820710f40814137a19612bca6e8f6b006e419caf494bb2d4e42fa08fd0b7217206b408f8137027605ac5f7816882d71a7c7b941698d3e56c4868413b826e047c21e86d90856210c108821305ea012c65595351026209c34f8f731d7a498478c4137823e04dc257885d006504de65586690eb2179417a81372bca1a8c85d4137807a3c3449a8ff6823f00dc08f81d920e1047e01b811518161a7c8364115887a57a4068cc0b016d022e00a808b2172393402c8611087a317c029873d103e0f1414a8169022a3e1c1e880d0822b01649ba873d01863ae414386b502b63a24867408b8da20052010c18f0256571a00fc1db002b007c6b1801f1f2a022c00f8021002a07dc0078fc1136614d408f800f0229047e6cb806f0946026444a951516b21a14658408b802a007c04589b3006e2ff47d686991f562bc4b4a408b9366007c01080150116365c0378535009e026496596952572530c46d951f2f8a14cc191832f023e05aa045cbeb02bd008600f80150042022a098c6ab1c0d00860078fc103ee26ccb8584a324124c64236801700421c7c2258c230355022e00f8e03003e005401b808b039a14d44d9861117d62fec5fe8bf91f5a3eac95c8319054a553c915408b806e022c9db412983025b32045cbeb1f45005600f80151f75007e045801f1b01040eaf480b68117007c045808e81e700dc6ca40b5852a5f32045c01f13660bc404540958ff64424032408b9366005400f8da7011602540948d0e812b36b404a8d0f020636ba04ac0951a1e57a405a40dd85264ba204ac0f31a1d022e00f80151b4e022c6d784b125962fac04a803f014a36b434f8a310c8a0baa04acbeb2141022e00f87291b5d01fe5d480ac80e7003c85b406d870e5d7cae4403194de064a00fc031006e403400f962300d900c600f806d006e) (ReplayFast.packedGroup 6 0x6e0378017001e006c48380a7031e1a9c85c86a7007a027440a88471e2a3db437b85b505a2077200dc023002e006c141800f2afa136400f817d1a8d008e35380168037005c00d8907031e003c9688815108e1a9c00b815b21723db42da926c8037006c00b86a7001e005c21c90c121ee0a3425691e680434afc44e90c12d4e42e200dc0172a2a003c00d94d10d4e007a00dc2950035007e85c93751d71006e00786a725a2203c0ad828d2fae3c52008c89300c9000e001801f002e00540088a311715004600a8017003e004400d81db060d006e0208daf095e369ca828d508023005c04789b3002a005c00f80030022008406181811932469c00d4021887a57a4b1180d08023007c00a80112c4601c2008c003003e005c00a89b3022a00840be80410589000e01b801f002e0054011800f0076008c0088003003e005c00a807100de0ac48e6806d001e54d495f889d03b6126a011c037002e363ca678015002e007c001802300663544028805500e6076c6e54073aa6a4afc44e810b093501466a89535257e227402895b11b81014664b8bae8067004400b80151ae632ac02a4011806600440018017002a533c69d83072a6a0a4c40b880f1aa217846874033802a005c00f8003002200cc6a48d331a1235eca9a819128b2203a019c0332a6a203c88488170ff634ec368828717da3462021c61100b100ce6828b2d1ab5004600f8017002a00440078037006600ee0ed8d9480670ac400791a1031e22b4a9a81db102e203c04a8d42802300dc0118003003e005c00a80110066363c5c5806f002200ec5d8401180a2010c6998d7b00223fe2021c0731a8a010c6e040739b52004469d40519ab635247678d55095e01ca019c0370046007c00b80151366363c5c58d970a62026425384a109de4dec8044023802e369c0118003003e005c00a8051001e030c01b82b1006635c4a9a806f1f0247347fc403380da16d4158800f2a6a205495f9141113a00cc0078037037646842928d9480a3000c00b80510029019628e97c12d1101466a880651b5d010e12095348047000c0c48017003e005402880431aea354c69e8d1103220dac011898c8087010c038c00f01850146001801f002e0054028800f00e2076c6db4071802a005c00f800300a201b4007807103b6350a038c0412a6a076ca828817101e3ff43fd9109034d01b600781db1ab1014601b80431aea34f46c88db9008254d4037836b1a7e29fc4d64043808601446a28065808212bca8240518b6a01446bd80412a6a0dac1439505102e031c4074051885a12bca5984c08087356c6a491dd1d9d00ce0ed95351b6e3e046df4003803e00544d980030066010c02883130185014621e84a709f214dc0ba8c790039006e21e801b1b61010e0198003003e005c00a80431a663fe423384ad0a52003c6bd864525ea208c0288d0905464f32028c00f192e302c38740438066000c00f8017002a26cc09d805f0082010c6a18dbf095a14a44d6836b050e01c2021cc0b00a2010c69d4051801e371c64b8554808712bc0398da88067000c29885c3299e00cc0d4913b048d00ce00a801f00be000c00f8017002a00cc6a18041135a0a5436480c28067003c01985c3050e14c4253843d00b2370c46386112cd211fc56d4033894e0264af492630f9e1b2492d83eb168e470c3d940238702265a001c033003e005423380030186007c8ab8017002a017c0794003802a005c00f803300a2010c011805f0006345a011c015002e007c01989b300a2010c02f80651b96588c01b802280cb005c00a801f00be03fa028c05f1b6d010e061949f2bd2320c06a81db021d00ce00f8017002a010c0288043006601040d2945322ae003c21e80651aea36e46c88287181636d423c860d22250196675800f00ca01b47fc94451a3d01966e08371160d010e019800f008657a405e403380ca003c0198d751b7236cc69e8cd700e714a41b582870c8a1b8a019c43900ca003c019806519ba0104007806d1a8a37044d6836b050e12b4038c0a30dc6203c13a929080db010421691ab1b5101960078daf006e5ea436840559b5e2cb46874051801e54d436892bf1b725e646e04043a9a20082019cd3b2a6a1b444078d1921e23702010d56f0da20dc200fcd63002f008400b8177002e00843dd814f002e0054010801f09b23f04145957c803f007c02192370a62170491287a50cfa005c00a8021017600cc01b843d00a2071c284847f00aa565c12493f080ab26cc02a87770eda040a02ac56b0fd61fbc1ae91a880a319f491b81250f4a1704028953f0efe070c1ef87ee80a314c42e092250f4a19f491b89b300aa1ddc0288fab1bfe01c402e40558ad61fac3f7872f235100ce3dd80170042053c00a9401002e007c00a80210b8e02ec01e89b300661ddc3b68043246e19f43d28933031e047c01b8dff00a608ca028c5090bfa12fa021c017004204f2019c5310b8e15ac2b38495092606bc09e4025894e14dc0bc80f90335008600b800f1f86005c3cb801f802e007c00a8fbb004202ec7968c5f1c0500860078f2d2ed6537200fc017003e222400a8b6d09625dac0078b56803f005c00a801f1f7654d47c08fbc803f007c0108017004a0052010c017003e003c00a802100c24dd4ab793db180e3f0c73e86fd09b612bca688edb0d3e19046224021802e)))) (q (q (ReplayFast.packedGroup 6 0xc01482592972029432b82e3003a0214001802904b252e4007879b1916029404e8079800600a403492d5027e01e400192d5010a0964023865705c60c341098afb005e00ac885840703660b5c1e99078817b0424042406180c2021205bc085001e486a05ac085001e2512036c00f00d900ee01b803b0109015602a8084814f000c2388069010a195c171804511a24fec5d6409d800e000c01480370da24032042c0a7013a1a9c04282250005029e0429707013b02147e0809d0c8e000a04ec085000e40ba042c003014e033404e803700062d140428e2c814f029c04e948700062d140428e48814f02740018b45010a076c701409d8d66001c042800300e202460448f94810b12c42f68003012208ec0ed80030122001c04e80848037073c003801a813b54844594091812207da04ac12b195102460ed8032811f001c47680028117001c9034085800e176a041c2af01de5a82038c0071c3901b60039030806700dc003900c80470cbc150832a802b0cbcb2c40078046003c003806d0129001e0388003002a00a40038023001e022c019846f00d254846028465048a485c2878603012216d404a80852de20ce4b84808324424f0c095808f1ffa05b40c791a10d761a2404e90cc810b008c038808502210276284876f08221fb204ac003004601c4042800f22450246011800f0006005403880291ed5022e03880030046003c0198cc1216d00ce0388032810711bc024951d010501c6001807126a21acc001807100460054a9080850261021e0dd86811cd50216011800f0006021404395212e0e022a047c3f72502590a045c023002a021409740878066021635980850006005411e8022810b00dc25880150109005e4da8016810b17b47d14071802a00dc3598fa2802b000c1ba8014806708c4011401982f658d200ac037004609b400182030112008c00a801904b200cc0eb84730bce45f4963961d09b20bd401b93fd010a374a019c00304060064038854504b21aac04480371c6600cc9e14071802a000c12c80190d56080c044802300e2021ca9093c30122394a043c0030d56006404481f3165200dc71940718112019c5b980731ca500660018375002a000c12c8071006e12c43558203004618fc145801900ba1abc0508817101e1fec88691090e86021c12f82a7016a23ca043cc6d21023bf41538271052a023c750401980ce0062038c0150006080c011807104b2021c9e180910065021e0018259006e12c435580150c7e0a2c045906d0bce097c74f82a7007e5f9a038c00306ea021a019c03300e10246034846f08ca047490b8603048a128c47085352d26053460f802b2c890066024825907e6328c00c8295055e0aac13481472daa2e2431f828b011f00fc481401580060dd400180890046023c01b86ab002a383c719828b00ce017465f86130906451a00ac6ab006e000c01180151fde019c08b4015800612c43558037011e151401182930c26087c02e86af00ce0052047c1ad0117000c01b8b2901d5021e001802300ce049a041c363278501f620f87a50b8a474a039c259165201241f9812d055e0aac65a81472da901962e3808a8047020c0168037087a0194039807d00060194039802318ca0682032c08701060192045c4a302ea14dcb6f94e91d3a51b4b3f9254810f020c8338083000602240f3408380063304011c0370046020a032c43d00f9008e01b802300ca000c21e808900fb1a9c34c80871f55019601181ad00fa0192041c02320d101f60418003005201f404593b50005022e00180832fba00a2043c0030d4e1a7c33d4083804601f402e84af060501f6011802d004607b401b802303cd0196011802c80a31a9c391402380ca008c03990cb00ca008c028830b00e74d94001405180064d94039805100ca008c86f807d03d501ce028800300ca008c039808326ca3e0a041c00301124d94034846f1cca43a40f7846480e7000c9b2807300a20194011819700fb4704001407380064d94001808900a20194011807304a616d4001806908de4ff4095869f21c602440cc85f480e7000c8e0805180a20196001846f00d200a4894924d25be485c8798cf32bf5008e03280030046470408d40238006008c032869923822d7c00191c10516028440788150d56450487282ef1cc101c6034846f22d1019600180690d66195c028866102bd0146001846f00d2001c12c93fd006711bc03484650a12091402495fb09e6084407d815280474d4400140178582168200ad08120ea4b9483681e51df9000e00180150d66005c0f6801700ca014200bc0231b5a008c00b8003002a392c25889af103a4afc9d840178046005c03780332412000cb8380148067000c00a801700460b0caa8846d21d9008e00b84a5001e000c00a92bb04a9006e113902a802f000c817800f0006071400a4003802e1acc00140178036005c183401b802e008c6d74017802e006c02980331059006e00b86b3003501b616186bb01c1006e00d806d002d008e34c801b004636b2036c2c312d1006e007801b1b5e0196353800280c3003c85c4055801e3db200dc01700360932028c0370077003c834401b802e008c00d86bb001e008664b90ce8037005c00d86a7004100ce01e84b1058e0b3446291f880430184007828321724dd466180f11c99006e011801b002e0a0c00780212455) (q (ReplayFast.packedGroup 6 0x1e20a0c091027205040de80a68283050402f80108283014c003910f014d04fe16181328273027409c80c3002251d402140c3814a030a09ec6ad00b10176099805c827304e40199521018e016409dc6ad002104e605280c3013904debaf8387094104ce358814e816b1d7c3b280b480cf019c0144131883e0b0c4d98259194645145e58bc2824b00e43b28154810709643d28083024904be41393f4825b032c04d804d0bbe0c14111820912360852093c4a307610476457811c824b1a2c5e39301045d043e24986530ca24bb422840cf88de01a4232850f242e49749978f3b04a205149e1407f84b20124239917d1eaa097c8fb86350f4a124c579872f265e168cb72956680bb1aa402e40058ce60aec08789e4800312f415180cf05160014000807e8163184415080b0823f0b6c17083dd05d902c655d8949042100360ce833523a20034058411d809e04ca08dc4eb183d04662688220822b084c9ab8216804f009cb0a8c9f032903aea6980fe805b00b434d80ea8007000c9e2411180060722087c0032695043600186768213000cbbd410780062eda081c003191103fe0018ff481f7000c78040f9800631f207ac003193903ce0018c8081e3000c5ea40ef8006429a075c0031b410386001905a81b3000c85740d580063d82068c0031d5503360018fb6818f000c84740bd80063ec205cc003213102de0019096816b000c84e40a78006422a04ec003203502560018eae8123000c752408f80064242046c0031b45022e0018f2a810b000c7b140798006424a038c00318f501b60018c7e80c3000c783405d80063ed202cc003211901560018f5e80a3000c82c40438006414a01dc00318c100de001905e8067000c6cd402d80063582012c0031c7100862e1853102ea58540d48cde803b58a4446882328d1006e00d8259021a181a00dc0692269005600190888023000c7d740079eb2000e001801b011200a40168011003a02140078025016e00dc08c8007008200540108471164a571430084ff008600eca9a880f112600cc2e590c1095a14744ad81d50d7616143ac90cf0f221fac3f7862707ba029a019c007004a00ec00e80030036018c01084710086234459286010bf6571400a8011010a003c01b8119005a02dc32b82e30a1e1424a19923523420a0c9ca83e307ba1aec3db90cf1e2a03d401992b48087001c012802d002202dc042800f2a6a20548a0803b09963ae201dc02d00220182019c72b0eb21bac9de8070805b001c0088085001e00dc00d81190006018c012801d0cae0b8c0108471164a180401980b5005a01144689711041a04ac860919f1e2900b600d8003003a008423895c500662cf40128011016a13fc5928601000e010400a82c3010a129c0078eb9218257dc25688150b0e211c78a86bb0a6e433c3bd802d031e06d4936856f02f63ffa019c085001e00440108033107a0052019c0850cae0b8c00d8011001e00dc08c801d000611c459285fb01325714284805911b5001e0038085001e0044818402da3425c0c0b74025802a000c161802900220152010c0110075006e008802c802b0214008800f1f86004400a8085001e0142008c6a70086008400d8003003a01b423895c509fe009404484af2eca00cc7dd842d2a6a004440740338006006c044801d00da11c459286010bf657140318245010a195c171800f0066143c284805d11a248d4a19939523425e14b8186a31f8a03d439586eb277a1dac038c53b0ead01760128003003602240219765004202147dd80b91cf900ce001801b01123ef2012c6a70036000c00e806d08e2571427f8b250bde010c02e86a300c609140108041178a16bc2168085094e022404c84af0cae0b8c76d8fc50a6e1dec25080250c6e39f48fe8817101e238c449880100661a0c2c08047012a0832036c6a7006e000c30d801a80bb1a9c01b80030036022404c801d010a195c1718fbd1f4630242388b252b8a17ec28488db0d463f1402cc003003a098439586348087000c00d808900521f82019c2950cfe162c8d040218d4e001c00180910037008400d8043003900863538020803b007405e801d00660214007800301121ae47e14051a3de000a019c01d005b00540468084803b1a9c00e8085001e0732010c0151c05007600180890da2007200fc20911b500760018089003701c400ac0850006006c01b8015001e0334834401b810a003c00a8459002a0214007801d0036317c85c8033002a021400786b5004100760168085001e0054001801b003a00a479a401d800601a400a8085001e00740288085002a003c00f4051a26a3db200ec015010a003c7b68085014a195c1718c9700f20072016c085001e00540164033802a02f200dc08500da00560e58003003600540f8401b862e0056052805d0c2201640288003010a0174a75825910aa587417385e50cd2073c02380a50cae0b8c00380150bce4e840198471041a029c31a96e723e615a498287df05b20e6c736801b04d6291a00ac0510006021402e82590bca19a401b81cf008e02940078007235e0b6400a84c9029a1864351820d2bca406202ec09d000e3f7a028c08b00ba000c04780cd00a1023e047809d814a1b42047c0071e8a022e052800300521b4404e8085000e000c01482592972003c3cd84b1011e022c260889d257e47f4747409d810a) (ReplayFast.packedGroup 6 0x11fc52f961b10ee052c0888a388083179433482f5192e1d641d38078807b00ac009808f1816016401e8181234e1a7403c403d9816026407c80f3007a007e02792cb2d2a4ae429a801f022900f607f8287094e022404c831308fe03ec1b58137159500ae009808f007a001c015810b018d00ae009808f007a044c0218007002a022401992d11026202c413802b00820274029847f28c6586c5e0809080a7179c87c84f50006052c0888a34808300ccb4a81c109b2024408880de8057004c0448015007a001c0478113008601bc07c80ff050e00ac252804f2d2a4aec26c805901ce029c42180b080570a1c0198015000e4b4440b87fb013a016c01591dd009603ec0dd8123026a0d9c1008ca6807b004c00a80890066023c01c8041018e014c07f8065007a010c21784b504b900f602980ff00be0274027828b011200cc01c80f91ef6455c12b82fd01f6083c100803c80a70a2c04480330072191434a80592cae1a5c12d8817101e01e43fd837d083e03ec16f9157052a010c13d969906ce49f40534041802a004c044803301f2023c605805900820a1c07f80650f1e014c02140658a3a148c053945701f5014eaf18f7a8083004c6058059002a022407c808f008203fc2098053273e578c6c64053813a11fc5e68acf0122333c744807905e6517c3e14041811200cc01c80a3101e221c585804322ae214407d403d8a46595c40b880f0ff64854a3796f5008500ae0a5811100060e8a009c011011e1a6c008808f018e00ac0098283014200f49b293cf008650dc02c403d81e60044141803d000e028440b87fb225a002ca9183670066529c93e809101f6058c075403d802200a401980390506214cafb8809102e1fec896800b040201ec11c8b4e802700ac063801101f203cc04780a70026001cb4a84d90506039c00a94c30d4a4d9c03c4013814e00ac063801101f203cc047802900665a5414c828300260054a618b1f01fe48ac40b880f0ff65f5c0334013850600e425c851d276657dc00993608057031c0088099011e0274020802b007a0a0cafb88170ff644b4100805300c6011c01a816700c9014e04780110506001c04e80412bee205c3fd952306ce49f407d94d301fe26440298183029604444c24053802203ec029808e807b0044015809d011e029c02d803d00ca011c0208261050657dc40b87fb29fe44b201ec011013a023c01984b9000e010421682832bee4ecc40b85290ff603eca91912d06ce002ca13803c80b7029c04e8159002900ae04e80c70022023c01480330056029c02d84b9008210b414195f72766205c29487fb00cf03ec851952280b70274216808f018e00ac05384b9005200cc00880150a3a4eca015c09d0082004404781b100b61f3c64c80ff22060a644d6802a80b7023c02d801080cb1a8402c405b813a0a0c02980fb29a2000cabe4053813a00548ee80ff2bca1a9403c4031803601da015d78301f5006e00d865700b602a200dc28b0056006c0188033002a014c01c922b102e204c95f88df10160194053806700b2030c354875914c201e2033c07100da02a416189010c2201fa032c28b2456204c40588170ff6237c407803900a601c4036863f01520b0c48096990086075c02c80c3024a1d6c3b180808057006c05482c3120200c40278033051618fc9158817101e1fec03280a70b8656dc6ab802b02ae085a032c887221a00cc02980f3015214d425184bb124656940c780fb2f06026c29b954b06ce034c13e92750026010c400857f08ad006e01880a900ce0dd402c804300360194053807d0d5201e2032c0a9002a18fc145806700b2195cb4c86a9101e01e497481310121006e033805901e60964161890100e6006c07f80910d5200fc03c806525d6020e3f180fa8103443401c805325ba10ec4918013086610c40cf837704f900c632b80a90062016e008947d00861ac403c8161027900c614580f900e201b405482c3006200cc029922b257e016c02c807f83ae4694021405b851648ac409880b102e237c01c8cd9018500f6a538090806318fc145800701f203cc054804f00b600540508817101e1fec8848081014e01fc08b8083006203fc01e80fb021e201a018c25901f203cc054812d2c2603ec01583ad0062010a041c059051602844079109102e1fec07c80f3009e1254249883f01fe00f435480fb00f2032c067808280ff001c31f8015051602844078081014e205c46f825901f203cc32b80a900fe01643548079018a0a9c92e80ff031a127c2498765023a199430f8a54818b0a2c050880f221a02a414a911906ea010a02dc00701f203cc05485351982010c25b805b075a03ec0628873024e13fc048944d08ad031629b800701520294053910f012213b40b240c38c7e0552060c0370d520142054c09d0043008403bc00f018d008603b802100be00440148033047e01642fe80412bde203c88682970182561c0c79323028900860208021000e030c00895ef102e203c3fd910d052217b414b914d28e212ec1b3800b275a029c05489f901f5030e32b80c281830b0c32b813280ef027402180c5013a003c061405d80ba053a01ec0db00ed0086007809d018e024409c8141029200849ba8014804300f402f80112bde203c884910d00a601d401080fb018224640c792370289052609c814780a6529c00341458d62))) (q (ReplayFast.packedGroup 6 0x74016c00100360044007813e8033007c04e400b8032002a004c019001100ae00c805c8053006414740278032053a002c0fd00090096b308c6a804724240024021a876001200fc005003202ea008c0110033006400f801d014d0066002801b011200cc01c80190a52008421784b304b9008601580428033006407d401f8002001400f82c313661afa00cc023000a008400280890056009c9358003005200943c580ff003200b406c80b90ec2502a00cc005004a169400c8236805b00942e88025005203fc05a92a680530014000895f000200ac0168031005200ba018c005001e0b0c4d9808901e233b4738809c805f0014016802b0002003c0448027004a00bc0188037012900c6007803323fa52a440980e11102452c935809c805f00140448033004e39cc028402d800a00ac000800f011200cc0138025005a00bc01880351ce652a401bc6a901a100d606080e0806300dca548094805f021402a86a901a900b6002802b004e0094044960f0b9a08dc551402b800a588c0004029a596008a013c00111560012012c005058626cc00082b10dde367416e4023813a076c00d4021834a47fc000401f800a008c089893901e900660dd926f0562006200dc0770001005e00e81870042005c61a8004802f001400780210176027400b84a324fa1e540bd801e802f001400e800f004206ec00480170036241c23e89d0803701d400980d500aa1ab40454017800a00840dd926f0a7a48a44ae801700360014397925b2875005e002801d004206ec937853d010e003c05d809d121204844fd816f004e0acc15a922912ba009461985d10fda1f2c04b842106a2005c0c691c3009a0412013c3b326ed009601087a5003500860028001037647fa00fc05703720f8c937401d800a0004a4f801b299a01ac03781b1243248fc2e294aa803701e403b86b10021006693e945f1865005e0808150802b01d40a540138066001404c801b002600040078b45021a027400f801501e6007200ac091002a003c00c81cf23fa20548a088170ff6006c00f84d9018e4cd4148801b03be001403180b3001e2d1404e8049021a029c29e81bb010e4734266829509ee1c2c00b401f80361364079801f002a024407d91fd0a4610d401f8020803f00140078b45013a006408680990036308c0488077014e03ec1488afc803b046c25186511285005e31f827b28e60d9c10096ed2e120852009c033000a02240098001001e00261418008802700cc0028089002600942d28033000a006c26c8089003a03fc2768001002a004454d807701421ac4b078817102a01e407d87fb22821e9429185510eb20014b0780fb00c6006c27680012de203cc03b801509e213a404c804511aa007c05f80ed01925974b84818f2786005a012c001006600140318099008a235400d84d90112007407f800f168a027427684e909e20094b78960f004e49cc1828029017a02e401684a11eaa00aa016c01b09da00140318045088a00b404980f7048500b60028089017a0984015c6ad016d00a600d8005001e2d1404e84f100c6026402288d509d2136427680272de20284aac8817102a148c3fd914100c2154c3ac801f01925c2408c40278206041c2919558804b00cc00d84d9000a003c5a2809d09da005407380a6803b007401940239b2e00ea00ec01d000a018c1c58b6b0006006409e80c6803b00740024013813a2d1400780128043556c40981d3025d007ebe280350dd608047bb80e88037001400d801d8002003c5a2809c8037006ca16805880375a540638005011204ea000c001003d006600280890021003692d800480171adc35480cc800b000401240038002003c00f4001800200cc43a801a8003006c001809d000200740634003800a000c0488259165a588407f400985160332002c01b03960042001c023013a47f4407910d0062023c25e80d7014a002c00a84f5000600149a182a3006602b400482590041002e0068007004602748fe880f221a205c3fd8031011e12f459682a30c8a03fc05680af0016063c0c8827f01f60d9c00c40238046009c019801da79e0164018808f26ca00740214027801a051a011c0c700620004047400d8062023c151800d003700c4047400d801a12f48fc944b10390036019802900360034947809c8037003400d8673004e031c04e80330af2526a00dc0c70036023a006c00d00650086a9a8813104e00fc270821901c90036014802b04b203cc02f80c7058626cc25e843d007e035c61794b900f20084253822908ea01a496a812b054623cc01782072216101c32282d707d2552c07d9181135a003426c80ff0252029a010c229002a10f406b8003008e30bc0798021007e029423a851f26be01a4053888325aa008c414812b01c6460407d809b023d00ae21e8021011d009e014802d0119007e012808f002600ac00f80c7004e042c00340278c7203e4079803d01fe02ac0c080a700be0274145804100864b2c2178091249e03ec29b81a5004d010605580a701f23dec8ab890701f6063c961809105fe050c276958a807b0224019803900be027401e80432596024406e8697101e01e4443841f03d22c2c07d8059135a096c1d7403d811200cc01c91570106545200fc02b0026023c01e80990112044c021806f1462001c01980f901e603fc143922b102e21bc020801f000e) (q (ReplayFast.packedGroup 3 0x4c00281cf001a005401680171305000600480070002007400780268013006c35880108007000c0058005002a002401189848013003400340038006006400f801d00062fac004401f8016000407c80f3004a00848a7400b803e002c00e80030011007e0018019003e453a011c011050a006a010c07508f9007e2398032801b0424002c0050086000c00f809d001a008c000400d80220164356801a8017004c0034009805603bc0058026800b0004008802f000e004c01c8009013e205c3fd800f003e0274949800f0096006c07c80f300b21ac403c810f0052003492e8005052a008428a84c728e500260078008805f) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41681 : (runProg 6 (evenMask 217) (s41681,get4 s41681 0) p41681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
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
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h14 h21 h36 h38 h44 h56 h72 h82 h85 h86 h103 h104 h108 h114
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s41681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3340,(R (R Z7717 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z830,(R (R (R Z4849 u8 8) u36 36) u72 72),Z830,Z830⟩,⟨Z1631,(R Z6463 u104 104),Z1631,Z1631⟩,⟨Z2630,(R Z7110 u104 104),Z2630,Z2630⟩⟩,⟨⟨Z175,Z3635,Z7793,Z175⟩,⟨(R u21 Z1097 21),(R Z5125 u14 14),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1878 37),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2824,Z7234,Z2824,Z2824⟩⟩,⟨⟨Z507,Z3863,Z507,Z507⟩,⟨(R u82 Z1347 82),(R Z5854 u114 114),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2188,Z6712,Z2188,Z2188⟩,⟨(R u121 Z2973 121),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z713,(R Z4684 u114 114),Z713,Z713⟩,⟨(R Z1494 u85 85),Z6189,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2398,(R (R Z6841 u44 44) u108 108),Z2398,Z2398⟩,⟨Z3201,Z7485,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3386,(R Z7744 u104 104),(R u65 Z24 65)⟩,⟨(R u27 Z954 27),(R (R Z4884 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1653,Z6509,Z1653,Z1653⟩,⟨Z2662,Z7132,Z2662,Z2662⟩⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u14 14) u38 38),Z3692,(R Z7809 u104 104),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u14 14) u38 38)⟩,⟨(R u21 Z1163 21),(R (R Z5156 u14 14) u36 36),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z6626 u104 104),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u56 Z2866 56),Z7261,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u91 Z554 91),(R (R (R Z3980 u8 8) u14 14) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),Z5969,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2284 37),Z6754,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3052,Z7391,Z3052,Z3052⟩⟩,⟨⟨Z750,(R (R (R Z4761 u8 8) u14 14) u72 72),Z750,Z750⟩,⟨(R Z1521 u14 14),Z6226,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R Z2433 u103 103),(R Z6860 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3240,(R Z7652 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3465,Z7760,(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1011 u18 18),(R (R Z5058 u14 14) u86 86),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6543 u44 44) u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u37 Z2712 37),(R Z7150 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3750,(R (R Z7825 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R Z1200 u85 85),Z5409,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6646 u44 44) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2916 57),Z7282,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z602,(R (R Z4024 u8 8) u72 72),Z602,Z602⟩,⟨(R u27 Z1397 27),Z6008,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),Z6775,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3118 57),Z7442,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z770,(R (R (R Z4789 u8 8) u36 36) u72 72),Z770,Z770⟩,⟨Z1549,Z6278,Z1549,Z1549⟩,⟨Z2464,Z6876,Z2464,Z2464⟩,⟨Z3270,(R (R Z7670 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z113,Z3568,(R (R Z7776 u44 44) u108 108),Z113⟩,⟨(R u82 Z1031 82),(R (R Z5093 u14 14) u86 86),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1801,(R Z6572 u104 104),Z1801,Z1801⟩,⟨(R u56 Z2768 56),Z7168,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z482 u14 14),Z3823,Z7842,(R Z482 u14 14)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R Z5472 u36 36) u86 86),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z2135,Z6673,Z2135,Z2135⟩,⟨(R u121 Z2940 121),Z7340,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4160 u14 14),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1429 91),(R (R Z6141 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2371,(R Z6821 u104 104),Z2371,Z2371⟩,⟨Z3174,(R Z7465 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z804,(R (R (R Z4812 u8 8) u72 72) u86 86),Z804,Z804⟩,⟨(R u91 Z1586 91),Z6329,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2544,Z7056,Z2544,Z2544⟩,⟨Z3297,Z7693,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,Z7728,(R u1 Z9 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z4857 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1641,(R (R Z6468 u44 44) u108 108),Z1641,Z1641⟩,⟨Z2642,Z7115,Z2642,Z2642⟩⟩,⟨⟨Z183,Z3644,(R (R (R Z7797 u44 44) u104 104) u108 108),Z183⟩,⟨(R u21 Z1104 21),(R (R Z5132 u14 14) u114 114),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1883 37),(R Z6608 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2850,(R (R Z7241 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z511,Z3875,Z511,Z511⟩,⟨(R u82 Z1353 82),Z5918,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2207,Z6737,Z2207,Z2207⟩,⟨(R u121 Z2979 121),(R Z7375 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z721 u70 70),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1499 u85 85),Z6200,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2406,Z6846,Z2406,Z2406⟩,⟨Z3207,Z7634,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,(R (R Z7748 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u91 Z970 91),(R (R (R Z4889 u8 8) u72 72) u114 114),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1657,Z6519,Z1657,Z1657⟩,⟨Z2683,Z7136,Z2683,Z2683⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3712,(R Z7813 u104 104),(R (R Z321 u5 5) u8 8)⟩,⟨Z1180,(R Z5171 u14 14),Z1180,Z1180⟩,⟨(R (R Z1957 u70 70) u104 104),(R (R Z6630 u44 44) u108 108),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨(R u56 Z2870 56),(R Z7268 u104 104),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z560,(R (R (R Z3990 u8 8) u72 72) u86 86),Z560,Z560⟩,⟨(R u91 Z1384 91),Z5990,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),Z6758,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3076 u44 44),Z7397,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z754,(R (R (R Z4766 u8 8) u14 14) u72 72),Z754,Z754⟩,⟨Z1527,Z6245,Z1527,Z1527⟩,⟨Z2438,(R (R Z6864 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3247,Z7656,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3508,Z7764,(R u65 Z65 65)⟩,⟨(R Z1015 u18 18),(R Z5072 u14 14),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R Z1759 u114 114),Z6552,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7154 u44 44) u108 108),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3757,(R (R Z7829 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u56 Z1208 56),(R Z5443 u86 86),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u57 Z2074 57),(R (R Z6650 u44 44) u108 108),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2927 57),Z7291,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z612,(R (R Z4038 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1401 27),Z6016,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2341,Z6782,Z2341,Z2341⟩,⟨(R u121 Z3137 121),Z7448,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z774,(R (R (R Z4799 u8 8) u72 72) u86 86),Z774,Z774⟩,⟨Z1553,Z6289,Z1553,Z1553⟩,⟨(R (R Z2482 u104 104) u108 108),Z6880,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u56 Z3275 56),Z7674,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R (R Z7780 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1035,(R (R Z5099 u14 14) u86 86),Z1035,Z1035⟩,⟨Z1815,Z6582,Z1815,Z1815⟩,⟨(R (R (R Z2801 u86 86) u114 114) u120 120),Z7178,(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R (R Z2801 u86 86) u114 114) u120 120)⟩⟩,⟨⟨Z486,Z3830,Z7846,Z486⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5710 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2152,Z6686,Z2152,Z2152⟩,⟨(R u121 Z2944 121),(R Z7354 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z666,(R Z4188 u14 14),Z666,Z666⟩,⟨(R u21 Z1449 21),Z6145,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2377,Z6825,Z2377,Z2377⟩,⟨Z3180,(R (R Z7470 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨Z810,(R (R Z4823 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1596 91),Z6339,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2563 u18 18),Z7064,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3306,(R (R Z7698 u44 44) u108 108),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,Z7736,(R u1 Z16 1)⟩,⟨(R (R (R u82 Z931 82) u86 86) u114 114),(R (R (R (R Z4862 u8 8) u36 36) u72 72) u114 114),(R (R (R u82 Z931 82) u86 86) u114 114),(R (R (R u82 Z931 82) u86 86) u114 114)⟩,⟨Z1645,Z6483,Z1645,Z1645⟩,⟨Z2647,(R (R Z7121 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R Z190 u72 72),Z3663,(R (R (R Z7801 u44 44) u104 104) u108 108),(R Z190 u72 72)⟩,⟨(R u6 Z1111 6),(R Z5141 u14 14),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z1891 101),(R Z6615 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7252,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3881,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1367 27),Z5946,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2217 u108 108),Z6742,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7379 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z726,(R (R (R (R Z4753 u8 8) u14 14) u72 72) u86 86),Z726,Z726⟩,⟨Z1504,(R Z6204 u104 104),Z1504,Z1504⟩,⟨Z2415,Z6850,Z2415,Z2415⟩,⟨Z3211,Z7643,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3436,(R (R Z7752 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),(R (R Z4903 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6524,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2696 u114 114) u120 120),Z7140,(R (R Z2696 u114 114) u120 120),(R (R Z2696 u114 114) u120 120)⟩⟩,⟨⟨(R Z326 u5 5),Z3718,(R Z7817 u104 104),(R Z326 u5 5)⟩,⟨Z1184,(R Z5190 u14 14),Z1184,Z1184⟩,⟨(R u37 Z1962 37),(R (R Z6638 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2874 56),(R (R Z7272 u44 44) u108 108),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z576,(R (R Z4002 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1389 91),(R Z5997 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),Z6767,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3099 u108 108),Z7429,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z759,(R (R (R Z4774 u8 8) u36 36) u72 72),Z759,Z759⟩,⟨Z1533,(R Z6261 u104 104),Z1533,Z1533⟩,⟨Z2445,(R (R Z6868 u44 44) u108 108),Z2445,Z2445⟩,⟨Z3258,(R Z7661 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z88,Z3517,Z7768,Z88⟩,⟨Z1021,(R Z5081 u14 14),Z1021,Z1021⟩,⟨(R Z1763 u114 114),Z6561,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u101 Z2738 101),Z7158,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3778,Z7833,(R u65 Z447 65)⟩,⟨(R u56 Z1219 56),(R Z5457 u86 86),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u121 Z2100 121),Z6658,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2932 121),Z7303,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4048 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1421 91),Z6026,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z6786 u44 44) u108 108),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z3144 121),Z7452,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z783,(R (R (R (R Z4803 u8 8) u36 36) u72 72) u86 86),Z783,Z783⟩,⟨(R u27 Z1565 27),(R Z6317 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7043,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u56 Z3279 56),Z7679,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7785,(R u65 Z129 65)⟩,⟨(R u21 Z1051 21),(R Z5104 u14 14),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1854,Z6590,Z1854,Z1854⟩,⟨(R (R (R Z2805 u86 86) u114 114) u120 120),(R (R Z7195 u44 44) u108 108),(R (R (R Z2805 u86 86) u114 114) u120 120),(R (R (R Z2805 u86 86) u114 114) u120 120)⟩⟩,⟨⟨Z492,Z3840,Z492,Z492⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5750,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2163,Z6692,Z2163,Z2163⟩,⟨(R u57 Z2948 57),Z7359,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z698,Z4512,Z698,Z698⟩,⟨(R u21 Z1461 21),Z6154,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2381,Z6830,Z2381,Z2381⟩,⟨Z3192,Z7474,Z3192,Z3192⟩⟩,⟨⟨Z819,(R (R Z4831 u8 8) u72 72),Z819,Z819⟩,⟨Z1606,Z6345,Z1606,Z1606⟩,⟨Z2600,Z7073,Z2600,Z2600⟩,⟨(R Z3315 u120 120),Z7702,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,Z7740,(R u65 Z20 65)⟩,⟨(R (R (R u82 Z935 82) u86 86) u114 114),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R (R u82 Z935 82) u86 86) u114 114),(R (R (R u82 Z935 82) u86 86) u114 114)⟩,⟨Z1649,(R (R Z6505 u44 44) u108 108),Z1649,Z1649⟩,⟨(R u56 Z2652 56),Z7128,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3670,(R Z7805 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1152 21),(R (R (R Z5151 u14 14) u36 36) u114 114),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1899 101),(R Z6621 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2862 56),Z7256,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3974 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1376 27),Z5960,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2222,Z6746,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7384,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z733,(R (R (R Z4757 u8 8) u14 14) u72 72),Z733,Z733⟩,⟨Z1511,Z6221,Z1511,Z1511⟩,⟨Z2427,Z6855,Z2427,Z2427⟩,⟨Z3234,Z7647,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3446,Z7756,(R u6 (R u1 Z36 1) 6)⟩,⟨Z989,(R (R Z4956 u36 36) u86 86),Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6536,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2703 37),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3742,(R (R Z7821 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1196 u85 85),(R (R Z5376 u36 36) u114 114),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1972 37),(R (R Z6642 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2878 56),(R (R Z7276 u44 44) u108 108),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1393 91),(R (R Z6002 u44 44) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),(R Z6771 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3103 u108 108),Z7435,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z764,(R (R (R Z4784 u8 8) u72 72) u86 86),Z764,Z764⟩,⟨Z1542,(R (R Z6265 u44 44) u108 108),Z1542,Z1542⟩,⟨Z2455,Z6872,Z2455,Z2455⟩,⟨Z3263,(R Z7665 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3525,(R Z7772 u104 104),(R u1 Z99 1)⟩,⟨(R u82 Z1027 82),(R (R Z5089 u14 14) u86 86),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1788 u36 36),Z6568,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2754 56),Z7162,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z463,Z3786,Z7837,Z463⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R Z5466 u36 36) u86 86),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2117,Z6666,Z2117,Z2117⟩,⟨(R u121 Z2936 121),(R Z7335 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),(R Z4144 u14 14),(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u91 Z1425 91),Z6130,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2365,Z6790,Z2365,Z2365⟩,⟨Z3158,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R (R (R Z4807 u8 8) u72 72) u86 86) u114 114),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u27 Z1572 27),(R (R Z6322 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2525 121),Z7047,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3291,Z7685,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3619,Z7789,(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5116 u14 14),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1867 u104 104),Z6598,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 Z2810 56),Z7228,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z499,Z3859,Z499,Z499⟩,⟨(R Z1329 u18 18),(R (R Z5774 u36 36) u114 114),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2167 u108 108),Z6697,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2952 57),(R (R Z7363 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z704,(R (R Z4568 u36 36) u114 114),Z704,Z704⟩,⟨Z1476,Z6166,Z1476,Z1476⟩,⟨Z2388,Z6836,Z2388,Z2388⟩,⟨Z3197,Z7481,Z3197,Z3197⟩⟩,⟨⟨Z826,(R (R (R Z4843 u8 8) u72 72) u114 114),Z826,Z826⟩,⟨Z1621,Z6457,Z1621,Z1621⟩,⟨Z2621,Z7080,Z2621,Z2621⟩,⟨Z3322,(R (R Z7713 u44 44) u108 108),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,Z7719,(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4851 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1634,(R (R Z6465 u44 44) u108 108),Z1634,Z1634⟩,⟨Z2632,(R (R Z7111 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨Z176,Z3637,Z7794,Z176⟩,⟨(R u21 (R u6 Z1098 6) 21),(R Z5127 u14 14),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u37 Z1879 37),(R Z6605 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2832,Z7235,Z2832,Z2832⟩⟩,⟨⟨Z508,Z3866,Z508,Z508⟩,⟨(R u82 Z1348 82),Z5874,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2193 u44 44),Z6731,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2975 121),(R Z7372 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z716,(R (R (R Z4733 u8 8) u14 14) u72 72),Z716,Z716⟩,⟨(R Z1495 u85 85),Z6190,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2401,Z6843,Z2401,Z2401⟩,⟨Z3202,Z7486,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3390,(R Z7745 u104 104),(R u65 Z25 65)⟩,⟨(R u27 Z956 27),(R (R Z4886 u8 8) u72 72),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1654,Z6510,Z1654,Z1654⟩,⟨(R u56 Z2665 56),Z7133,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u14 14) u38 38),Z3696,(R Z7810 u104 104),(R (R (R u6 (R Z272 u5 5) 6) u14 14) u38 38)⟩,⟨(R u21 Z1164 21),(R Z5158 u14 14),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1936 101),(R Z6627 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2867 56),Z7262,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3982 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),Z5984,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),Z6755,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3073 u44 44),Z7392,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z751,(R (R (R (R Z4762 u8 8) u14 14) u72 72) u114 114),Z751,Z751⟩,⟨(R Z1524 u14 14),Z6229,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R Z2434 u103 103),(R Z6861 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3241,(R (R Z7653 u44 44) u108 108),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3469,Z7761,(R u1 Z44 1)⟩,⟨(R Z1012 u18 18),(R (R Z5063 u14 14) u36 36),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R Z1737 u38 38),(R (R Z6544 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2714 37),(R Z7151 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3752,(R (R Z7826 u44 44) u108 108),(R u1 Z417 1)⟩,⟨Z1201,(R Z5431 u86 86),Z1201,Z1201⟩,⟨Z2064,(R (R Z6647 u44 44) u108 108),Z2064,Z2064⟩,⟨(R u57 Z2918 57),Z7285,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z603,(R (R (R Z4026 u8 8) u72 72) u114 114),Z603,Z603⟩,⟨(R u27 Z1398 27),Z6009,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,Z6776,Z2325,Z2325⟩,⟨(R u57 Z3124 57),(R Z7445 u104 104),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z771,(R (R (R Z4793 u8 8) u72 72) u114 114),Z771,Z771⟩,⟨(R Z1550 u86 86),Z6282,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2465,Z6877,Z2465,Z2465⟩,⟨Z3271,(R (R Z7671 u44 44) u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3570,(R (R Z7777 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1032,(R (R Z5095 u14 14) u86 86),Z1032,Z1032⟩,⟨(R Z1812 u103 103),(R (R Z6574 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2771,Z7169,Z2771,Z2771⟩⟩,⟨⟨Z483,Z3824,Z7843,Z483⟩,⟨Z1254,(R Z5544 u36 36),Z1254,Z1254⟩,⟨(R Z2140 u44 44),Z6674,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2941 121),Z7344,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z647,(R Z4164 u14 14),Z647,Z647⟩,⟨(R u91 Z1430 91),(R (R Z6142 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2374,(R (R Z6822 u44 44) u108 108),Z2374,Z2374⟩,⟨Z3175,(R Z7467 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z806,(R (R (R Z4816 u8 8) u36 36) u72 72),Z806,Z806⟩,⟨(R u91 Z1590 91),Z6333,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2547,Z7058,Z2547,Z2547⟩,⟨Z3300,Z7694,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3353,(R Z7733 u104 104),(R u1 Z10 1)⟩,⟨(R u82 Z911 82),(R (R Z4858 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1642,Z6469,Z1642,Z1642⟩,⟨Z2644,Z7116,Z2644,Z2644⟩⟩,⟨⟨Z187,Z3645,(R (R (R Z7798 u44 44) u104 104) u108 108),Z187⟩,⟨(R u21 (R u6 Z1105 6) 21),(R Z5135 u14 14),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u37 Z1885 37),(R Z6609 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7248,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,⟨Z1356,(R Z5922 u104 104),Z1356,Z1356⟩,⟨Z2209,Z6738,Z2209,Z2209⟩,⟨(R u121 Z2982 121),(R Z7376 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4744 u8 8) u72 72),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1500,(R Z6201 u104 104),Z1500,Z1500⟩,⟨Z2407,Z6847,Z2407,Z2407⟩,⟨Z3208,(R (R Z7636 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,(R (R Z7749 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u91 Z971 91),(R (R (R Z4891 u8 8) u72 72) u114 114),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1658,Z6520,Z1658,Z1658⟩,⟨Z2693,(R Z7137 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3713,(R Z7814 u104 104),(R (R Z322 u5 5) u8 8)⟩,⟨Z1181,(R Z5175 u14 14),Z1181,Z1181⟩,⟨(R u37 Z1959 37),(R (R Z6632 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2871 56),(R Z7269 u104 104),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z565,(R (R (R Z3992 u8 8) u72 72) u86 86),Z565,Z565⟩,⟨(R u91 Z1385 91),Z5993,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2294 37),Z6760,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3089,(R Z7426 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z755,(R (R (R Z4767 u8 8) u14 14) u72 72),Z755,Z755⟩,⟨Z1529,Z6249,Z1529,Z1529⟩,⟨Z2439,(R (R Z6865 u44 44) u108 108),Z2439,Z2439⟩,⟨Z3251,Z7657,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3509,Z7765,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1016 82),(R (R Z5073 u14 14) u86 86),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1760,Z6554,Z1760,Z1760⟩,⟨(R u101 Z2729 101),(R (R Z7155 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3762,(R (R Z7830 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R u56 Z1210 56),(R (R Z5444 u36 36) u86 86),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u57 Z2076 57),(R (R Z6651 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2929 57),Z7292,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4040 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1402 27),Z6018,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2350 u38 38),Z6783,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3138 121),Z7449,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z775,(R (R (R Z4800 u8 8) u72 72) u86 86),Z775,Z775⟩,⟨(R u27 Z1554 27),Z6290,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6881,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3276,Z7675,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3598,(R (R Z7781 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1040,(R (R Z5100 u14 14) u86 86),Z1040,Z1040⟩,⟨(R Z1817 u103 103),Z6586,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2802 u86 86) u114 114) u120 120),(R Z7180 u104 104),(R (R (R Z2802 u86 86) u114 114) u120 120),(R (R (R Z2802 u86 86) u114 114) u120 120)⟩⟩,⟨⟨Z488,Z3833,Z7848,Z488⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5732 u114 114),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2160,Z6688,Z2160,Z2160⟩,⟨(R u121 Z2945 121),(R (R Z7355 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z668,(R Z4292 u114 114),Z668,Z668⟩,⟨(R u21 Z1455 21),Z6146,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2378,Z6826,Z2378,Z2378⟩,⟨Z3186,(R (R Z7471 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z813,(R (R Z4826 u8 8) u72 72),Z813,Z813⟩,⟨(R u91 Z1597 91),Z6341,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2564 u18 18),Z7070,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨(R Z3311 u120 120),Z7699,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3375,Z7737,(R u1 Z17 1)⟩,⟨(R (R (R u82 Z932 82) u86 86) u114 114),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R (R u82 Z932 82) u86 86) u114 114),(R (R (R u82 Z932 82) u86 86) u114 114)⟩,⟨Z1646,Z6488,Z1646,Z1646⟩,⟨(R u56 Z2648 56),Z7122,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z191,Z3665,(R (R (R Z7802 u44 44) u104 104) u108 108),Z191⟩,⟨(R u6 Z1115 6),(R Z5145 u14 14),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1892 101),(R Z6616 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2858 u103 103),Z7253,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u27 Z528 27),Z3883,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1368 27),Z5950,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2219 u108 108),Z6743,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7380 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z728,(R (R (R Z4754 u8 8) u14 14) u72 72),Z728,Z728⟩,⟨Z1505,(R (R Z6205 u44 44) u108 108),Z1505,Z1505⟩,⟨Z2418,Z6851,Z2418,Z2418⟩,⟨Z3219,(R Z7644 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3437,(R (R Z7753 u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R u91 Z980 91),(R (R Z4911 u14 14) u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6525,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2698 u120 120),Z7141,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z343,Z3719,(R (R Z7818 u44 44) u108 108),Z343⟩,⟨Z1193,(R Z5211 u86 86),Z1193,Z1193⟩,⟨(R u37 Z1969 37),(R (R Z6639 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2875 56),(R (R Z7273 u44 44) u108 108),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z579,(R (R Z4004 u8 8) u72 72),Z579,Z579⟩,⟨(R u91 Z1390 91),(R Z5998 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),Z6768,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3100,Z7430,Z3100,Z3100⟩⟩,⟨⟨Z760,(R (R Z4776 u8 8) u72 72),Z760,Z760⟩,⟨Z1536,(R Z6262 u104 104),Z1536,Z1536⟩,⟨Z2449,Z6869,Z2449,Z2449⟩,⟨Z3259,(R Z7662 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,(R (R (R Z7769 u44 44) u104 104) u108 108),(R u1 Z89 1)⟩,⟨Z1022,(R Z5085 u14 14),Z1022,Z1022⟩,⟨Z1765,Z6562,Z1765,Z1765⟩,⟨(R u101 Z2740 101),Z7159,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3780,Z7834,(R u65 Z450 65)⟩,⟨(R Z1222 u8 8),(R Z5461 u86 86),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2102 121),Z6659,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2933 121),Z7304,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4052 u14 14),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1422 91),Z6028,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2355 u14 14) u38 38),Z6787,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u121 Z3149 121),(R Z7453 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z784,(R (R (R Z4804 u8 8) u72 72) u86 86),Z784,Z784⟩,⟨(R u27 Z1566 27),(R Z6319 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),Z7044,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u56 Z3281 56),Z7680,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,Z7786,(R u65 Z130 65)⟩,⟨(R u21 Z1053 21),(R (R Z5109 u14 14) u114 114),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1860,Z6591,Z1860,Z1860⟩,⟨Z2806,Z7198,Z2806,Z2806⟩⟩,⟨⟨Z495,Z3841,Z495,Z495⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5751,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2164 u108 108),Z6694,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2949 57),Z7360,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z700,Z4526,Z700,Z700⟩,⟨(R u21 Z1462 21),Z6156,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2382,(R (R Z6832 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3193,Z7475,Z3193,Z3193⟩⟩,⟨⟨Z822,(R (R Z4838 u8 8) u72 72),Z822,Z822⟩,⟨Z1609,Z6348,Z1609,Z1609⟩,⟨Z2606,(R (R Z7075 u44 44) u108 108),Z2606,Z2606⟩,⟨(R Z3316 u120 120),Z7703,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u65 Z21 65)⟩,⟨Z936,(R (R Z4876 u8 8) u72 72),Z936,Z936⟩,⟨Z1650,(R (R Z6506 u44 44) u108 108),Z1650,Z1650⟩,⟨(R u56 Z2654 56),(R Z7129 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3689,(R Z7806 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1158,(R (R Z5152 u14 14) u36 36),Z1158,Z1158⟩,⟨(R u101 Z1901 101),(R Z6622 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2863 56),(R Z7257 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3976 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),Z5961,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,Z6747,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7387,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z737,(R (R (R (R Z4758 u8 8) u14 14) u36 36) u72 72),Z737,Z737⟩,⟨Z1513,Z6223,Z1513,Z1513⟩,⟨(R Z2429 u103 103),(R (R (R Z6856 u44 44) u104 104) u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3236,Z7648,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3447,Z7757,(R u1 Z37 1)⟩,⟨Z995,(R Z4957 u86 86),Z995,Z995⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6538 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2706 37),(R Z7146 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3743,(R (R Z7822 u44 44) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1197 u85 85),(R Z5377 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1973 37),(R (R Z6643 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2879 56),(R (R Z7277 u44 44) u108 108),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z592,(R (R Z4016 u8 8) u72 72),Z592,Z592⟩,⟨Z1394,(R (R Z6004 u44 44) u108 108),Z1394,Z1394⟩,⟨(R u101 Z2316 101),(R (R Z6772 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3105,(R (R Z7437 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z765,(R (R Z4785 u8 8) u72 72),Z765,Z765⟩,⟨Z1545,(R (R Z6266 u44 44) u108 108),Z1545,Z1545⟩,⟨(R Z2458 u44 44),Z6873,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3264,(R (R Z7667 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,(R Z7773 u104 104),(R u1 Z101 1)⟩,⟨(R u82 Z1028 82),(R (R Z5090 u14 14) u86 86),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z1789 u36 36),(R Z6569 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u56 Z2755 56),Z7163,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z475,Z3787,Z7838,Z475⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z5467 u36 36) u86 86) u114 114),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨Z2122,Z6668,Z2122,Z2122⟩,⟨(R u121 Z2937 121),(R (R Z7336 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R (R Z4150 u14 14) u36 36),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u91 Z1426 91),Z6133,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2366,Z6791,Z2366,Z2366⟩,⟨Z3166,(R Z7462 u104 104),Z3166,Z3166⟩⟩,⟨⟨(R Z800 u14 14),(R (R (R Z4808 u8 8) u72 72) u86 86),(R Z800 u14 14),(R Z800 u14 14)⟩,⟨(R u91 Z1580 91),(R (R Z6323 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),Z7049,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3293,Z7688,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3620,Z7790,(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z5117 u14 14) u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1868 u108 108),(R (R (R Z6601 u44 44) u104 104) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2811 56),(R Z7230 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z501,Z3860,Z501,Z501⟩,⟨(R Z1331 u18 18),(R (R Z5776 u36 36) u114 114),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2168,Z6698,Z2168,Z2168⟩,⟨(R u57 Z2953 57),Z7365,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z707,(R Z4572 u36 36),Z707,Z707⟩,⟨Z1477,Z6170,Z1477,Z1477⟩,⟨Z2389,Z6837,Z2389,Z2389⟩,⟨Z3198,Z7482,Z3198,Z3198⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4844 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1622,Z6459,Z1622,Z1622⟩,⟨Z2623,Z7081,Z2623,Z2623⟩,⟨Z3326,(R (R Z7714 u44 44) u108 108),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3343,Z7723,(R u1 Z6 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4852 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1635,(R (R Z6466 u44 44) u108 108),Z1635,Z1635⟩,⟨Z2639,Z7112,Z2639,Z2639⟩⟩,⟨⟨Z181,Z3641,Z7795,Z181⟩,⟨(R u21 Z1099 21),(R Z5129 u14 14),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1880 37),(R Z6606 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2845,Z7236,Z2845,Z2845⟩⟩,⟨⟨Z509,Z3868,Z509,Z509⟩,⟨(R u82 Z1350 82),Z5887,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R Z2194 u44 44),Z6733,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2976 121),(R Z7373 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z718 u70 70),(R (R (R Z4736 u8 8) u72 72) u86 86),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1496,Z6196,Z1496,Z1496⟩,⟨Z2403,Z6844,Z2403,Z2403⟩,⟨Z3204,Z7487,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3407,(R Z7746 u104 104),(R u65 Z26 65)⟩,⟨(R u91 Z964 91),(R (R Z4887 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1655,Z6517,Z1655,Z1655⟩,⟨Z2681,Z7134,Z2681,Z2681⟩⟩,⟨⟨Z300,Z3707,(R Z7811 u104 104),Z300⟩,⟨Z1167,(R Z5163 u14 14),Z1167,Z1167⟩,⟨(R u101 Z1937 101),(R Z6628 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 Z2868 56),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3984 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),Z5985,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2287 37),(R Z6756 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3074,Z7393,Z3074,Z3074⟩⟩,⟨⟨Z752,(R (R (R Z4763 u8 8) u14 14) u72 72),Z752,Z752⟩,⟨(R Z1525 u14 14),Z6230,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2435,(R Z6862 u104 104),Z2435,Z2435⟩,⟨Z3245,Z7654,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3470,Z7762,(R u65 Z63 65)⟩,⟨(R Z1013 u18 18),(R Z5065 u14 14),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1749,Z6546,Z1749,Z1749⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7152 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u1 Z424 1),Z3754,(R (R Z7827 u44 44) u108 108),(R u1 Z424 1)⟩,⟨Z1202,(R Z5432 u86 86),Z1202,Z1202⟩,⟨(R u57 Z2067 57),(R (R Z6648 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2921 57),Z7287,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z605,(R (R (R Z4028 u8 8) u72 72) u114 114),Z605,Z605⟩,⟨(R u27 Z1399 27),Z6010,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,Z6777,Z2329,Z2329⟩,⟨(R u121 Z3132 121),(R (R Z7446 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z772,(R (R Z4794 u8 8) u72 72),Z772,Z772⟩,⟨(R Z1551 u86 86),Z6285,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2471,Z6878,Z2471,Z2471⟩,⟨(R u56 Z3272 56),(R (R Z7672 u44 44) u108 108),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R (R Z7778 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1033,(R (R (R Z5096 u14 14) u86 86) u114 114),Z1033,Z1033⟩,⟨(R Z1813 u103 103),(R (R Z6576 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2778 u38 38),Z7170,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z484 u14 14),Z3828,Z7844,(R Z484 u14 14)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5596,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2148,Z6675,Z2148,Z2148⟩,⟨(R u121 Z2942 121),(R (R Z7346 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z648,(R Z4180 u14 14),Z648,Z648⟩,⟨Z1446,(R (R Z6143 u44 44) u108 108),Z1446,Z1446⟩,⟨Z2375,Z6823,Z2375,Z2375⟩,⟨Z3178,(R (R Z7468 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨Z807,(R (R Z4817 u8 8) u72 72),Z807,Z807⟩,⟨(R u91 Z1591 91),Z6335,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2553,Z7059,Z2553,Z2553⟩,⟨Z3302,Z7695,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3359,(R (R Z7734 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u82 Z923 82),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1643,Z6480,Z1643,Z1643⟩,⟨Z2645,Z7118,Z2645,Z2645⟩⟩,⟨⟨(R Z188 u72 72),Z3651,(R (R (R Z7799 u44 44) u104 104) u108 108),(R Z188 u72 72)⟩,⟨(R u6 Z1109 6),(R Z5136 u14 14),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6610 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7249 u104 104),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u27 Z515 27),Z3879,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1362 27),(R Z5923 u104 104),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2211,(R Z6740 u104 104),Z2211,Z2211⟩,⟨(R Z2998 u114 114),(R (R Z7377 u44 44) u108 108),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z723 u70 70),(R (R (R Z4751 u8 8) u14 14) u72 72),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1501,(R Z6202 u104 104),Z1501,Z1501⟩,⟨Z2411,(R Z6848 u104 104),Z2411,Z2411⟩,⟨Z3209,Z7640,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,(R (R Z7750 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u91 Z973 91),(R (R Z4901 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6521,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2694 u114 114) u120 120),(R (R Z7138 u44 44) u108 108),(R (R Z2694 u114 114) u120 120),(R (R Z2694 u114 114) u120 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3715,(R Z7815 u104 104),(R (R Z323 u5 5) u8 8)⟩,⟨Z1182,(R Z5176 u14 14),Z1182,Z1182⟩,⟨(R u37 Z1960 37),(R (R Z6636 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2872 56),(R Z7270 u104 104),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z567,(R (R Z3996 u8 8) u72 72),Z567,Z567⟩,⟨(R u91 Z1387 91),Z5994,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2296 37),Z6761,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3093,(R (R Z7427 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z757,(R (R (R Z4769 u8 8) u72 72) u86 86),Z757,Z757⟩,⟨Z1530,Z6254,Z1530,Z1530⟩,⟨Z2443,(R (R Z6866 u44 44) u108 108),Z2443,Z2443⟩,⟨Z3252,Z7658,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,Z7766,(R u65 Z70 65)⟩,⟨(R u82 Z1018 82),(R Z5074 u14 14),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1761 u114 114),Z6556,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u101 Z2732 101),(R (R Z7156 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R (R Z7831 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u56 Z1214 56),(R Z5452 u86 86),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2093 121),Z6654,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2930 121),(R Z7299 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4042 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1403 27),Z6020,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2351 u14 14) u38 38),Z6784,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u121 Z3142 121),Z7450,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z776,(R (R (R Z4801 u8 8) u72 72) u86 86),Z776,Z776⟩,⟨(R u27 Z1558 27),Z6301,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2485 u104 104),Z6883,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3277,Z7676,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3602,Z7783,(R u65 Z126 65)⟩,⟨(R u21 Z1044 21),(R (R Z5101 u14 14) u86 86),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1847,Z6588,Z1847,Z1847⟩,⟨(R (R Z2803 u86 86) u120 120),(R (R Z7181 u44 44) u108 108),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨Z489,Z3835,Z7849,Z489⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5735,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2161,Z6689,Z2161,Z2161⟩,⟨Z2946,Z7357,Z2946,Z2946⟩⟩,⟨⟨Z669,Z4304,Z669,Z669⟩,⟨(R u21 Z1456 21),Z6150,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2379,Z6827,Z2379,Z2379⟩,⟨Z3187,(R (R Z7472 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z815,(R (R Z4827 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1598 91),Z6342,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2567 u18 18),Z7071,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨(R Z3312 u120 120),Z7700,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3376,Z7738,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R u82 Z933 82) u114 114),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R u82 Z933 82) u114 114),(R (R u82 Z933 82) u114 114)⟩,⟨Z1647,Z6494,Z1647,Z1647⟩,⟨Z2649,Z7124,Z2649,Z2649⟩⟩,⟨⟨(R Z192 u72 72),Z3666,(R Z7803 u104 104),(R Z192 u72 72)⟩,⟨Z1148,(R Z5147 u14 14),Z1148,Z1148⟩,⟨(R u101 Z1893 101),(R Z6618 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2860 56),Z7254,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3884,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1369 27),Z5951,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2220 u108 108),Z6744,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7381 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z729,(R (R (R Z4755 u8 8) u14 14) u72 72),Z729,Z729⟩,⟨Z1507,(R (R Z6206 u44 44) u108 108),Z1507,Z1507⟩,⟨Z2420,Z6853,Z2420,Z2420⟩,⟨Z3232,(R (R Z7645 u44 44) u108 108),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3441,Z7754,(R u65 Z34 65)⟩,⟨(R u91 Z982 91),(R Z4912 u14 14),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6526,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2699 u114 114) u120 120),Z7143,(R (R Z2699 u114 114) u120 120),(R (R Z2699 u114 114) u120 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3721,(R (R Z7819 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1194,Z5297,Z1194,Z1194⟩,⟨(R u37 Z1970 37),(R (R Z6640 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2876 56),(R (R Z7274 u44 44) u108 108),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z582,(R (R Z4006 u8 8) u72 72),Z582,Z582⟩,⟨(R u91 Z1391 91),(R Z5999 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2310 101),Z6769,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3101 u108 108),Z7432,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z761,(R (R Z4777 u8 8) u72 72),Z761,Z761⟩,⟨Z1538,(R Z6263 u104 104),Z1538,Z1538⟩,⟨Z2450,Z6870,Z2450,Z2450⟩,⟨Z3260,(R Z7663 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R Z7770 u104 104),(R u1 Z91 1)⟩,⟨Z1025,(R Z5086 u14 14),Z1025,Z1025⟩,⟨(R Z1786 u36 36),Z6563,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2748 u85 85),Z7160,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z455,Z3783,Z7835,Z455⟩,⟨Z1232,(R Z5462 u86 86),Z1232,Z1232⟩,⟨(R u121 Z2106 121),Z6660,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2934 121),Z7305,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z618,(R Z4124 u14 14),Z618,Z618⟩,⟨(R u91 Z1423 91),Z6102,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2358,Z6788,Z2358,Z2358⟩,⟨(R u121 Z3150 121),(R (R Z7454 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z796,(R (R (R Z4805 u8 8) u72 72) u86 86),Z796,Z796⟩,⟨(R u27 Z1570 27),(R Z6320 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2493 57),(R Z7045 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u56 Z3282 56),Z7682,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z7787,Z141⟩,⟨(R u21 Z1055 21),(R Z5113 u14 14),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6594,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u56 Z2807 56),Z7200,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z497,Z3854,Z497,Z497⟩,⟨Z1307,(R (R Z5768 u36 36) u114 114),Z1307,Z1307⟩,⟨(R Z2165 u108 108),Z6695,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2950 57),Z7361,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z701,Z4527,Z701,Z701⟩,⟨(R u21 Z1467 21),Z6162,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2383,Z6833,Z2383,Z2383⟩,⟨Z3195,Z7477,Z3195,Z3195⟩⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1618,Z6454,Z1618,Z1618⟩,⟨Z2613,Z7078,Z2613,Z2613⟩,⟨Z3317,(R (R (R Z7705 u44 44) u104 104) u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R Z7742 u104 104),(R u65 Z22 65)⟩,⟨(R u27 Z941 27),(R (R Z4882 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1651,(R (R Z6507 u44 44) u108 108),Z1651,Z1651⟩,⟨(R u56 Z2658 56),(R (R Z7130 u44 44) u108 108),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R (R (R (R u6 (R Z269 u5 5) 6) u8 8) u14 14) u38 38),Z3690,(R Z7807 u104 104),(R (R (R (R u6 (R Z269 u5 5) 6) u8 8) u14 14) u38 38)⟩,⟨(R u21 Z1160 21),(R (R Z5154 u14 14) u36 36),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1902 101),(R Z6624 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2864 56),(R (R Z7258 u44 44) u108 108),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u91 Z548 91),(R (R (R Z3978 u8 8) u14 14) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),Z5962,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),Z6752,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7388,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z739,(R (R (R Z4759 u8 8) u14 14) u72 72),Z739,Z739⟩,⟨Z1515,Z6224,Z1515,Z1515⟩,⟨(R Z2430 u103 103),(R Z6857 u104 104),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3237,Z7649,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3449,Z7758,(R u1 Z39 1)⟩,⟨Z1006,(R Z4969 u36 36),Z1006,Z1006⟩,⟨Z1712,(R (R Z6541 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u37 Z2708 37),(R Z7148 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z352 u103 103),Z3746,(R (R Z7823 u44 44) u108 108),(R Z352 u103 103)⟩,⟨(R Z1198 u85 85),(R Z5379 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1974 37),(R (R Z6644 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2881 56),Z7279,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z593,(R (R Z4020 u8 8) u72 72),Z593,Z593⟩,⟨(R u27 Z1395 27),Z6005,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),Z6773,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3106 57),Z7440,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z766,(R (R Z4787 u8 8) u72 72),Z766,Z766⟩,⟨(R Z1547 u86 86),(R (R Z6268 u44 44) u108 108),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2460 u44 44),Z6874,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R u56 Z3266 56),(R (R Z7668 u44 44) u108 108),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3550,(R Z7774 u104 104),(R u1 Z103 1)⟩,⟨(R u82 Z1029 82),(R (R Z5091 u14 14) u86 86),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1791,(R Z6570 u104 104),Z1791,Z1791⟩,⟨(R u56 Z2764 56),Z7165,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R Z480 u14 14),Z3789,Z7839,(R Z480 u14 14)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R Z5468 u36 36) u86 86),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z2126,Z6669,Z2126,Z2126⟩,⟨(R u121 Z2938 121),Z7337,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),(R (R Z4152 u14 14) u36 36),(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u91 Z1427 91),Z6135,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2367,Z6792,Z2367,Z2367⟩,⟨Z3172,(R Z7463 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R (R (R Z4810 u8 8) u72 72) u86 86),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u91 Z1584 91),(R (R Z6324 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2532 121),Z7050,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3294,(R (R Z7690 u44 44) u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3632,Z7791,(R (R Z166 u8 8) u36 36)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z5121 u14 14) u114 114),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R Z6602 u44 44) u104 104) u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u56 Z2813 56),(R (R Z7231 u44 44) u108 108),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z504,Z3861,Z504,Z504⟩,⟨(R u82 Z1344 82),Z5846,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2169 u108 108),Z6700,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2954 57),Z7366,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z709,Z4662,Z709,Z709⟩,⟨Z1483,Z6173,Z1483,Z1483⟩,⟨Z2392,Z6839,Z2392,Z2392⟩,⟨Z3199,Z7483,Z3199,Z3199⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4846 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1626,Z6460,Z1626,Z1626⟩,⟨Z2626,Z7108,Z2626,Z2626⟩,⟨Z3337,(R (R Z7715 u44 44) u108 108),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,Z7727,(R u1 Z7 1)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z4856 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1640,(R (R Z6467 u44 44) u108 108),Z1640,Z1640⟩,⟨Z2641,Z7114,Z2641,Z2641⟩⟩,⟨⟨Z182,Z3642,Z7796,Z182⟩,⟨(R u21 (R u6 Z1103 6) 21),(R Z5131 u14 14),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u37 Z1882 37),(R Z6607 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2847,Z7239,Z2847,Z2847⟩⟩,⟨⟨Z510,Z3874,Z510,Z510⟩,⟨(R u82 Z1351 82),Z5910,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2195 u44 44),Z6736,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2978 121),(R Z7374 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4740 u8 8) u72 72),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1498 u85 85),Z6198,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2404,Z6845,Z2404,Z2404⟩,⟨Z3206,Z7488,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3415,(R Z7747 u104 104),(R u65 Z27 65)⟩,⟨(R u91 Z967 91),(R (R Z4888 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1656,Z6518,Z1656,Z1656⟩,⟨Z2682,Z7135,Z2682,Z2682⟩⟩,⟨⟨Z317,Z3708,(R Z7812 u104 104),Z317⟩,⟨Z1173,(R Z5165 u14 14),Z1173,Z1173⟩,⟨(R u101 Z1939 101),(R (R Z6629 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2869 56),(R Z7267 u104 104),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3988 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),Z5986,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2290 37),(R (R Z6757 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3075 u44 44),Z7394,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z753,(R (R (R Z4765 u8 8) u14 14) u72 72),Z753,Z753⟩,⟨(R Z1526 u14 14),Z6233,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2437,(R (R Z6863 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3246,Z7655,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3472,Z7763,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1014,(R Z5066 u14 14),Z1014,Z1014⟩,⟨Z1751,Z6550,Z1751,Z1751⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7153 u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z429,Z3756,(R (R Z7828 u44 44) u108 108),Z429⟩,⟨(R u56 Z1205 56),(R Z5441 u86 86),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u57 Z2070 57),(R (R Z6649 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2926 57),Z7290,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z608,(R (R Z4032 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1400 27),Z6014,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2330,Z6778,Z2330,Z2330⟩,⟨(R u121 Z3136 121),Z7447,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z773,(R (R Z4796 u8 8) u72 72),Z773,Z773⟩,⟨(R Z1552 u86 86),Z6286,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2477,Z6879,Z2477,Z2477⟩,⟨(R u56 Z3273 56),Z7673,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,(R (R Z7779 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1034,(R (R Z5097 u14 14) u86 86),Z1034,Z1034⟩,⟨(R Z1814 u103 103),Z6577,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2800 u114 114) u120 120),Z7172,(R (R Z2800 u114 114) u120 120),(R (R Z2800 u114 114) u120 120)⟩⟩,⟨⟨(R Z485 u14 14),Z3829,Z7845,(R Z485 u14 14)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5665 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2150,Z6678,Z2150,Z2150⟩,⟨(R u121 Z2943 121),Z7353,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z665,(R Z4184 u14 14),Z665,Z665⟩,⟨Z1447,(R (R Z6144 u44 44) u108 108),Z1447,Z1447⟩,⟨Z2376,Z6824,Z2376,Z2376⟩,⟨Z3179,(R (R Z7469 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨Z809,(R (R Z4819 u8 8) u72 72),Z809,Z809⟩,⟨(R u91 Z1592 91),Z6337,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2558,(R (R Z7061 u44 44) u108 108),Z2558,Z2558⟩,⟨Z3303,Z7696,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,Z7735,(R u1 Z15 1)⟩,⟨(R (R u82 Z930 82) u86 86),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R u82 Z930 82) u86 86),(R (R u82 Z930 82) u86 86)⟩,⟨Z1644,Z6481,Z1644,Z1644⟩,⟨Z2646,Z7119,Z2646,Z2646⟩⟩,⟨⟨(R Z189 u72 72),Z3661,(R (R (R Z7800 u44 44) u104 104) u108 108),(R Z189 u72 72)⟩,⟨Z1110,(R (R Z5138 u14 14) u36 36),Z1110,Z1110⟩,⟨(R u101 Z1890 101),(R Z6614 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7250 u44 44) u108 108),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3880,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1364 27),Z5938,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2214,(R (R Z6741 u44 44) u108 108),Z2214,Z2214⟩,⟨Z2999,(R (R Z7378 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z724,(R (R (R Z4752 u8 8) u14 14) u72 72),Z724,Z724⟩,⟨Z1502,(R Z6203 u104 104),Z1502,Z1502⟩,⟨Z2414,(R (R Z6849 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3210,Z7641,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,(R (R Z7751 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),(R (R Z4902 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6523,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2695 u114 114) u120 120),Z7139,(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3716,(R Z7816 u104 104),(R (R Z324 u5 5) u8 8)⟩,⟨Z1183,(R Z5177 u14 14),Z1183,Z1183⟩,⟨(R u37 Z1961 37),(R (R Z6637 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2873 56),(R Z7271 u104 104),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z570,(R (R Z4000 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1388 91),Z5996,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2299,Z6762,Z2299,Z2299⟩,⟨Z3096,Z7428,Z3096,Z3096⟩⟩,⟨⟨Z758,(R (R Z4772 u8 8) u72 72),Z758,Z758⟩,⟨Z1532,Z6257,Z1532,Z1532⟩,⟨Z2444,(R (R Z6867 u44 44) u108 108),Z2444,Z2444⟩,⟨Z3257,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3514,Z7767,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1019 82),(R Z5077 u14 14),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z1762 u114 114),Z6560,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u101 Z2734 101),(R (R Z7157 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3776,(R (R Z7832 u44 44) u108 108),(R u65 Z443 65)⟩,⟨(R u56 Z1216 56),(R (R Z5454 u36 36) u86 86),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2096 121),Z6657,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2931 121),(R (R Z7300 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4044 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1404 27),Z6022,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z6785 u104 104),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z3143 121),Z7451,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z777,(R (R (R Z4802 u8 8) u72 72) u86 86),Z777,Z777⟩,⟨(R u27 Z1560 27),Z6305,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7041,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u56 Z3278 56),Z7678,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3603,Z7784,(R u65 Z127 65)⟩,⟨(R u21 Z1046 21),(R Z5103 u14 14),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1848,Z6589,Z1848,Z1848⟩,⟨(R (R Z2804 u86 86) u114 114),Z7184,(R (R Z2804 u86 86) u114 114),(R (R Z2804 u86 86) u114 114)⟩⟩,⟨⟨Z491,Z3839,Z7851,Z491⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5737,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2162,Z6691,Z2162,Z2162⟩,⟨(R u57 Z2947 57),Z7358,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z670,(R (R Z4330 u36 36) u86 86),Z670,Z670⟩,⟨Z1457,Z6153,Z1457,Z1457⟩,⟨Z2380,Z6829,Z2380,Z2380⟩,⟨Z3188,(R (R Z7473 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z816,(R (R (R Z4828 u8 8) u36 36) u72 72),Z816,Z816⟩,⟨Z1603,Z6343,Z1603,Z1603⟩,⟨Z2594,Z7072,Z2594,Z2594⟩,⟨(R Z3314 u120 120),Z7701,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,Z7739,(R u65 Z19 65)⟩,⟨(R (R (R u82 Z934 82) u86 86) u114 114),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R (R u82 Z934 82) u86 86) u114 114),(R (R (R u82 Z934 82) u86 86) u114 114)⟩,⟨Z1648,Z6496,Z1648,Z1648⟩,⟨Z2651,Z7125,Z2651,Z2651⟩⟩,⟨⟨(R Z193 u72 72),Z3668,(R Z7804 u104 104),(R Z193 u72 72)⟩,⟨(R u21 Z1151 21),(R (R Z5150 u14 14) u36 36),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1898 101),(R Z6620 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2861 56),Z7255,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3885,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1371 27),Z5958,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2221 u108 108),Z6745,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7382 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z732,(R (R (R Z4756 u8 8) u14 14) u72 72),Z732,Z732⟩,⟨Z1509,Z6218,Z1509,Z1509⟩,⟨Z2421,Z6854,Z2421,Z2421⟩,⟨Z3233,Z7646,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z35,Z3443,Z7755,Z35⟩,⟨Z985,(R Z4914 u14 14),Z985,Z985⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6534,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2700,Z7144,Z2700,Z2700⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3733,(R (R Z7820 u44 44) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1195 u85 85),(R Z5322 u86 86),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1971 37),(R (R Z6641 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2877 56),(R (R Z7275 u44 44) u108 108),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4008 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1392 91),(R Z6000 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2311 101),Z6770,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3102 u108 108),Z7434,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z763,(R (R Z4783 u8 8) u72 72),Z763,Z763⟩,⟨Z1539,(R Z6264 u104 104),Z1539,Z1539⟩,⟨Z2451,Z6871,Z2451,Z2451⟩,⟨Z3262,(R Z7664 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R Z7771 u104 104),(R u1 Z92 1)⟩,⟨(R u82 Z1026 82),(R (R Z5088 u14 14) u86 86),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1787 u36 36),Z6566,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2753,Z7161,Z2753,Z2753⟩⟩,⟨⟨Z459,Z3784,Z7836,Z459⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z5463 u86 86),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2112,Z6665,Z2112,Z2112⟩,⟨(R u121 Z2935 121),Z7333,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z631,(R (R Z4131 u14 14) u86 86),Z631,Z631⟩,⟨(R u91 Z1424 91),Z6106,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2361,Z6789,Z2361,Z2361⟩,⟨Z3155,Z7460,Z3155,Z3155⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R (R (R Z4806 u8 8) u72 72) u86 86),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u27 Z1571 27),(R (R Z6321 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2497 57),(R (R Z7046 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨(R u56 Z3284 56),Z7683,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3616,Z7788,(R Z162 u8 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5115 u14 14),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6596,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u56 Z2808 56),Z7201,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z498,Z3858,Z498,Z498⟩,⟨Z1319,(R Z5771 u36 36),Z1319,Z1319⟩,⟨(R Z2166 u108 108),Z6696,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2951 57),(R Z7362 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z703,Z4542,Z703,Z703⟩,⟨Z1470,Z6163,Z1470,Z1470⟩,⟨Z2386,Z6835,Z2386,Z2386⟩,⟨Z3196,Z7478,Z3196,Z3196⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4842 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1620,Z6456,Z1620,Z1620⟩,⟨Z2616,Z7079,Z2616,Z2616⟩,⟨Z3321,(R (R Z7712 u44 44) u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R Z7743 u104 104),(R u65 Z23 65)⟩,⟨(R u27 Z945 27),(R (R (R Z4883 u8 8) u72 72) u114 114),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1652,(R (R Z6508 u44 44) u108 108),Z1652,Z1652⟩,⟨(R u56 Z2660 56),Z7131,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3691,(R Z7808 u104 104),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u21 Z1162 21),(R (R Z5155 u14 14) u36 36),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1903 101),(R Z6625 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2865 56),Z7259,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z3979 u8 8) u14 14) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),Z5965,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2281 37),Z6753,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7390,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z744,(R (R (R Z4760 u8 8) u14 14) u72 72),Z744,Z744⟩,⟨Z1518,Z6225,Z1518,Z1518⟩,⟨(R Z2432 u103 103),(R Z6859 u104 104),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3239,Z7650,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3463,Z7759,(R u6 (R u1 Z40 1) 6)⟩,⟨Z1008,(R Z5020 u36 36),Z1008,Z1008⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6542 u44 44) u108 108),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7149 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z406,Z3749,(R (R Z7824 u44 44) u108 108),Z406⟩,⟨Z1199,(R Z5405 u114 114),Z1199,Z1199⟩,⟨(R u56 Z2019 56),(R (R Z6645 u44 44) u108 108),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u57 Z2915 57),Z7280,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z596,(R (R Z4022 u8 8) u72 72),Z596,Z596⟩,⟨(R u27 Z1396 27),Z6006,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),Z6774,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3112 57),Z7441,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z768,(R (R Z4788 u8 8) u72 72),Z768,Z768⟩,⟨(R Z1548 u86 86),Z6269,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2461 u44 44),Z6875,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R u56 Z3269 56),(R (R Z7669 u44 44) u108 108),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,(R Z7775 u104 104),(R u1 Z104 1)⟩,⟨(R u82 Z1030 82),(R (R (R Z5092 u14 14) u36 36) u86 86),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1799,(R Z6571 u104 104),Z1799,Z1799⟩,⟨(R u56 Z2766 56),Z7167,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R Z481 u14 14),Z3816,Z7840,(R Z481 u14 14)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z5470 u36 36) u86 86),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2134,Z6670,Z2134,Z2134⟩,⟨(R u121 Z2939 121),Z7339,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),(R Z4156 u14 14),(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u91 Z1428 91),(R Z6137 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2369,Z6819,Z2369,Z2369⟩,⟨Z3173,(R Z7464 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R (R Z4811 u8 8) u72 72) u86 86),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u91 Z1585 91),Z6325,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2537 u114 114),Z7052,(R Z2537 u114 114),(R Z2537 u114 114)⟩,⟨Z3296,Z7691,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3633,Z7792,(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5124 u14 14),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R (R Z6603 u44 44) u104 104) u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u56 Z2815 56),Z7232,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z506,Z3862,Z506,Z506⟩,⟨Z1345,Z5851,Z1345,Z1345⟩,⟨Z2170,Z6710,Z2170,Z2170⟩,⟨(R u57 Z2955 57),Z7367,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z710,Z4671,Z710,Z710⟩,⟨Z1489,Z6185,Z1489,Z1489⟩,⟨Z2395,(R Z6840 u104 104),Z2395,Z2395⟩,⟨Z3200,Z7484,Z3200,Z3200⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4848 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1628,(R Z6461 u104 104),Z1628,Z1628⟩,⟨Z2627,Z7109,Z2627,Z2627⟩,⟨Z3339,(R (R Z7716 u44 44) u108 108),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41681 ok41681)
