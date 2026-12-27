import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s28509 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105565196386356) (lf 57349) (lf 57349)) (node (lf 59927477723149) (lf 11811577904) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108007568553951430) (lf 936838891842437132) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523833435) (lf 1071984265669754984) (lf 8523833435) (lf 8523833435))) (node (node (lf 148437156880390) (lf 9150548914451132366872) (lf 148437156880390) (lf 148437156880390)) (node (lf 846777897163571364) (lf 140748495257651) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6510338081) (lf 792723703900536846) (lf 6510338081) (lf 6510338081)) (node (lf 141304359002361) (lf 8781695135152958406748) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 121508719763613) (lf 954873083708735532) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 7674476113383164837896) (lf 68723839311925) (lf 68723839311925)) (node (lf 57731273498665) (lf 14765293660) (lf 57731273498665) (lf 57731273498665)) (lf 3440961)) (node (node (lf 95119098552453) (lf 135805658841139) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557105825) (lf 8560136001704948105224) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315529777) (lf 8781641055673546145818) (lf 7315529777) (lf 7315529777)) (lf 3383707))) (node (node (node (lf 73733) (lf 123158187999296) (lf 73733) (lf 73733)) (node (lf 3288719375) (lf 15570108467) (lf 3288719375) (lf 3288719375)) (node (lf 1549291054145634328) (lf 8560181039900245147660) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304224768221) (lf 8781641067768174051376) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10671546515) (lf 900822190524940316) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 936857586157355078) (lf 1564851) (lf 1564851)) (node (lf 141302345490641) (lf 8117414147233648443406) (lf 141302345490641) (lf 141302345490641)) (lf 3252619)) (node (node (lf 88521357582479) (lf 7084387492795500675124) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021045) (lf 8559928836122088685576) (lf 139100906021045) (lf 139100906021045)) (node (lf 1117020816129425608) (lf 114361826410556) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260747)) (node (node (lf 15503532199) (lf 1071955126732570632) (lf 15503532199) (lf 15503532199)) (node (lf 178127595274244) (lf 8781641045777941495816) (lf 178127595274244) (lf 178127595274244)) (node (lf 2056439) (lf 8707655924293503942688) (lf 2056439) (lf 2056439)) (lf 105563585773596))) (node (node (node (lf 10134610055) (lf 138552693194836) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731410574) (lf 846761396367941658) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12839492374438441811996) (lf 8707863078881247084556) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2089087) (lf 8781587036667273412678) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 8412724190796216795166) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 1071971072536854608) (lf 8120639513) (lf 8120639513)) (node (lf 126459139874978) (lf 8560289127390813863950) (lf 126459139874978) (lf 126459139874978)) (lf 3211535)) (node (node (lf 53328528793625) (lf 9298276011418640646208) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592303) (lf 140746616209416) (lf 4362592303) (lf 4362592303)) (node (lf 139104127590573) (lf 129756331606096) (lf 139104127590573) (lf 139104127590573)) (lf 3277149)) (node (node (lf 97318121824393) (lf 990890333708189708) (lf 97318121824393) (lf 97318121824393)) (node (lf 127557309112456) (lf 8559928838321111941132) (lf 127557309112456) (lf 127557309112456)) (node (lf 8389566517) (lf 8707854082677108604960) (lf 8389566517) (lf 8389566517)) (lf 94569274638376))) (node (node (node (lf 7379454317793297612932) (lf 8264852997332330070040) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318457409704) (lf 936836691409895456) (lf 97318457409704) (lf 97318457409704)) (node (lf 69825364418591) (lf 122055320911886) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841345) (lf 8560280156475442823248) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 51129505521691) (lf 9150548923247225389096) (lf 51129505521691) (lf 51129505521691)) (node (lf 1126004373065261234) (lf 1071984262649856104) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1099008067021611172) (lf 140747824168986) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3195179)) (node (node (lf 123708011454617) (lf 9298122900026426048596) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 846766899026427912) (lf 17114325151) (lf 17114325151)) (node (lf 139654017630382) (lf 140753461313646) (lf 139654017630382) (lf 139654017630382)) (lf 3359091)) (node (node (lf 8560118009301034123400) (lf 891811142040076302) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15101206729) (lf 140746884644876) (lf 15101206729) (lf 15101206729)) (node (lf 2040055) (lf 1044943976207810630) (lf 2040055) (lf 2040055)) (lf 116559775957036)))) (node (node (node (node (lf 286727) (lf 136351522422836) (lf 286727) (lf 286727)) (node (lf 103915728511117) (lf 12616958003) (lf 103915728511117) (lf 103915728511117)) (node (lf 9076798001593970114710) (lf 1153011673956614156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816699) (lf 8117459201921619902512) (lf 17114816699) (lf 17114816699))) (node (node (lf 11745353871) (lf 8486258964412544385052) (lf 11745353871) (lf 11745353871)) (node (lf 1098981675319574692) (lf 1112503468981616688) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321745) (lf 990882087505199118) (lf 6510321745) (lf 6510321745)) (node (lf 141304358969537) (lf 8707908159957497610334) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 990895282853224602) (lf 1035937877001551916) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33538661785629) (lf 8707493781512778776584) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047258153) (lf 15973253230) (lf 7047258153) (lf 7047258153)) (lf 3227973)) (node (node (lf 99517413499013) (lf 806229004821676040) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197695665) (lf 8560181037701221892104) (lf 141300197695665) (lf 141300197695665)) (node (lf 8657707057) (lf 9445777885523826507802) (lf 8657707057) (lf 8657707057)) (lf 86871619387416))) (node (node (node (lf 11074117765) (lf 138551351017536) (lf 11074117765) (lf 11074117765)) (node (lf 4228243471) (lf 15838576691) (lf 4228243471) (lf 4228243471)) (node (lf 8255168603) (lf 8117504218126684389388) (lf 8255168603) (lf 8255168603)) (node (lf 141304224719069) (lf 8781695110963702595632) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7895918115861830975622) (lf 1117002669220626460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564823) (lf 999907980940656710) (lf 1564823) (lf 1564823)) (node (lf 141302345474209) (lf 8191246159524894654478) (lf 141302345474209) (lf 141302345474209)) (lf 3178761)) (node (node (lf 122606218076311) (lf 954873084245606452) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557138589) (lf 84671522357256) (lf 106115557138589) (lf 106115557138589)) (node (lf 1117020816129196200) (lf 129754989428796) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3211601)) (node (node (lf 15503581351) (lf 16577036300) (lf 15503581351) (lf 15503581351)) (node (lf 179227241013254) (lf 8781650052977196253192) (lf 179227241013254) (lf 179227241013254)) (node (lf 2056419) (lf 8781496943784004911136) (lf 2056419) (lf 2056419)) (lf 136349911810076))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (node (lf 3288719405) (lf 1044933530176258074) (lf 3288719405) (lf 3288719405)) (node (lf 123160135106716) (lf 8781695091172493295628) (lf 123160135106716) (lf 123160135106716)) (node (lf 115457138711701987074490430) (lf 8707854103567829532742) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10404369013426501156891) (lf 900818892795314216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622837) (lf 1044956071842349148) (lf 16711622837) (lf 16711622837)) (node (lf 7852630117) (lf 9445777878926756741134) (lf 7852630117) (lf 7852630117)) (lf 3162395)) (node (node (lf 10625756950164884652056) (lf 1117009269243183188) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228243487) (lf 8117261021547782684680) (lf 4228243487) (lf 4228243487)) (node (lf 16913375404) (lf 127558113624156) (lf 16913375404) (lf 16913375404)) (lf 3211615)) (node (node (lf 97318121808009) (lf 1112516660705427468) (lf 97318121808009) (lf 97318121808009)) (node (lf 1827025) (lf 84671790792716) (lf 1827025) (lf 1827025)) (node (lf 16712114405) (lf 9445777888822361391136) (lf 16712114405) (lf 16712114405)) (lf 13423149096))) (node (node (node (lf 147336437276676) (lf 7822203197156533583896) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466419) (lf 1071944679626792992) (lf 1466419) (lf 1466419)) (node (lf 12913288357382577635358) (lf 140747018862606) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 8658083937) (lf 8707863116264642429008) (lf 8658083937) (lf 8658083937))) (node (node (lf 33537319477261) (lf 9150611973642008690728) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026805) (lf 1071986465699643500) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407277777123) (lf 108862389141536) (lf 131407277777123) (lf 131407277777123)) (lf 3408175)) (node (node (lf 1008911880453079196) (lf 9298276029010826690656) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 70922862567473) (lf 999889286357303304) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449976881) (lf 1062939682348564506) (lf 7449976881) (lf 7449976881)) (lf 3252619)) (node (node (lf 1342130966965370924) (lf 990890333842407438) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14295916691) (lf 8559982881516640485388) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 999913477492162640) (lf 2039929) (lf 2039929)) (lf 136350985551916)))) (node (node (node (node (lf 1204357) (lf 116560715481146) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 13959299123) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120967255) (lf 8191147079233580695564) (lf 8120967255) (lf 8120967255)) (node (lf 70926889361469) (lf 8781541988576371720240) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14161240211) (lf 7084324429206577840156) (lf 14161240211) (lf 14161240211)) (node (lf 417831) (lf 990895278289027123) (lf 417831) (lf 417831)) (node (lf 53332555735073) (lf 1071946880798015502) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224555201) (lf 9445804944504986124382) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 18144022454287) (lf 9298113870836938735660) (lf 18144022454287) (lf 18144022454287)) (node (lf 95507501207548606221221916) (lf 5682236760618164142088) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 128108608659625) (lf 114361021104176) (lf 128108608659625) (lf 128108608659625)) (lf 3162439)) (node (node (lf 8412526040113757855906) (lf 806241099449761800) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933595545776) (lf 8191291192222633558024) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1007667) (lf 1044925284241702944) (lf 1007667) (lf 1007667)) (lf 98966247473176))) (node (node (node (lf 4764803079) (lf 15034024032) (lf 4764803079) (lf 4764803079)) (node (lf 97318524477583) (lf 15972810803) (lf 97318524477583) (lf 97318524477583)) (node (lf 68725987057749) (lf 8781587004781436207116) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 8560280145480326545468) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88520954929289) (lf 9298113862040845713436) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023575) (lf 990906273405468723) (lf 2023575) (lf 2023575)) (node (lf 1153045214564941984) (lf 8191291195521168441358) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326217)) (node (node (lf 8191210140627843104918) (lf 1035937877941076026) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971869) (lf 103363220307976) (lf 139100905971869) (lf 139100905971869)) (node (lf 909419) (lf 120959567364166) (lf 909419) (lf 909419)) (lf 3162451)) (node (node (lf 26940786663433) (lf 720652914179440652) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035271) (lf 8781713103371979554824) (lf 128107132035271) (lf 128107132035271)) (node (lf 1859763) (lf 8707755003485306273824) (lf 1859763) (lf 1859763)) (lf 102265185058846))) (node (node (node (lf 110511187370119) (lf 126459138850916) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288703017) (lf 1153019921233346586) (lf 3288703017) (lf 3288703017)) (node (lf 1826911) (lf 84671925010446) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106334) (lf 8707863110767084290118) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 837756402579759250) (lf 1008916278968844328) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416524441) (lf 1112519964609069148) (lf 12416524441) (lf 12416524441)) (node (lf 130307497681061) (lf 96767358402586) (lf 130307497681061) (lf 130307497681061)) (lf 3326235)) (node (node (lf 106113677910173) (lf 1117010368754810966) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575599) (lf 6936696422425988169736) (lf 12953575599) (lf 12953575599)) (node (lf 8523735147) (lf 127558247841886) (lf 8523735147) (lf 8523735147)) (lf 3342687)) (node (node (lf 128104447385737) (lf 9529876494) (lf 128104447385737) (lf 128104447385737)) (node (lf 1958087) (lf 103363488743436) (lf 1958087) (lf 1958087)) (node (lf 16980549845) (lf 891809494249029680) (lf 16980549845) (lf 16980549845)) (lf 136350717116456))) (node (node (node (lf 94568470126724) (lf 963880281621315608) (lf 94568470126724) (lf 94568470126724)) (node (lf 417811) (lf 103366106841148) (lf 417811) (lf 417811)) (node (lf 1144037465621446814) (lf 6493974567954688507918) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889590881) (lf 8781695128555888640080) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88521223397517) (lf 900818893063749676) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064504365) (lf 5239505895649074839560) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870068535266394310) (lf 127554087092256) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522869)) (node (node (lf 11208532131) (lf 135798813253640) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268019740704) (lf 7674638242969750470664) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8657952849) (lf 8781496940485470027802) (lf 8657952849) (lf 8657952849)) (lf 3187075)) (node (node (lf 4094042157) (lf 1071955127135223822) (lf 4094042157) (lf 4094042157)) (node (lf 696403) (lf 8117288045344570212364) (lf 696403) (lf 696403)) (node (lf 141303956185273) (lf 1153035864823038032) (lf 141303956185273) (lf 141303956185273)) (lf 102266258800686)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (node (lf 1062952877965025444) (lf 14764703795) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6510256153) (lf 8560136003903971360780) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672658288700) (lf 8707800048277673082928) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893331) (lf 6862999529118679597084) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 1071960072789655603) (lf 1564857) (lf 1564857)) (node (lf 70925010214945) (lf 8117360104038119899150) (lf 70925010214945) (lf 70925010214945)) (lf 1157564758855778496)) (node (node (lf 88521357615255) (lf 8265006131814288850990) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187765) (lf 6936615357632695353352) (lf 106115557187765) (lf 106115557187765)) (node (lf 136904835899593) (lf 129754184122416) (lf 136904835899593) (lf 136904835899593)) (lf 3342663)) (node (node (lf 8412526040113757855876) (lf 990890333439754248) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602263833815416992) (lf 9445669789237164769288) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2056437) (lf 7305703374689027883040) (lf 2056437) (lf 2056437)) (lf 136349643374616))) (node (node (node (lf 9597689991) (lf 16913072252) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221903) (lf 17181892736) (lf 131403519221903) (lf 131403519221903)) (node (lf 12839492374438441861204) (lf 8707854071681992327180) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345000124) (lf 8117504250012521594950) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101165808427158) (lf 7084333437505344225310) (lf 101165808427158) (lf 101165808427158)) (node (lf 8120639541) (lf 1112516665268830288) (lf 8120639541) (lf 8120639541)) (node (lf 6913040483) (lf 8191345238716696985614) (lf 6913040483) (lf 6913040483)) (lf 3260685)) (node (node (lf 1318945) (lf 8265096213702441074752) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401632412) (lf 122054918258696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8389501029) (lf 140750776959046) (lf 8389501029) (lf 8389501029)) (lf 3490139)) (node (node (lf 10920940896786848227336) (lf 1112497969007476748) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 127557309112518) (lf 6493893502061884063756) (lf 127557309112518) (lf 127557309112518)) (node (lf 8389599349) (lf 8560226086891635212320) (lf 8389599349) (lf 8389599349)) (lf 123155906297886))) (node (node (node (lf 110512261243017) (lf 138555109113976) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751783081) (lf 891811143248035872) (lf 106114751783081) (lf 106114751783081)) (node (lf 69825498701911) (lf 103363622961166) (lf 69825498701911) (lf 69825498701911)) (node (lf 9408965512754617893054) (lf 9445777909713082318918) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 102265185853586) (lf 7896161319033439420456) (lf 102265185853586) (lf 102265185853586)) (node (lf 1531963) (lf 1044957167327445086) (lf 1531963) (lf 1531963)) (node (lf 1099008067021611234) (lf 120956614574106) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3375401)) (node (node (lf 123708011454623) (lf 1117019164847833190) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 8560009900915381501960) (lf 12819325087) (lf 12819325087)) (node (lf 8523735087) (lf 130857453863016) (lf 8523735087) (lf 8523735087)) (lf 3408231)) (node (node (lf 128105521160329) (lf 720654013691068430) (lf 128105521160329) (lf 128105521160329)) (node (lf 1958031) (lf 122055186694156) (lf 1958031) (lf 1958031)) (node (lf 16443416757) (lf 1071953479344177200) (lf 16443416757) (lf 16443416757)) (lf 98967589650476))) (node (node (node (lf 94568470126724) (lf 8265096191712208519192) (lf 94568470126724) (lf 94568470126724)) (node (lf 1466515) (lf 120958292885596) (lf 1466515) (lf 1466515)) (node (lf 70925010329693) (lf 8117288046444081840142) (lf 70925010329693) (lf 70925010329693)) (node (lf 8658034785) (lf 8560289170271767347292) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572230797) (lf 9297996777246626889772) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 738667313829609480) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870067985174806694) (lf 11812503600) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875)) (node (node (lf 125905424130211) (lf 16577232947) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691323553) (lf 8707655911099364409352) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315726417) (lf 8117504225823265783834) (lf 7315726417) (lf 7315726417)) (lf 3416479)) (node (node (lf 7315365933) (lf 12013797408) (lf 7315365933) (lf 7315365933)) (node (lf 16376307922) (lf 8781370831999322030092) (lf 16376307922) (lf 16376307922)) (node (lf 1121531563521933496) (lf 1153042461892804700) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 117659421818926))))) (node (node (node (node (node (lf 155653) (lf 13423247412) (lf 155653) (lf 155653)) (node (lf 103915728511141) (lf 12013928496) (lf 103915728511141) (lf 103915728511141)) (node (lf 1108007568553951382) (lf 990882087370981388) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 1153051257985826924) (lf 8255135803) (lf 8255135803))) (node (node (lf 148437157003279) (lf 9150593950447406153752) (lf 148437157003279) (lf 148437157003279)) (node (lf 9002857885867424759972) (lf 140749502185600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 70925010329681) (lf 846766899429081102) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002337) (lf 9445777921807710224476) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 121508719730829) (lf 963880282963492908) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221912093) (lf 8117197971152999383048) (lf 35738221912093) (lf 35738221912093)) (node (lf 8121032807) (lf 14899511390) (lf 8121032807) (lf 8121032807)) (lf 3547567)) (node (node (lf 125905692598437) (lf 806221308240166920) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728433) (lf 8781496930589865377800) (lf 141300197728433) (lf 141300197728433)) (node (lf 8657903697) (lf 9445723842328297963546) (lf 8657903697) (lf 8657903697)) (lf 3473791))) (node (node (node (lf 106501) (lf 125357211287616) (lf 106501) (lf 106501)) (node (lf 7449485359) (lf 15570722920) (lf 7449485359) (lf 7449485359)) (node (lf 1549304248956272664) (lf 8707754992490189996044) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 139105067180253) (lf 8560289146082511536176) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642899) (lf 9371810766343270563868) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 1112503470458011718) (lf 1466535) (lf 1466535)) (node (lf 141302345490593) (lf 8560136005003482988558) (lf 141302345490593) (lf 141302345490593)) (lf 3318163)) (node (node (lf 105014166282383) (lf 9297996781644673400884) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399599773) (lf 8707502788712033533960) (lf 103916399599773) (lf 103916399599773)) (node (lf 1117020816129425576) (lf 120958896275516) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293515)) (node (node (lf 11745419427) (lf 1153019920025387016) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 9445723832432693313544) (lf 1630279) (lf 1630279)) (node (lf 2023651) (lf 8781442900588476366880) (lf 2023651) (lf 2023651)) (lf 13423050780))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 936833390257528858) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103322218709) (lf 8781650055176219508748) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023726687) (lf 9445669823322025230406) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 32437673631771) (lf 9371954882630858309662) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 1112519963803762768) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 8781650056275731136526) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 53328528777241) (lf 963886881912307796) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592287) (lf 738675010411118600) (lf 4362592287) (lf 4362592287)) (node (lf 16913375460) (lf 130855843250256) (lf 16913375460) (lf 16913375460)) (lf 3293533)) (node (node (lf 128104984289447) (lf 990868891822161932) (lf 128104984289447) (lf 128104984289447)) (node (lf 876635) (lf 8707502790911056789516) (lf 876635) (lf 876635)) (node (lf 7852564565) (lf 8781641058972081029152) (lf 7852564565) (lf 7852564565)) (lf 95668786282536))) (node (node (node (lf 900812294652502150) (lf 7822176175558769311768) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105564995961004) (lf 990879885126164512) (lf 105564995961004) (lf 105564995961004)) (node (lf 12913288357932669026390) (lf 127552879132686) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 8658083961) (lf 8781641085360360095824) (lf 8658083961) (lf 8658083961))) (node (node (lf 33537051025421) (lf 9298122875837170237480) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126003273486450842) (lf 1112519965414375528) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1892455) (lf 11007164448) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 864779649745649816) (lf 9150593983432754987092) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9371810785588751483038) (lf 891802895300214792) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7449976937) (lf 8560009910810986151962) (lf 7449976937) (lf 7449976937)) (lf 3391859)) (node (node (lf 8560118009301034107016) (lf 891790799531458574) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15034097864) (lf 7305604284502109274124) (lf 15034097864) (lf 15034097864)) (node (lf 2089207) (lf 1071965573972082758) (lf 2089207) (lf 2089207)) (lf 123156845821996)))) (node (node (node (node (lf 286739) (lf 138550545711156) (lf 286739) (lf 286739)) (node (lf 130304812916909) (lf 12617932860) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510272597) (lf 7305703363693911605260) (lf 6510272597) (lf 6510272597)) (node (lf 2072701) (lf 8191246178216592326704) (lf 2072701) (lf 2072701))) (node (node (lf 95668115988614) (lf 9150341751067296202780) (lf 95668115988614) (lf 95668115988614)) (node (lf 466995) (lf 990888681219186736) (lf 466995) (lf 466995)) (node (lf 8657838173) (lf 999889286759956494) (lf 8657838173) (lf 8657838173)) (node (lf 141304358772929) (lf 8781695136252470034526) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 990895282651873420) (lf 1117002670294368300) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570810925) (lf 8781280757807751200776) (lf 68723570810925) (lf 68723570810925)) (node (lf 66527500738601) (lf 17181212800) (lf 66527500738601) (lf 66527500738601)) (lf 3260741)) (node (node (lf 125906229502117) (lf 720650710592782344) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695649) (lf 8781541966586139164680) (lf 141300197695649) (lf 141300197695649)) (node (lf 1007733) (lf 792723705108496416) (lf 1007733) (lf 1007733)) (lf 92369177608216))) (node (node (node (lf 90169349832837) (lf 139650862661696) (lf 90169349832837) (lf 90169349832837)) (node (lf 7449468943) (lf 15839158380) (lf 7449468943) (lf 7449468943)) (node (lf 6376087579) (lf 8191291194421656813580) (lf 6376087579) (lf 6376087579)) (node (lf 141304224653533) (lf 8117459208518689669180) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1253401) (lf 1135017067730141212) (lf 1253401) (lf 1253401)) (node (lf 2023615) (lf 1112511167039520838) (lf 2023615) (lf 2023615)) (node (lf 141302345375905) (lf 8781541969884674048014) (lf 141302345375905) (lf 141302345375905)) (lf 3211529)) (node (node (lf 105014032031887) (lf 1008916279774150708) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472885) (lf 87970057289736) (lf 139101174472885) (lf 139101174472885)) (node (lf 1117020815994978472) (lf 130854501072956) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3244369)) (node (node (lf 15503515783) (lf 806229005090111500) (lf 15503515783) (lf 15503515783)) (node (lf 127008023060679) (lf 9445732839631948070920) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056403) (lf 7674737335355692335136) (lf 2056403) (lf 2056403)) (lf 138548935098396))) (node (node (node (lf 1188963496369373188) (lf 136354475212896) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416622121) (lf 1071941381091909658) (lf 35737416622121) (lf 35737416622121)) (node (lf 1135030266232471708) (lf 9445777877827245113356) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304358985967) (lf 8781641079862801956934) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10404369013426366930962) (lf 7822257249148155150376) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953526441) (lf 1112516666074136668) (lf 12953526441) (lf 12953526441)) (node (lf 13134604257418583777378) (lf 9445804900524521013262) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3195163)) (node (node (lf 10625756967207516225564) (lf 1144030867007455316) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341871) (lf 8191047997842755108872) (lf 8523341871) (lf 8523341871)) (node (lf 138554371768492) (lf 129757136912476) (lf 138554371768492) (lf 138554371768492)) (lf 3244383)) (node (node (lf 128104984289445) (lf 1062947927746248716) (lf 128104984289445) (lf 128104984289445)) (node (lf 1958097) (lf 87970325725196) (lf 1958097) (lf 1958097)) (node (lf 16712114389) (lf 8781713116566119088160) (lf 16712114389) (lf 16712114389)) (lf 123156577386536))) (node (node (node (lf 147337511018500) (lf 7822284261949826400280) (lf 147337511018500) (lf 147337511018500)) (node (lf 434227) (lf 1071955128343183392) (lf 434227) (lf 434227)) (node (lf 17114603743) (lf 6493947546356924235790) (lf 17114603743) (lf 17114603743)) (node (lf 8658083905) (lf 8781650092559614853200) (lf 8658083905) (lf 8658083905))) (node (node (lf 51129505521677) (lf 9150620980841263448104) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222026797) (lf 1153051258992459884) (lf 35738222026797) (lf 35738222026797)) (node (lf 128108608643271) (lf 114359947362336) (lf 128108608643271) (lf 128108608643271)) (lf 3457327)) (node (node (lf 1008911880453079192) (lf 9372063005305799114848) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862567457) (lf 1062939681140604936) (lf 70922862567457) (lf 70922862567457)) (node (lf 8657952873) (lf 8191147086930162090010) (lf 8657952873) (lf 8657952873)) (lf 3408249)) (node (node (lf 1342130966965354530) (lf 1112510063769780238) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14430134419) (lf 738678309214486540) (lf 14430134419) (lf 14430134419)) (node (lf 8658034793) (lf 1044949473765949520) (lf 8658034793) (lf 8658034793)) (lf 138550008840236)))) (node (node (node (node (lf 1335429) (lf 123157785346106) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 13960110160) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510272537) (lf 8781442889593360089100) (lf 6510272537) (lf 6510272537)) (node (lf 68726792364093) (lf 8117504237917893689392) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 945853788618670227) (lf 7822194192156302082076) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 974887) (lf 1044938479656304700) (lf 974887) (lf 974887)) (node (lf 8657838161) (lf 1153011674090831886) (lf 8657838161) (lf 8657838161)) (node (lf 141303956119745) (lf 9445804950002544263272) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 52229017165851) (lf 9298167914032467279916) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714830349899919687724) (lf 5903597689503081414664) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 136904835915977) (lf 120958090969136) (lf 136904835915977) (lf 136904835915977)) (lf 3211591)) (node (node (lf 8412490009117514285188) (lf 846775145363636232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602264933595545760) (lf 8560226073697495678984) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 811059) (lf 1062939682751217696) (lf 811059) (lf 811059)) (lf 105563317338136))) (node (node (node (lf 4764852231) (lf 15302459492) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221927) (lf 15973376110) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332555767837) (lf 9445669791436188024844) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 8781641074365243818044) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101715631349897) (lf 9150620974244193681436) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361316282518) (lf 999913478498795600) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9445746397716005126304) (lf 8560226076996030562318) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178765)) (node (node (lf 8191210140627843104910) (lf 9150539925943575281722) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7084401006900703232156) (lf 108860778528776) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1941613) (lf 127556637229126) (lf 1941613) (lf 1941613)) (lf 3211609)) (node (node (lf 57727649128457) (lf 98417297686540) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614601) (lf 9445804897225986129928) (lf 114912455614601) (lf 114912455614601)) (node (lf 1728691) (lf 8781541979780278698016) (lf 1728691) (lf 1728691)) (lf 105563719991326))) (node (node (node (lf 110512261111943) (lf 136354743648356) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362477613) (lf 90170691313696) (lf 4362477613) (lf 4362477613)) (node (lf 53332690034775) (lf 87970459942926) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445881521099734106302) (lf 8781650087062056714310) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 86871888846994) (lf 1026930677478359080) (lf 86871888846994) (lf 86871888846994)) (node (lf 16711622825) (lf 1153042459476590643) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132901) (lf 103364428267546) (lf 130307766132901) (lf 130307766132901)) (lf 3178785)) (node (node (lf 123705863954589) (lf 1117015866312949856) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575583) (lf 7305631303900850290696) (lf 12953575583) (lf 12953575583)) (node (lf 7449960495) (lf 129757271130206) (lf 7449960495) (lf 7449960495)) (lf 3514795)) (node (node (lf 101716705222793) (lf 12013649934) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630351) (lf 108861046964236) (lf 1630351) (lf 1630351)) (node (lf 16980549813) (lf 936845490522816560) (lf 16980549813) (lf 16980549813)) (lf 138549740404776))) (node (node (node (lf 10470137988) (lf 1008916277895102488) (lf 10470137988) (lf 10470137988)) (node (lf 1482931) (lf 114360215797811) (lf 1482931) (lf 1482931)) (node (lf 1843297) (lf 6936696425724523053070) (lf 1843297) (lf 1843297)) (node (lf 70926889590849) (lf 9445777915210640457808) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 103914654638235) (lf 9297969755648862617644) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504349) (lf 76974940848136) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076870068535266394278) (lf 129753110380576) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359031)) (node (node (lf 15235063971) (lf 2023475) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421873) (lf 8117360100739585015816) (lf 106115691421873) (lf 106115691421873)) (node (lf 8657952817) (lf 7674737332057157451802) (lf 8657952817) (lf 8657952817)) (lf 3219847)) (node (node (lf 3288702989) (lf 10335182874) (lf 3288702989) (lf 3288702989)) (node (lf 761941) (lf 8191075021639542636556) (lf 761941) (lf 761941)) (node (lf 1153058410315284712) (lf 999920074561929308) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 105564793733166)))) (node (node (node (node (lf 89070240841860) (lf 139650460008506) (lf 89070240841860) (lf 89070240841860)) (node (lf 1062952877965025420) (lf 14765416540) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8120868889) (lf 8781496932788888633356) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672121417788) (lf 8781587024572645507120) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10671562903) (lf 7084360458003596869660) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 1071960077420576828) (lf 1515687) (lf 1515687)) (node (lf 123710025212113) (lf 8560081961807954444302) (lf 123710025212113) (lf 123710025212113)) (lf 1157563659344150720)) (node (node (lf 88521357615247) (lf 954873083842953262) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187757) (lf 7674485120582419595272) (lf 106115557187757) (lf 106115557187757)) (node (lf 136904835899561) (lf 130853695766576) (lf 136904835899561) (lf 136904835899561)) (lf 3162443)) (node (node (lf 3154452519) (lf 999897532694511624) (lf 3154452519) (lf 3154452519)) (node (lf 21744091220) (lf 8191345235418162102280) (lf 21744091220) (lf 21744091220)) (node (lf 2007267) (lf 7674638256163890004000) (lf 2007267) (lf 2007267)) (lf 138548666662936))) (node (node (node (lf 10134560903) (lf 17047289982) (lf 10134560903) (lf 10134560903)) (node (lf 855780697969049742) (lf 720660606197432346) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12839366271999406669852) (lf 8781641047976964751372) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513899808129212) (lf 8191291226307494019142) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101165338640520) (lf 900822190659158046) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362543145) (lf 1062963873282097232) (lf 4362543145) (lf 4362543145)) (node (lf 7181492323) (lf 8707854072781503954958) (lf 7181492323) (lf 7181492323)) (lf 3293453)) (node (node (lf 18144022470681) (lf 9150593972437638709312) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298010295745849426076) (lf 127552476479496) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7315693613) (lf 120960238452816) (lf 7315693613) (lf 7315693613)) (lf 3178845)) (node (node (lf 97318121824421) (lf 936847138179645452) (lf 97318121824421) (lf 97318121824421)) (node (lf 114362699792520) (lf 7305550241306580729868) (lf 114362699792520) (lf 114362699792520)) (node (lf 8121131109) (lf 8781587015776552484896) (lf 8121131109) (lf 8121131109)) (lf 136350046027806))) (node (node (node (lf 756688309476966532) (lf 139654620758136) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751766697) (lf 1112497970349654048) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332690001951) (lf 108861181181966) (lf 53332690001951) (lf 53332690001951)) (node (lf 2105473) (lf 8781713137456840015942) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 8265096200508301541416) (lf 1286173) (lf 1286173)) (node (lf 4094124059) (lf 1153057309192093790) (lf 4094124059) (lf 4094124059)) (node (lf 1062977070778040484) (lf 122056126218266) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408169)) (node (node (lf 106113677893785) (lf 8265105231896812109908) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 8707583853505326350344) (lf 17114325179) (lf 17114325179)) (node (lf 69826438324271) (lf 140753058660456) (lf 69826438324271) (lf 69826438324271)) (lf 3244397)) (node (node (lf 6789194545579406164104) (lf 846754799298174990) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1071978771065127054) (lf 127552744914956) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 991351) (lf 1071960076413943868) (lf 991351) (lf 991351)) (lf 102266124582956))) (node (node (node (lf 1171471) (lf 8412670144302153367576) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136882) (lf 127554355527731) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332690051105) (lf 8560009904213916385294) (lf 53332690051105) (lf 53332690051105)) (node (lf 8658034753) (lf 8781650099156684619868) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730843) (lf 900825490133614636) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 6493884492663606050824) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 12617809980) (lf 1908841) (lf 1908841)) (lf 3309885)) (node (node (lf 99517413499043) (lf 135802974158899) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744817) (lf 8781442887394336833544) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315726385) (lf 8191291202118238208026) (lf 7315726385) (lf 7315726385)) (lf 3441021)) (node (node (lf 7315234829) (lf 10738393120) (lf 7315234829) (lf 7315234829)) (node (lf 134155184283858) (lf 9445453618654073847820) (lf 134155184283858) (lf 134155184283858)) (node (lf 1153058410315186360) (lf 1062971568856858718) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 123156980039726))))) (node (node (node (node (node (lf 286725) (lf 123157382692916) (lf 286725) (lf 286725)) (node (lf 97318390243469) (lf 11812134960) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108003719927611542) (lf 999889286625738764) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114833147) (lf 1153052357497454702) (lf 17114833147) (lf 17114833147))) (node (node (lf 1215997190170861574) (lf 9371657643955939688476) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1098981675520925874) (lf 140748495257719) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332689952801) (lf 891802895702867982) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304359002305) (lf 8781713149551467921500) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 846764701413228684) (lf 1008916279237279788) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723839311917) (lf 8190984947447971807240) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274537) (lf 15570600040) (lf 7047274537) (lf 7047274537)) (lf 3178821)) (node (node (lf 125906229469349) (lf 9127223304) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728417) (lf 7674737322161552801800) (lf 141300197728417) (lf 141300197728417)) (node (lf 8657903665) (lf 8560289133987883630618) (lf 8657903665) (lf 8657903665)) (lf 3309953))) (node (node (node (lf 9463472261) (lf 126456722931776) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060943) (lf 15570231400) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376104027) (lf 8781541968785162420236) (lf 6376104027) (lf 6376104027)) (node (lf 139105067180221) (lf 8707863098672456384560) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671546503) (lf 954873082634993692) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 990900781685899334) (lf 1466519) (lf 1466519)) (node (lf 141302345474257) (lf 8781496933888400261134) (lf 141302345474257) (lf 141302345474257)) (lf 3547567)) (node (node (lf 122606352326799) (lf 9298023803242437673012) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100906021021) (lf 8781289765007005958152) (lf 139100906021021) (lf 139100906021021)) (node (lf 1049465172316979368) (lf 122058407919676) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342667)) (node (node (lf 15503515811) (lf 806222408020246540) (lf 15503515811) (lf 15503515811)) (node (lf 179227241136199) (lf 8560289124092278980616) (lf 179227241136199) (lf 179227241136199)) (node (lf 2023635) (lf 8117414157129253093408) (lf 2023635) (lf 2023635)) (lf 116558702215196))) (node (node (node (lf 13355835527) (lf 136353804124246) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 990876586591281178) (lf 1450033) (lf 1450033)) (node (lf 139103322218653) (lf 9445732841830971326476) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138711704186634747966) (lf 8191345269503022563398) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10404224882845128286226) (lf 900814494748737576) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416622761) (lf 1153035862406725683) (lf 12416622761) (lf 12416622761)) (node (lf 7315693667) (lf 8707908115977032499214) (lf 7315693667) (lf 7315693667)) (lf 3260687)) (node (node (lf 53330676293657) (lf 1008922878186094676) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523358271) (lf 6936669400828223897608) (lf 8523358271) (lf 8523358271)) (node (lf 138554371768492) (lf 140751448047696) (lf 138554371768492) (lf 138554371768492)) (lf 3342685)) (node (node (lf 128104447402121) (lf 999897532962947084) (lf 128104447402121) (lf 128104447402121)) (node (lf 22146793562) (lf 8781289767206029213708) (lf 22146793562) (lf 22146793562)) (node (lf 7852564533) (lf 8707908125872637149216) (lf 7852564533) (lf 7852564533)) (lf 102265856147496))) (node (node (node (lf 900812294652502148) (lf 7822194189957278826520) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105564995961000) (lf 1044923081459916832) (lf 105564995961000) (lf 105564995961000)) (node (lf 12913153249393756520478) (lf 129751902421006) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 70927023808609) (lf 9445723872015111913552) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 51129237069837) (lf 9150593959243499175976) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126004372998078618) (lf 1153049056546455603) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029942616135) (lf 96767761055776) (lf 61029942616135) (lf 61029942616135)) (lf 3309867)) (node (node (lf 1008894837821505688) (lf 9298167936022699835476) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1581121) (lf 936838891574001672) (lf 1581121) (lf 1581121)) (node (lf 8657952877) (lf 936838892781961242) (lf 8657952877) (lf 8657952877)) (lf 3506547)) (node (node (lf 1342104577880981538) (lf 936847138313863182) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6107603027) (lf 7674539165976971395084) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 1153030367264899142) (lf 2023655) (lf 2023655)) (lf 125355869110316)))) (node (node (node (node (lf 1161947396767268868) (lf 105565599039546) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 130304007577741) (lf 13288128563) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120885333) (lf 7674638245168773726220) (lf 8120885333) (lf 8120885333)) (node (lf 70926889492573) (lf 8560181059691454447664) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10403111059) (lf 6641602571436743295004) (lf 10403111059) (lf 10403111059)) (node (lf 974905) (lf 990888683031461936) (lf 974905) (lf 974905)) (node (lf 6510321697) (lf 1044925283033743374) (lf 6510321697) (lf 6510321697)) (node (lf 141304224751841) (lf 9445777922907221852254) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 990895282853224588) (lf 1144024268058640428) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723570810909) (lf 9445363544462503018504) (lf 68723570810909) (lf 68723570810909)) (node (lf 8121032745) (lf 103365904662576) (lf 8121032745) (lf 8121032745)) (lf 3293509)) (node (node (lf 125906229436549) (lf 720650715156185096) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197630113) (lf 9445624753240890982408) (lf 141300197630113) (lf 141300197630113)) (node (lf 958515) (lf 891802896910827552) (lf 958515) (lf 958515)) (lf 94568200896536))) (node (node (node (lf 1105927) (lf 14228717652) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 15838666860) (lf 61026049777679) (lf 61026049777679)) (node (lf 104576584825608357357961242) (lf 8560226075896518934540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653501) (lf 8560181066288524214332) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31338296188937) (lf 1144024266984898588) (lf 31338296188937) (lf 31338296188937)) (node (lf 1368215) (lf 1112516664597741638) (lf 1368215) (lf 1368215)) (node (lf 1153045214564942032) (lf 9445624756539425865742) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227913)) (node (node (lf 7010483411371519295630) (lf 1035937877538422836) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557073053) (lf 11006967816) (lf 106115557073053) (lf 106115557073053)) (node (lf 7449976939) (lf 140750105870396) (lf 7449976939) (lf 7449976939)) (lf 3260753)) (node (node (lf 8486285992611741450374) (lf 1112473779751305228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007083520135) (lf 8781695088973470040072) (lf 127007083520135) (lf 127007083520135)) (node (lf 2056371) (lf 8191246169420499304480) (lf 2056371) (lf 2056371)) (lf 139648446742556))) (node (node (node (lf 1188972292462395396) (lf 138553498501216) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288719401) (lf 1071955127940530202) (lf 3288719401) (lf 3288719401)) (node (lf 138553499295900) (lf 8781713105571002810380) (lf 138553499295900) (lf 138553499295900)) (node (lf 141304358887647) (lf 9445723866517553774662) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10404369013426501148690) (lf 900825489865179176) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953526425) (lf 1071977664975962163) (lf 12953526425) (lf 12953526425)) (node (lf 130307766132963) (lf 87971265249306) (lf 130307766132963) (lf 130307766132963)) (lf 3277083)) (node (node (lf 10625756967207516225560) (lf 1008923977697722454) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341855) (lf 8707556831907562078216) (lf 8523341855) (lf 8523341855)) (node (lf 1957999) (lf 130856648556636) (lf 1957999) (lf 1957999)) (lf 3277151)) (node (node (lf 101716168319113) (lf 1071955127001006092) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712271) (lf 11007000588) (lf 1712271) (lf 1712271)) (node (lf 16712114357) (lf 9445795903220870905888) (lf 16712114357) (lf 16712114357)) (lf 125355600674856))) (node (node (node (lf 147337511141389) (lf 9371810764144247308312) (lf 147337511141389) (lf 147337511141389)) (node (lf 483379) (lf 98418103189552) (lf 483379) (lf 483379)) (node (lf 15101321375) (lf 7674539167076483022862) (lf 15101321375) (lf 15101321375)) (node (lf 70927023611969) (lf 9445732879214366670928) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 51131384602653) (lf 6862999537914772619308) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026781) (lf 1153052355081388083) (lf 35738222026781) (lf 35738222026781)) (node (lf 131407277777095) (lf 120957017227296) (lf 131407277777095) (lf 131407277777095)) (lf 3391797)) (node (node (lf 1008911880453062808) (lf 9372081019704308629600) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 70922862469153) (lf 1071946880395362312) (lf 70922862469153) (lf 70922862469153)) (node (lf 7449944145) (lf 8781442897289941483546) (lf 7449944145) (lf 7449944145)) (lf 3424633)) (node (node (lf 1342130966965370914) (lf 1044933529370951694) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 117661972979858) (lf 6493974566855176880140) (lf 117661972979858) (lf 117661972979858)) (node (lf 113643749955258445950943288) (lf 1062963872275464272) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 139649520484396)))) (node (node (node (node (lf 1204359) (lf 125356808634426) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 13959618640) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120885273) (lf 7305757406889440149516) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658419804) (lf 8191291214212866113584) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2080579607) (lf 8264916049926136627228) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 1062952878165819452) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510223393) (lf 7305703364793423233038) (lf 6510223393) (lf 6510223393)) (lf 1157564759124410560)) (node (node (lf 52229017165839) (lf 7822284274044454305838) (lf 52229017165839) (lf 52229017165839)) (node (lf 95509714830349899919622172) (lf 738668413341253640) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 136904835915945) (lf 122057602613296) (lf 136904835915945) (lf 136904835915945)) (lf 3227975)) (node (node (lf 8412526037914533249156) (lf 936823494652878856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595480224) (lf 8707800026287440527368) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 111830139851395718072385586) (lf 1071946882005975072) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 13423018008))) (node (node (node (lf 4764917767) (lf 15436677222) (lf 4764917767) (lf 4764917767)) (node (lf 105015240155279) (lf 17180917811) (lf 105015240155279) (lf 105015240155279)) (node (lf 68725987057693) (lf 8191345237617185357836) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104127525053) (lf 8560289152679581302844) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 828750302635278472) (lf 7822176178857304195102) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515577) (lf 1044949469739221043) (lf 1515577) (lf 1515577)) (node (lf 1153045214564843680) (lf 8781587005880947834894) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3195149)) (node (node (lf 8191210140627843072142) (lf 954873085050912832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401697964) (lf 114358336749576) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7315742821) (lf 129755660517446) (lf 7315742821) (lf 7315742821)) (lf 3227993)) (node (node (lf 10920940896786848227366) (lf 846775145632071692) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128106595147913) (lf 78074720927756) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224480056518695862450) (lf 9445624766435030515744) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 13423067166))) (node (node (node (lf 110511187370117) (lf 136354877866086) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477609) (lf 98417297850400) (lf 4362477609) (lf 4362477609)) (node (lf 69825498701915) (lf 11007016974) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881521099733975230) (lf 9445732873716808532038) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 102265185861787) (lf 1035937876733116456) (lf 102265185861787) (lf 102265185861787)) (node (lf 16711622809) (lf 1153042462899437660) (lf 16711622809) (lf 16711622809)) (node (lf 134705812644005) (lf 108861986488346) (lf 134705812644005) (lf 134705812644005)) (lf 3211553)) (node (node (lf 106113677910169) (lf 1035953272043389028) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 8117288043145546956808) (lf 17114341567) (lf 17114341567)) (node (lf 8523735143) (lf 130856782774366) (lf 8523735143) (lf 8523735143)) (lf 3391845)) (node (node (lf 128105521225897) (lf 9530433550) (lf 128105521225897) (lf 128105521225897)) (node (lf 1958111) (lf 114358605185036) (lf 1958111) (lf 1958111)) (node (lf 16443547861) (lf 990888686051360816) (lf 16443547861) (lf 16443547861)) (lf 139649252048936))) (node (node (node (lf 11543879812) (lf 1117002668952191000) (lf 11543879812) (lf 11543879812)) (node (lf 1532083) (lf 114361223118928) (lf 1532083) (lf 1532083)) (node (lf 6510338141) (lf 7305631307199385174030) (lf 6510338141) (lf 6510338141)) (node (lf 8658067553) (lf 8781713142954398154832) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682651) (lf 7084387488397454164012) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860085) (lf 5682227753418909384712) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076843046387410583718) (lf 130852622024736) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522871)) (node (node (lf 1017911383462019235) (lf 135800021213210) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115691421857) (lf 8191147077034557440008) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449747505) (lf 8560181047596826542106) (lf 7449747505) (lf 7449747505)) (lf 3375485)) (node (node (lf 7315267629) (lf 12013748250) (lf 7315267629) (lf 7315267629)) (node (lf 134155184283858) (lf 8560009903114404757516) (lf 134155184283858) (lf 134155184283858)) (node (lf 9445854497302812360888) (lf 1062970469345230940) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 13423198254)))) (node (node (node (node (lf 1089541) (lf 13423345728) (lf 1089541) (lf 1089541)) (node (lf 1062952877763625100) (lf 14764925020) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120967193) (lf 7674737324360576057356) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792886373586534460) (lf 8560280138883256778800) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268893319) (lf 900818891990007836) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 1112519962461585468) (lf 1515671) (lf 1515671)) (node (lf 141302345490653) (lf 8707655914397899292686) (lf 141302345490653) (lf 141302345490653)) (lf 3162371)) (node (node (lf 105014166282395) (lf 1026930677881012270) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187741) (lf 8117206978352254140424) (lf 106115557187741) (lf 106115557187741)) (node (lf 128108474212521) (lf 140749300564016) (lf 128108474212521) (lf 128108474212521)) (lf 3195211)) (node (node (lf 6912548903) (lf 1044933528968298504) (lf 6912548903) (lf 6912548903)) (node (lf 21743960068) (lf 8560280116893024223240) (lf 21743960068) (lf 21743960068)) (node (lf 2007251) (lf 8117360113933724549152) (lf 2007251) (lf 2007251)) (lf 139648178307096))) (node (node (node (lf 11208302727) (lf 123159530176596) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731410598) (lf 90170288660506) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12839492374438441861148) (lf 9445723834631716569100) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9335178535360133824700) (lf 8560226107782356140102) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 828750302635278472) (lf 8265006123018195828766) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825541145) (lf 1112518864292118608) (lf 3825541145) (lf 3825541145)) (node (lf 15504023779) (lf 8781641049076476379150) (lf 15504023779) (lf 15504023779)) (lf 3326221)) (node (node (lf 53328528793629) (lf 9298167925027583557696) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808193998979228) (lf 129751499767816) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 68726792429613) (lf 122059750096976) (lf 68726792429613) (lf 68726792429613)) (lf 3195229)) (node (node (lf 92919941079177) (lf 1112503466565697548) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249747592) (lf 7674485122781442850828) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8121131061) (lf 8191345248612301635616) (lf 8121131061) (lf 8121131061)) (lf 138549069316126))) (node (node (node (lf 900803497552822404) (lf 139654889193596) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 864788446912544936) (lf 936836688792412192) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825498701855) (lf 114358739402766) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841401) (lf 9445804931310846591046) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 18143888236557) (lf 9150539916047970631720) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665754) (lf 1062977067421630568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099005867797004452) (lf 129752707727386) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3424553)) (node (node (lf 123705863938201) (lf 8412679184486756958292) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 8781370829800298774536) (lf 12819226783) (lf 12819226783)) (node (lf 17114718439) (lf 130857722298476) (lf 17114718439) (lf 17114718439)) (lf 3285391)) (node (node (lf 8560081976655523119240) (lf 846775145766289422) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1712209) (lf 129751768203276) (lf 1712209) (lf 1712209)) (node (lf 1040503) (lf 936857585150722118) (lf 1040503) (lf 1040503)) (lf 105564659515436))) (node (node (node (lf 1215997190170861574) (lf 9150539907251877609496) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 103916265447589) (lf 130852890460211) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510338129) (lf 8781370833098833657870) (lf 6510338129) (lf 6510338129)) (node (lf 8657838145) (lf 9445732885811436437596) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914654638221) (lf 9298023798844391161900) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977645) (lf 6936606350433440595976) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047274597) (lf 13288898630) (lf 7047274597) (lf 7047274597)) (lf 3350935)) (node (node (lf 125906229436579) (lf 135804450734131) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744801) (lf 7305757404690416893960) (lf 141300197744801) (lf 141300197744801)) (node (lf 8657936465) (lf 8560226083593100328986) (lf 8657936465) (lf 8657936465)) (lf 3539325)) (node (node (lf 33538393350157) (lf 1343539) (lf 33538393350157) (lf 33538393350157)) (node (lf 16376365269) (lf 792723703766319116) (lf 16376365269) (lf 16376365269)) (node (lf 8523849851) (lf 1071978768111616094) (lf 8523849851) (lf 8523849851)) (lf 136351119769646))))) (node (node (node (node (node (lf 155655) (lf 126455917625396) (lf 155655) (lf 155655)) (node (lf 130304007577765) (lf 16577331248) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568553853078) (lf 1071946880663797772) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 7674737344151785357360) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222791) (lf 8264898035527627112476) (lf 11745222791) (lf 11745222791)) (node (lf 1098979476296319140) (lf 1112497971423395888) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 70925010329633) (lf 936838891976654862) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358969569) (lf 9445804943405474496604) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 990879889489084556) (lf 1026930677746794540) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311901) (lf 8559919828922833928200) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121032805) (lf 15839035500) (lf 8121032805) (lf 8121032805)) (lf 3195205)) (node (node (lf 125905424130181) (lf 12013600776) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115288670369) (lf 8117459179931387346952) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047094321) (lf 8781650062872800903194) (lf 7047094321) (lf 7047094321)) (lf 85772107743256))) (node (node (node (lf 11074084997) (lf 136352327729216) (lf 11074084997) (lf 11074084997)) (node (lf 3154436111) (lf 16577790056) (lf 3154436111) (lf 3154436111)) (node (lf 6241869851) (lf 9445624755439914237964) (lf 6241869851) (lf 6241869851)) (node (lf 141304224719085) (lf 8781650074967428808752) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429708439) (lf 1008916278163537948) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 1112510067527876678) (lf 1564839) (lf 1564839)) (node (lf 123709890896033) (lf 7674737325460087685134) (lf 123709890896033) (lf 123709890896033)) (lf 3383707)) (node (node (lf 87421577519247) (lf 9371810779537410097204) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138605) (lf 9445372551661757775880) (lf 106115557138605) (lf 106115557138605)) (node (lf 9150634525732254580904) (lf 127555966140476) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178833)) (node (node (lf 11745419399) (lf 12013633548) (lf 11745419399) (lf 11745419399)) (node (lf 179226167271430) (lf 8707863076682223829000) (lf 179226167271430) (lf 179226167271430)) (node (lf 2023603) (lf 8560136014899087638560) (lf 2023603) (lf 2023603)) (lf 123155772080156))) (node (node (node (lf 7305658333200028598407) (lf 139652339056726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189365801) (lf 1112511164086730778) (lf 26941189365801) (lf 26941189365801)) (node (lf 138553499295956) (lf 8707908114877520871436) (lf 138553499295956) (lf 138553499295956)) (node (lf 115457138711704186634616894) (lf 8560280150977884684358) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10404368998033204142098) (lf 8486276985408123666472) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416622745) (lf 1153057308252569680) (lf 12416622745) (lf 12416622745)) (node (lf 7315726437) (lf 8781695092272004923406) (lf 7315726437) (lf 7315726437)) (lf 3326223)) (node (node (lf 10625612834976808796184) (lf 1035944475950366804) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228341791) (lf 7674539163777948139528) (lf 4228341791) (lf 4228341791)) (node (lf 15906668716) (lf 122060555403356) (lf 15906668716) (lf 15906668716)) (lf 3162463)) (node (node (lf 101716705222821) (lf 1044933529236733964) (lf 101716705222821) (lf 101716705222821)) (node (lf 1712327) (lf 9445372553860781031436) (lf 1712327) (lf 1712327)) (node (lf 16980582645) (lf 8781695102167609573408) (lf 16980582645) (lf 16980582645)) (lf 105564391079976))) (node (node (node (lf 1155085) (lf 7084333434206809341976) (lf 1155085) (lf 1155085)) (node (lf 105564995944616) (lf 1062947929088426016) (lf 105564995944616) (lf 105564995944616)) (node (lf 12913288357932669026334) (lf 130851414065166) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 70927023808577) (lf 8560289163674697580624) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 51131384569883) (lf 8486529186987256873000) (lf 51131384569883) (lf 51131384569883)) (node (lf 1548349) (lf 1153057309863182440) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118798886) (lf 103364830920736) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326251)) (node (node (lf 8265006124671624773784) (lf 9150593984532266614870) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738221944865) (lf 990882087102545928) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449976913) (lf 999889287565262874) (lf 7449976913) (lf 7449976913)) (lf 3539315)) (node (node (lf 1342130966160048162) (lf 990869989521514510) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 12470404365078758055954) (lf 8191048000041778364428) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 2023639) (lf 990906278237405264) (lf 2023639) (lf 2023639)) (lf 126455380754476)))) (node (node (node (node (lf 1106053) (lf 13423296570) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 13289021510) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167513) (lf 8117360102938608271372) (lf 5839167513) (lf 5839167513)) (node (lf 70926889492541) (lf 8707755012281399296048) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161207443) (lf 6862963500321660567580) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 1112497972228702268) (lf 516147) (lf 516147)) (node (lf 70925010313297) (lf 1062939681543258126) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224751809) (lf 8781713150650979549278) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1302559) (lf 8265096202707324796972) (lf 1302559) (lf 1302559)) (node (lf 68723570745373) (lf 78074452492296) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108608659657) (lf 108863462883376) (lf 128108608659657) (lf 128108608659657)) (lf 3342661)) (node (node (lf 6641602578041397330052) (lf 98417297653768) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7121298999747529801888) (lf 8117504215927661133832) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 974947) (lf 990882088713158688) (lf 974947) (lf 974947)) (lf 95667712540696))) (node (node (node (lf 1006706695) (lf 14362935382) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122137102) (lf 16577822828) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1810525) (lf 8707800028486463782924) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 8781541995173441486908) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2214797321) (lf 8265096193911231774748) (lf 2214797321) (lf 2214797321)) (node (lf 2023591) (lf 1062958375723958342) (lf 2023591) (lf 2023591)) (node (lf 1013431976714698912) (lf 8117504219226196017166) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260681)) (node (node (lf 8191075032088930599054) (lf 9298023806540972556346) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472861) (lf 96766150443016) (lf 139101174472861) (lf 139101174472861)) (node (lf 893035) (lf 114362497499206) (lf 893035) (lf 893035)) (lf 3342673)) (node (node (lf 1384489) (lf 720652909616037900) (lf 1384489) (lf 1384489)) (node (lf 15503909063) (lf 9445777875628221857800) (lf 15503909063) (lf 15503909063)) (node (lf 1859795) (lf 8560181050895361425440) (lf 1859795) (lf 1859795)) (lf 98966650126366))) (node (node (node (lf 9740061028098481635332) (lf 139653010145376) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362477615) (lf 1112519960179884058) (lf 4362477615) (lf 4362477615)) (node (lf 138553297895580) (lf 9445804899425009385484) (lf 138553297895580) (lf 138553297895580)) (node (lf 141304358887615) (lf 8560289158177139441734) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 87421711769747) (lf 954873083440300072) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 1071977669606621276) (lf 16711688377) (lf 16711688377)) (node (lf 128108474425509) (lf 11007115290) (lf 128108474425509) (lf 128108474425509)) (lf 3293467)) (node (node (lf 10625756967207516209176) (lf 1035945575461994582) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575611) (lf 738678308946051080) (lf 12953575611) (lf 12953575611)) (node (lf 7449960551) (lf 140752253354076) (lf 7449960551) (lf 7449960551)) (lf 3318163)) (node (node (lf 128105521160357) (lf 1153019920293822476) (lf 128105521160357) (lf 128105521160357)) (node (lf 1827015) (lf 96766418878476) (lf 1827015) (lf 1827015)) (node (lf 16980549861) (lf 9445804910420125663264) (lf 16980549861) (lf 16980549861)) (lf 126455112319016))) (node (node (node (lf 1206988891270258692) (lf 954873082366558232) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 417827) (lf 103365099356211) (lf 417827) (lf 417827)) (node (lf 17114587351) (lf 738678309348704270) (lf 17114587351) (lf 17114587351)) (node (lf 8658067577) (lf 8707908152260916215888) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569869) (lf 7084360466799689891884) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311931) (lf 1153057310265835630) (lf 68723839311931) (lf 68723839311931)) (node (lf 131407277777063) (lf 122056528871456) (lf 131407277777063) (lf 131407277777063)) (lf 3424565)) (node (node (lf 319523) (lf 9150621013826612281444) (lf 319523) (lf 319523)) (node (lf 96718788228421268288241712) (lf 1153011673688178696) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449944113) (lf 8560136011600552755226) (lf 7449944113) (lf 7449944113)) (lf 3449251)) (node (node (lf 1417261) (lf 1062947927880466446) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 6936696424625011425292) (lf 1744981) (lf 1744981)) (node (lf 141303956283625) (lf 1071971071530221648) (lf 141303956283625) (lf 141303956283625)) (lf 98967723868206)))) (node (node (node (node (lf 1335431) (lf 136351925076026) (lf 1335431) (lf 1335431)) (node (lf 846773498580074636) (lf 16577593424) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120967253) (lf 8117414146134136815628) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672658419772) (lf 8560226095687728234544) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838675991) (lf 9297933718055750565916) (lf 5838675991) (lf 5838675991)) (node (lf 1515699) (lf 1112518862949941308) (lf 1515699) (lf 1515699)) (node (lf 8657838113) (lf 7674638246268285353998) (lf 8657838113) (lf 8657838113)) (lf 1157564759124213952)) (node (node (lf 52228882915343) (lf 7896071250339426730030) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714816837451367415836) (lf 6493893499862860808200) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 128108608430249) (lf 127555160834096) (lf 128108608430249) (lf 128108608430249)) (lf 3260743)) (node (node (lf 8412526040113556504708) (lf 936847137911209992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933327044768) (lf 8781587002582412951560) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2023669) (lf 1153011675298791456) (lf 2023669) (lf 2023669)) (lf 123155503644696))) (node (node (node (lf 4765048839) (lf 16644636792) (lf 4765048839) (lf 4765048839)) (node (lf 131404458762415) (lf 17181335680) (lf 131404458762415) (lf 131404458762415)) (node (lf 68725718556701) (lf 8560280119092047478796) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131196) (lf 8781695117560772362300) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 87971199107208) (lf 8264898036627138740254) (lf 87971199107208) (lf 87971199107208)) (node (lf 4362543157) (lf 1044949474772582480) (lf 4362543157) (lf 4362543157)) (node (lf 1153045214430625952) (lf 9445669792535699652622) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3244301)) (node (node (lf 8191210140077751713934) (lf 1008916280579457088) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697948) (lf 120955406614536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8389501035) (lf 130855172161606) (lf 8389501035) (lf 8389501035)) (lf 3277145)) (node (node (lf 89464347826477860678582280) (lf 891811141905858572) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035209) (lf 5903597691702104670220) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007157) (lf 8191291205416773091360) (lf 2007157) (lf 2007157)) (lf 117658348077086))) (node (node (node (lf 110512261111941) (lf 138553901154406) (lf 110512261111941) (lf 110512261111941)) (node (lf 106114751783085) (lf 891800691847618592) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332690034719) (lf 96766553096206) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445881518900173848766) (lf 8781695123058330501190) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 102265051635858) (lf 1117002670025932840) (lf 102265051635858) (lf 102265051635858)) (node (lf 9150449853405299277976) (lf 1044957166320730163) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 134706081079461) (lf 114359544709146) (lf 134706081079461) (lf 134706081079461)) (lf 3277089)) (node (node (lf 123705863954585) (lf 1117018065336205412) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325103) (lf 8191075019440519381000) (lf 12819325103) (lf 12819325103)) (node (lf 7449927727) (lf 129757942218856) (lf 7449927727) (lf 7449927727)) (lf 3359079)) (node (node (lf 128104984289417) (lf 720654009127665678) (lf 128104984289417) (lf 128104984289417)) (node (lf 1826959) (lf 120955675049996) (lf 1826959) (lf 1826959)) (node (lf 16443547829) (lf 999895885306118192) (lf 16443547829) (lf 16443547829)) (lf 95669054717996))) (node (node (node (lf 11544002701) (lf 7896161310237346398232) (lf 11544002701) (lf 11544002701)) (node (lf 1466531) (lf 135803646017616) (lf 1466531) (lf 1466531)) (node (lf 53332690051153) (lf 7674566188674247294990) (lf 53332690051153) (lf 53332690051153)) (node (lf 8658067521) (lf 9445804936808404729936) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386186381) (lf 900822191598682156) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 5903588682303826657288) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076870068535266164902) (lf 140748226822176) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035)) (node (node (lf 95119098552483) (lf 135800423866400) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197744829) (lf 8560081958509419560968) (lf 141300197744829) (lf 141300197744829)) (node (lf 8657936489) (lf 8781541976481743814682) (lf 8657936489) (lf 8657936489)) (lf 3391869)) (node (node (lf 4094009357) (lf 10737836064) (lf 4094009357) (lf 4094009357)) (node (lf 14765695186) (lf 8707583855704349605900) (lf 14765695186) (lf 14765695186)) (node (lf 1153058410315284664) (lf 1071977668599988316) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 116559910174766)))) (node (node (node (node (lf 872488965) (lf 116561118134336) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 14899634270) (lf 1433647) (lf 1433647)) (node (lf 1549304248956272724) (lf 8191246158425383026700) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 141304224768237) (lf 8707854091473201627184) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 14429659287) (lf 7084387479601361141788) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 936857579513495603) (lf 2023609) (lf 2023609)) (node (lf 123710025212065) (lf 7305757407988951777294) (lf 123710025212065) (lf 123710025212065)) (lf 3227907)) (node (node (lf 122606352326811) (lf 8265096203806836424750) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472891) (lf 8190993954647226564616) (lf 139101174472891) (lf 139101174472891)) (node (lf 136904835670185) (lf 108864268189756) (lf 136904835670185) (lf 136904835670185)) (lf 3244363)) (node (node (lf 11745435815) (lf 1112516660436992008) (lf 11745435815) (lf 11745435815)) (node (lf 21744091140) (lf 8707854069482969071624) (lf 21744091140) (lf 21744091140)) (node (lf 2007219) (lf 8191147090228696973344) (lf 2007219) (lf 2007219)) (lf 86871887822876))) (node (node (node (lf 13355786375) (lf 125358553464916) (lf 13355786375) (lf 13355786375)) (node (lf 1071953480082833550) (lf 98417297801242) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12839492372788973043740) (lf 8560289126291302236172) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872510601273245884) (lf 8707800060372300988486) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 101165808427144) (lf 9150539910550412492830) (lf 101165808427144) (lf 101165808427144)) (node (lf 8120639529) (lf 1071971067906097203) (lf 8120639529) (lf 8120639529)) (node (lf 15504007331) (lf 9445723835731228196878) (lf 15504007331) (lf 15504007331)) (lf 3162383)) (node (node (lf 35736342749209) (lf 9371954901322555981888) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592315) (lf 130851011411976) (lf 4362592315) (lf 4362592315)) (node (lf 13429788191944845590572) (lf 127557308317776) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244381)) (node (node (lf 128104447402149) (lf 990868890009886732) (lf 128104447402149) (lf 128104447402149)) (node (lf 127556839325832) (lf 8117206980551277395980) (lf 127556839325832) (lf 127556839325832)) (node (lf 8389566549) (lf 8560280130087163756576) (lf 8389566549) (lf 8389566549)) (lf 139648580960286))) (node (node (node (lf 900812293645844612) (lf 900806797093486616) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 864788446912544936) (lf 936847139521822752) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825364451359) (lf 120955809267726) (lf 69825364451359) (lf 69825364451359)) (node (lf 8658083965) (lf 8191345275000580702288) (lf 8658083965) (lf 8658083965))) (node (node (lf 33537319477275) (lf 8265105207707556298792) (lf 33537319477275) (lf 33537319477275)) (node (lf 138001394393243) (lf 1071984262045827123) (lf 138001394393243) (lf 138001394393243)) (node (lf 1099008066820260004) (lf 130852219371546) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162411)) (node (node (lf 123708011454621) (lf 9150548947436481200212) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325167) (lf 9445453616455050592264) (lf 17114325167) (lf 17114325167)) (node (lf 140203773452463) (lf 140753327095916) (lf 140203773452463) (lf 140203773452463)) (lf 3482023)) (node (node (lf 8560118005452542083208) (lf 891790796242968590) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 22549364817) (lf 130851279847436) (lf 22549364817) (lf 22549364817)) (node (lf 974951) (lf 990900780679266374) (lf 974951) (lf 974951)) (lf 13423181868))) (node (node (node (lf 148436083138566) (lf 8265105198911463276568) (lf 148436083138566) (lf 148436083138566)) (node (lf 134702859460773) (lf 130853897535598) (lf 134702859460773) (lf 134702859460773)) (node (lf 8657838175) (lf 9445453619753585475598) (lf 8657838175) (lf 8657838175)) (node (lf 116061638510497148659564608) (lf 8707908158857985982556) (lf 116061638510497148659564608) (lf 116061638510497148659564608))) (node (node (lf 121506840682637) (lf 9371810775139363586092) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977629) (lf 7305541231908302716936) (lf 35738221977629) (lf 35738221977629)) (node (lf 66527500755045) (lf 13959987280) (lf 66527500755045) (lf 66527500755045)) (lf 3375425)) (node (node (lf 99517413531813) (lf 135805256138803) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557171377) (lf 8117414143935113560072) (lf 106115557171377) (lf 106115557171377)) (node (lf 8657936433) (lf 8781587012478017601562) (lf 8657936433) (lf 8657936433)) (lf 3359103)) (node (node (lf 59926672416781) (lf 1466532) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376054855) (lf 891802895568650252) (lf 6376054855) (lf 6376054855)) (node (lf 8389615675) (lf 1153043561404432478) (lf 8389615675) (lf 8389615675)) (lf 102266661453876))))))
set_option maxRecDepth 524288 in
private def p28509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3234ec69d00193c7e07880728ab3178478f434b86961562781c5e51e0509062f182409dd3179477448db8bc2236a76cc5e11db117ee2f085fa90ff178443f4edb8bca3b6a0f1c5e503c519462f1865085cb09d417246598bc61962329c5e30ca517e62f085f88beb17842fa45f38bc217ca32bc5e30cad024e13c8092850b09cc14244f58bca13d274dc5e51d3513e62f284f889e317942784e998bca3a62279c5e509e513de2f284f682eb09dc0ba44018bce1002204c5e70811100e2f38402880f179c2034f478b4e3d1a441c51b11053ea61f784488e9b1d743a64fa78e0e1aaa7d2c11b01a605a400a808d06f20e1c045823105653e8e1c38f9a812f00cc35586c10e26012c026807f01020e9c04b834903363e627d0c6ab0d82012c03f80ab021e05927cdc03b1f353e7e1bc823704c93e7627185249f3700f41594f999e86012c379c2bd0de5237646e81b49f2f03fc7ac46b1881e012a032c6fd0d61018e031800f00c93e56309843c9f2700c47a14f91815e12340a74f8f80623e020ccc1cf056506460cc801303211bd60118ed283b3076415946cf8d461b3a14ac2950e061bd2365c7730d953bbe0a7873d9dde1cf27c6c52b0a5212f427c45ef8bde1a6a7c5c5811a693e2601381d103313e1e35586b58ee61ad20eec18303b93da61b68d2c8e831d043ae870a8dbf3da436f4f85853208f27bec3531efa04d27c1c6b50ee61aac7c0c0af00953dfe41588210cca209a7bec29d071d3dee5ea80ef1a751d8e3b185949ef3032c00581ea9eef005c0c94f75815e1e4a7b9c0df19ad3dc601184c71da53dbe246843a9edb3d343944f6b87e63c2a7b4c7710e093d9e0cf823c9ecb1c1c36a42e184ea0b827b1c039004a017a7b0c36702953d7e01380b3039a01927aec2210fad3d6e30382e09eb300940394f5789023d56057814e9ea70b341c74f5188f210f27a7c1b315fd1af637e86bc8daf1d7436b4f4d8ee61cf2202c5e708093d2e07f80729e93007c0354f47854616c42794f45820205b27a1c01f00991b363ae86cc9e83080c12e4f3f86fa0e2c1594e7d84f209dc00d4e6d891212546de4e5f891230d2245c48b1cbe11f42448e7c9cbf122c73284751cd9122e23f84930916397a79ec01100f13cee090812305653b9e0ce81808cab178c1ad8ee68c8b178c32a45598bfa177432f85590c893ce613982c705093cde02586bf8d7e1dc43544137853a0a6409b4f35893e1132799c02f00d61ad43b986ab00951c9639283c49e63008c797c3df073a3cb638387289e57008c794c06b1e4f0f7c792c6bd0dfa1cba2fbc5e10bed3c8e03586b7009a1ab63b486ac9e430fbc2234ebf8bc23afa78fc2d51d7d0b7613680c305b93c7613682dc8f030a6405c477f8f021dfa78dc5e105a617d278cc42b022e031a78bc2a9072d3c560af83949e270fcc1ce4f119e0a01aa787c6c10e0f1dcc3834f0d8d921aca785c0231e0e01a2784c06b1e0f0e74782c6bd0dfa1c3a3b7c7150ed21b0a377c76f0ddd1bde3c086f69e07068427a4f0186a23c02141c5cf059609cc195818505053b8e2f082d31dc53c060cf825904753bfe2f08ee28de706d414a86f30db13bf626a81948de303bc69346a58d4a1bc213dc26b04f53bee2f186050ca13be6139832b0586174c1424ef7822e33323b6c76f0ed93bd62e78638851309cc1444ef384e60b0c1424cd381ba334a376cccd01c6339a099c6ed0ed504be09782a902653bc635a8eef8ee61b52776ccd301ca348a775c5d30c711d862f085cd059217d2353c6a70ec21652774c4bd09e91bb63bc86ec9dcf182432a4ee58e021b763b786dc8eaf1e043ab4ee38b8e17d2770c0eb19993b7e2d682b29dbb175c14348e584660aca470c0e501ba33b246fc27305050a1e139828691bb1d5c3c086d884831814329423f847e0a9c12048d982e206b231fc27505c21684159428184e60a0231dc63f0b3218ea171c2750c0e0b8a441c5e10b9221fa270c5e111b1136e2f281a5097e13ca1ccc4db0b36138205fc3f318bd02de05f829d016d0e561cc829907290dee1c4837b05652206109802900e91d6e3ad87098ed21c223c1c2cb03c21d7e15383908bf70b3c2fd47338e0e1dcc39943fd8bc20b4c2fd43f787ee16741fe46eb840a01d2324c5dd0696192411787830ebe1baa0f1c1a109ed07760ee829b03c521fe16985f890fb21fc43e88810816220a46dc2d50bf5236616a85f8881b103447088e508162372206c8d911be103446d48d98822105c46c487f90ee21fc206887890ef104420b88769db706a425e84f29db317242f94ed78ee21b7a76ac4c700420e7a769c06b0d431adc3508709073d3b4616183929d9f1ae4372c75d0e811a8e35186e49d9b0b2c0ed4ecb87960f3412146e18ee61b82764c0331d8f08940404ec581023a8e75186e09d8700c40264ec18a62088c0f34ebf8b8e17da75ec01700263aee0eb805e8e231dc438846f38f021bca75cc35104853ade10f82609d6b072402f4eb38dbe1dc43594eb180660202757c1d100bd3ab627289089d571acc754c7710d7d3a9e05882b28d931dc43644ea58d963a8e3b986c09d4317940d082b29d3f05e40c3801a9d3b0b340ad80b89d3706a427c48eb89fa14244754e99834213ca74bc1d503860aca74ac2b705d20dba0c0c4b909cd05de0bb81810035) (ReplayFast.packedGroup 6 0x257e0118f0892b700bc02641b3804206ca43ecea91d6117b67528f18883721f420d85ed0826103c4b145ed92be10644b3441b883617b420a895a91a7234c284850d12ad234e46b850711a54426296869ea20f03ac78551058eca031a881c42701c23dba880c6b70d6a1c24394839d07be0fbc239844aa1ff00cc1d450fd89120f7a87dc023219543e60129076a1ef040c87ac20900ed43ce1c08262a1e303d406950ef8e8210fa876c39d0e8210ea7eecfdd01a5091e00f802f0eee01fc7a1804b06920254123819b0c8d43ae0f981e4a1d314bc0f550e780620e9a797c48907e63cba872c0e521c7008c03441b7857606da870c1a909e53b9615684f4836f06dc1b8cee506e1437e11181e8a1bb03fc22450db8b2e16941fc50d986623ce286bc6050c893d462128f50a127045c215909300fd1b6e35b86b50e121b6c1cf436186c2196286ac0db03de01ba869c60b0a91418601486ea8db700c43558713009601341d482bd20c1132e0da86db09953e9607a8fa48e7303d422446db8e721b6a868c53b073d433e39783dea19b3c9485250cb81d601a2864c495218f3e3c851d0a307bd431607f904482cb047c0b24fdf9fbe1aa2861c3c50dca10e2860c5e10a4542fe0e590bd840e099a85dc00d0d6d41d67ea842520e942e61c68125824a05a281dc62b207542de03590b38d6a42cc85ac72907bd42ce01886b30d6e1c44356804b08260e9a858c38d04cd42be7ef8726a15b124408890aba1520f7a397c6c70e5d42a63938ea910ed429e088807ea14b12441ef50a380ca1cba84cd0990751426e3158446a06b007c81a909aa1431c54395509b80621aac389909aa13f3db4220509d806201a435986b70e221ab484dc3a90a0a3e4a84cc5011d8542160049084a12f0b1c05c4f1380423c4a762c1f51d894256383839ca1271b1c3924f0f9e1e0e7a848c3ff08c9423e0d78260a11b0194026508b806601fa844c7150e3d1d46240811500660ffc2328751210f1b1c82c505d815e4172842c52f03ea079a841c52f03cd415606b905501a542060e88194a0ff03e4039507d8572176a83dc22b1d611b7e156823c8c131b7c1cf435b8c120d6c329507986ca099283bc20d00e941d637283c4a0e7102c1d3505d805e41727b7c3f31edd1cce35e806e83b30e743998420838b07140ec5071846a022a837c3ed0b6941b6350806ea0d703ac7b5506980723e62833c02700723ad27e5cf8f00620ffc7e550658d561ad47ad5063822610ac0635061833a23742ef505f802e065282ec115090241640a486c58dae1b1282dc6a91d52416608a807ea0af0d641704eab80fe3aac034505586b21bf2829c1fb1ee1414616380bca09f02bc7d1504d8d4201a2825c221010141262768524a08f084c0148078a08b083403b50438c563afa814c5cd205140de81b8eb09fc7009c7f150418b9a0a1281cc3ff207140fe00b9032a07b045c041503b8952113281cc4e5074940de36090358d6a01aa819c18f0326135c14250318c561522817c3ff074d40b6261839ea0571c743a444c182e613ac2605029859217da813c0190325407e80f8f92a04b0b241424f879e923e1c7a150238eb21ce42655021840e151a80fcf871e91407608b807ea0373aa480250198c4e16d280bc62b0a851d4e35d86b30d463aa43a94785840e1e1280ad0050d821ad403650139dae4046359806ea01f138c1d4500d8d361a643028658a0170d6c3048658a0133ffc1cf5007897a13ca802c2211d61400e3408638a00308ac3bb4fff8986151a0d9c1b3009a3e9c1ce4ffd8bb23ce27fdc42701951e1601381c904c23e7c13382330f0a3a9e0598ea69fab10947ea4ff98d7a01a27fbc39d1feb1c443824ff389a6151a7f8c6b70d5a3b0a7f7c4651fdb1d3438b4feb8e261ad40344fe98e221aa27f3c0210e123c4a7f2c029040a01c27f1c1d100b53f86384839c9fbf3aa403f4fdd823a035c7edc2e10dfa3f662d58fd78b320fe42274fd588ea10ea7e9c03f00353f461108fcf0d8202027e7c52f0e393f367d3839e9f971aa438883a69d8b088476287709f8f3f1c0f34fc99f36016a7e3c6e70e493f161c682051f87072c1334fc1805e3b1a7dfc21d04cd1de60b987789f7b0e340b14fbb871a05aa7dcc74f0eb13ede284804c9f6b075c1324fb380463c4a7d8c38d04c93ebe05881c09f5b109c34f4fab89ca0ea27ccc0271f313e8e017804a9f33072402d4f5b803e01a2773c02307393a561ff876290ef00bc03f47859f46016a3bcc4cf09d313a42604777805e02023b9c06b000202023b8c52f044207a23b4c60906b60b823b3c1171e321d96003807e83a707bc13341c18382074c159476380660e9a3aec02f0d661d5675480808ea7020400481e68c8f007c7cc45df8bbe3b9a2f6c41d10ed06062ef818089cf177c27345db8bb617b22eec5dd0c8d1c0e19f8e948dfb09d47ad46f98e061be2373c6fd0dcd1b4637e86d08d8f1bf4363471d8ee61c72216c75308591d3e3bc87628e8f1de43bb47398ef21d5239bc74f0f091bee3a786fa8e6b1d7439b400d8ed20032398c7690e691c563b4871487cf1dc41f3469f8ee21a7a34ec7710d391c8e3b887468b2b1d9c2ca47218eca1652216c73908590f9e39883e6878b1c841e2471f8e3e0f1238ec71d07891c6e39183c48d3f1c6c1e2400d8d3e)) (q (ReplayFast.packedGroup 6 0x461e39490a4a2bb07c48c3488f81ca4572176c88f05d9427600f909c9d8b00cc7624ebb80423e0215cc3b71d7504ce15c8132a2cf109c8b351ad8cde46b23b8c1f50ee13af61db8ebca2bf009c8af4f0589523c122efc5010bbd46ae19591aaa3cf1a342ac4871858e21c286cc5d321b14796136826f0a6207aa339c85b105619cc42e51e38702099a8efc2850321476e29889fca3b33acc0f5516b807e0ecc75a50eb9e5a0e7a510c6bb0a6245aa506c4d32041282629886a313fb09b413781f703d52616261854a8dc703d4226400d801a283437183c714211b8e37189f723b228648f1898513e71ca488c498580461ad438390e3073a03a406e83ef141227cc4b9c6351f5d1b8e8ef8985001a283401f91e313fa009c4b98269078e28443718a0103921e1402f8a31076a2882371c00d141a0f1c50886e30aea28c2371d1db001b008c138826f00660034371869d0d66476450c91e313fa01ac87581f71402282431a890aa3c728a40fd802304da09bc03586bb0d4643a28f0ca11144315b451051df93fa477c500802304e209bc017869d0d663d248ec8a1923c207ec51451e1921618d40fb8a08a3bf008c138826f005e003437190eaa3b33ecc011827104de1c1434e8033141a0f1c8ec51dd83a2018a8edc3d11419474e3828fb2a1cb07f48e94ffb8422151a786c0e521ca3c347fd51d99e5e28427fdc27104da3fea85dc27104de008c85d90e2a34b009c8d251d7823a0de40b44e99897a144474c50eb84da09bc11090ea9f533b9c7d490e2a3ab032c52551af8d4646ba8e9c26d04d603a41b38310a21b00c48864faf81f6113a0e0c1c100ba3ebc02f41c1807a00ec75381c100c50c9618f832502c5474607980d2a39f085403a5091890242428e6c10f043e02128c4c03323123b2275ac0271d69472e2fb859b0b9213e429251c980463cba8e3c5350d3d42163938ea90e521b841109085209547161f98fd4a3871c143878ea900ca091a7d0c02f1f41470604a86469fcf3f9c35b51bf88ee0f7a8dec02f20b146ee212843ca0b700bc82d8f80a3730084797508f843e423a8dbc21d0fbd46d63959118a36700c4817472d88761b9439650a9a15242928d8c7050e1e3aa40328081049a0132846c11f01a93fc6846870e9e13109434f45bd9fe201aa278c3cf07aa13c2099c5bd02663c2230cc5ff0c3116ee2dd850b0bb70afc2ed51af8d7601aa8d6c5b90a1a176a2dec5bd04f546ae16191a98ba6237a8d3c68f059e3afa8d2c1c90325468e2e385f2a3430d7c32b519f8c6a082c19e4ed79dae1b240f481e50786002c065515d884e4574786806ca33b18bc226519b855a090a832c01f005e41940265199858a175c0c28286a32f130c43a51958a1221d28c8c5cd2321464e1a9839286e33aa43bb42bb85760dc40da5191859217e28c7c21f04c9463631a8548a02b07cc80a518b8b9613828c4c76f1f55461e21382db22ce1b3c86f5185884a42428c1c02522c14606081917aa2ff03e403c4045808a006a8bdc02922f545f6014820f00e93e461b380ed1f2145ee1078078a1bf14c486f4281858e0a028bcc03f00bd45de0198faa9f5b14c47d651758b9a3ce28b9c02f0156043c7efcfdf00953dde0078f76a2e300cc7d587190d8e02028b7c4bd09e145b62f588369fd3009403a4ec380623b0c7f48faa9e8b0e047a2516b8d4607aa8b4c0fd041201c28b3c2db01ce032a8b2c0f91eb1458e046811901a5458607e8070a2bf06f40b8818ea2bb0394063515b8392099a8acc4d709a216d28abc22b1e6d45561e083c7077d454e16380baa133008439487270e561c1c38886ad21320e7a8a8c495015e44828a7c4d30e37084c2a3427f832606440b9827f0b691b3629781f905b60f1438d86cd0d46032c8a6c00b21d1452e10a8076a10f3a5401990870e31452601883ff1fde0e9a8a3c42701c2031a7cac0ed08f610947ca514580420e728a1c49307bd450601883a8a27f07fc035513d873a3ea606d8fa8a27707cc0355139873a1d0421c513789a615127fcc0eb0e8b10f47fc8744a26b1cfc899c709073544c674b82b306fe097a897c62d0a8944b61bf81c704cd426e24e909aa25703e4224504f8042413a396c72d07bd44a6754904aa24f00bc43b86bf2219449606e90e2a2470b341c940bd85520a6405e5121805e447e851804aa23b003c82f511b8f52105c3d35057a0ae034a88cc49507bd445e00c8194a22b12141ef5113a0be016a888c2eb1001259e07f8076880b040c03c4403880a0f3c20148918806106a447c30306120bdc490488d911e0bb444682e911210bb644782ed05e623ba46ac96711ae140c46a490b840e1522483c02f1fbe013247ac9070a0e242a45dc11705b622ea476c47d07bd223e44788ed05fe23d22f7c6290bdd23e688888fd11e60ba447c5111a22223d417a88eea2230bbc18088eca21f00847e6910c813b027404c801aa21b0084025510b804601aa79bc02f1e6e0202826c50d0f993c16080862f08951d9e3648ea90ecd254e366872c92a3131c1cf494d9e0a01ba43ac023209921ce015801a90e317641434341805e01f20dbc3410496066c0db441590e21054439841110e9105620a841312a521c64a68871083a254283ec2970bf13c6601980849e1316f483e46a58d4a1df2752c6f70ee9259e286850512b1) (ReplayFast.packedGroup 6 0x2bb62b3858107b2346a572c3f31a252b7e14d8f8495a709cc13b8194959b346455fc3d9156b15d46ae4ab184e609dc2cf85b109b2065254fc2ad053602e2539ca7317b92a661d283a7000200dc1cf839d0302170c1f88fb8952307340de82b294fb1c248da4a7b8012000486881e694e716045e74a6f87fe1192534c009205d299604d82b294c70f4c5e94a57884e039c3664a538b0e355a525c4851cd9032e4a980ca948b109c070843a9487026c04680d2833306fc0cc4a41811a036251ec0f9089d236627788d8947707c406f82db21be1b3c09f4465822610ac2324a3581be1b32510c0f901a9286626a85b4819f04c4067801a8e7b03b423d8f950e7a3d82504c36b029528060748cea93fb00e40138e7c91c323847708cd893cf064477c826693b70044813499581d2334a428c8510a06214a4c0cecf00dd25fe21380e5087925f60fb8b8292f7046c06a497992f2038c0778d8092f335c40728e3292ef33b40778ce692eb038c5944971823603d406980d5002a02443e282e10dfa3f5a46fcf0700dd21ce01180e305b62884037480983ee376a3e2c2350246022a3d7c427084a2d2a374c56d0ae23a0a34ec381071a34b22c9c38703aa099a2c8c3f31435163610583258c6a151218bc48919d90c4e1dc805e8623082c8c6429180624262138c1f7170109be875911484db10ac34f426b884a14c434f426980623eaa050c1c7014108be21384251af504fe21581130191021e13c827501ad00368f483cd05220c44508808703de008c03586bb0df61a8c006813f045e4794134422f8c56182c136826b06260da451a413f810e07bc011806b0d661b2435d86fb0d460034138826d027e47941e1826921ca08bc18b826f01c6032a18bc0f5089e11341f784731e610c4650083d9010e081c0f7802300d61aec35191e514f90a460068291020218d404381ef004601ac35d86a323ca44041ec8abe85231ebc0068087042207bc138826d004601ac35986c9027e0f0c18880cb052228f2188c08703de008c035800d0c6a036c148910114ba03745214291810e07bc011806b0d6e1c2431a8faf07de0e84147c4c30a8500361e6800c83bf0fcc4af400d83be0032137c3d9149508be1ec8a68801b00343d78a01004609c404381ef00d61acc36486bb0d4609b410383d914de08bc19289fd23b60f0c8ea422f804609bc138806b0d661a7401686bb0d4609b408d8593011500363d7800d010e07bc011806b0d7608bc8e483d9156108be37d86a303de1644148828f0b1a09b4137826b0a662a4453180e9062e0c448ed81e506d608bc30a87470dd11ebe043820b14011e460e6805a8c1317541fc4325864a3c340778a40864b2a440718a44810f151c261808700462804169c6a10517008c89d426987b22a620efc13f0a620f64518413f84da09bc01181f323b244ea043c08723d102962e98284814309f40c84087810e028204cc5d711bd021e05283d90516276c011808707a6098413181af070229a4532898b1d86295a043c0a5010e099c1c089f6810f276c145826907b202942a382311db604fc11a826d04d6008c0d78185038e1ffc04483d312e2021c15985491d3e27dc04c8324827f294c1c081df04cd029605280a184d20f6414589db04da09ac01188730a8e130c304821f07a6098413181af037606140e389710ffe0d3c05082b30082022a052c26907b20a2c4ed8023014a0f4c1e691ed027e0984131808b035e071c0dd8373008225c4159413f814a151c1ec828b13b6008c8f68acd046a08c41e9826904d606bc12c8185038e25c440087af056604fc020879101323a7a052c54707b20a2c4ed802301120f4c1308263035e0b2c1b98971014229f41e687c4814309a40dd82b3014a02820efc26b03be0b141698a7b100e140c40440a181423a7a4b8c97112fe2604761897a8c13008c136826f13ce14c430448158bce029c15947c5804647ac4ca8ab51d862a7a319c5e52181164e10f81e4851718cc1ec84fb048a0a2c148858d0b2609b4299887309a6072c2a28261046a1bf43e284cb102921ce0118a088c6729cc50c8633231a25d2319ca73143209a4319826104c6022c0e18373070201044bb91308c6729cc50c826913b6019c118823514a625e41c0826714e63a5c02085490a8e18cc31284cd0b6a05d4047887292eb09a44ba826104c60dcc1c0897714c63a5c7868127147525d6134823514a60e04090811b04ce3a5c4ba8f0d12f929ce26990bf03961514195819094330f641e68a18941329bc0fb806b0d76282453e4a198a9218d43168a7d143229cc01180690d6a1ca4852857115a528660758a18958b18d40808f349563008c6908abf156229740fb91db01d6404a304c60903d9276e00689d1079a0f648d789db235615243158adf15ca2b142b58ab495bf2afc56f858315d92b962b6857115c9279e136826f00462a640fb806b1d6607924edc9e7235e00348f089db23e303bc7b551e193ce46bc1ec83cd0a8e130c8d591e1153203bc43a51ab8a9209b413581d7141a0984133823523561bf43ff49e7a35e00344f351ef9e121c9a8d7d1af23d300344e84f2d873e3cb48df51af87b246bc1e6854923d207248f6ca7d14e647ae2b68a7aa35f075c566d1e90a91279e0118a9113ce0f6456691db03ee46ba8f4c26d04d6099c18f832b0ffd))) (q (q (ReplayFast.packedGroup 6 0x1aec35986b70a6a1a8c754870914f602024f1c1df171d128e0e5804f071a008c25184ab07c6099c13283b703de080c10f8b190a3e2c444038b1d01ea0f2c8dd83c92279201e0118c9e894707ec40384a318ba12a41c6804f0046278c7da915b043e080c787835d02d203d462c851f18a13c3e1c6915b040612a47da80270bde072c12182af05460a6c0b881c1050a065426185190d36182c297853e8947201c25481cb009e0e3437a84c30c662c3c0138fb51f3e08cc25185f113a63a9c7e4480783f6201a64fc3f301de237a4f1c5671649277e101826687cb07a417d806e86930f942e7852a809f0d2402789df03f600bc0118f490d6e1ab402586b50e521c244af84551d85277e0fd8349100f02fc4af44d589aa174c0c8470387e632f21a4c1fb06911b7601781ef0046180410f825f035e013429d8fcc8c03008c3bb853b1e1d157e1f79094897b08dc327856087cb14ac29484bd09bd0d261f2838d095205ae011806b0d663aa435b86ad005e012c055804d035e05ac1328341821e087c1a04167821e059a116c095069208b4323445588320f7a216c0230db50f964af83ef1e0a008c03586b70d5a0e34299806723b20f947df81af1f260f4464243e5a3b215344af83ef1e0a1bd426284c90986008c03586b3095210bc02784fb071a09140e58265043e1b7441885250a6a157c276869f0db620ec1f289df13c6327c30084550a3e10b2251c4a30d311b7637a84c30a9a257c1f78f05004601ac35b86ad0d761a8c25485ef009213ec32d83bb09da148c2f8852f03ce07a4004816f0096013415e81b50db21b7414287570e0206044038703104947660278c5d1daf159c63346838d061c1228fc2db01c63b5c808404f871a12ac027851f0eb6463e35a87071f511d6e01786ab0d823d0c3bb81af231d147e02784ab07c60e348ec81ef0402099c0e5851f0eb6320a8ecc04f079212ac1f183b1239b0d7c3898c5b006240bc630513d8c420e340b4816d06c2026c34c85f101750d7e01186b50e0e44f4037404f879612ac1f1838d009e07bc13182670a3e1a6434d835f0c0a0f2432c404f89560e34011806b009e1acc35b802f1d521ab47a1804b035e02ac13291cd02d501f6087807c809f008c02780bf0739013e25583e30762316c255838d00461c3c35e806f01b605b405580650062013c0d784ab071a036c0b4826506ba05b404d80490486475614d80baa377008c223844d07de036c46f51b587e633b2898c0fb08992af624d8446819f2af468c80cf03f644c455e80cf218e159c8d7cd1523570f5468d516187a23762898cd11157b44c455e83d914e53e567ca8f808d63439c01886b0a2632af46a050ef88f646ea875c0391d5d439623e90df83e63caa863c47d1e55430624a8f2a9bd7008c4a8475981ea035218fc34f063e1bf23a7c4530de9139e0b9801a88a7131c6f543a78af2159c01186f500d6257c79584c9098a14d4359869f0e220f9421484530e9e0e9c1d28759006e139a84cc7112281418e16182b2a04f07ec035502389861bd2757c0271d5d404e06e8cf29faf12147954ecf80523b3a7d7cfaf1e3d2b361f99012819f0f640678acd1fad404e8778f129faf033c6a04fb98e0a3c4a7cac00921053e168848704959b3444539c5691a851c8616d90de8947157c29140cf819e29cc7c28acd1f2a0f6425180290ace3762251cacd1f2a0f647a587211e962b347ca804907a60eec68983f309120fdc4a284a30afa34727d7c011023603c40694f85819e29cc1ec8acd1f0a3e542b38b7a9f2b16045664f8587ae3e5c2c087219f0a3d843904f858ace38827b1c42719b53d862128fcf19a53bbe850902e838b3a9c0e2805a9d9f083c8b04ddb8bce178c2384cd38e5246fa436cfcf0e511e467fe82850ba6112a3adc62f0d351abe01380b30f21051e1a88390819f033c6698ddb028e344229fc39f0eb614fa0a3c14719d51a0e38891b2828f0f5c59a8d4119fe02bc05b8ecf1a420d9c69e81471dde34ea0a3c0b71d9e348469e8367015e00847b086ab0d521abc38386d7073a0fbc0a38cd701f244ac2278473096a1a0c348814d10da14bc22f869e828f044c0a34f6180423e3c786c3d31a5d3b3e057918107ee3b3a777c47b1f2a03b47774ee18d96418a767c20f1a760fcc0fa8864828f037c0a34ec39e2634ea759cf8f1a5d3a5e296871c91bb0d5432b47218ace389a2efc5671a3510b62168720815b177c0ce80ad11b938267978e089c67125401090c6827f037c16d813e881f1ca438391450e561ab4393871121ce103c8864d718e0e3c4a55fcf131bbd2af62c08abe95133c4c6a54a7783621fe248cc47716ad245e1f98b36922b0e9401b87f98972408c27347818aea2f7a158c7072289033e0678cd314ee2af4544829f056200e42bd8ab901723f8a36fc63d0d29033e6698d1119a635c46ed8cff1c660f6401c8fe30dbe38cc0e88f63076a00e47f183d901160f5c04d8407019e36ec6db8dab07fe088c3fc40cfa2fa34841b380251c6600e47f1808b013607447b183b507ae101c7ac80cf1cfa0f643c0809b056604c4166916507ee12bc74b8917122a102c48c4e978446350a067c2ad054e05c40674e338af634fa6edccd317a9360600186c9228d35c66a08cd395da2b3256fc3f708351b7e56f80b905521b7a5c0c4c71b21) (ReplayFast.packedGroup 6 0x32d24efc2030702456a4cfcd3f0afa356a4cec99f133a0aca4bfc4a70899254647186f491cb138469646f18de235221a0c02f1f463d0c05581af0682058a471c4c71a0923660178fde8eb7178c2b0474f884a10e239bc48f12fd1a9e08780c489930c8406b44298e4e1cac75486ad048d070635586c1048d059658d857d164d02fe0fd80bf09f6013c122802302ca070421483cb09922dbc5428a810dba3812264c3b707c6129c26444e181de353a264c1df1bf1117e7a486b50eb510a61e585651a110fc61f98b66838307040b2804f1a1507060b2857d19fd059605f804f02ca07041e583f116823d243598d611d52400218ac3b1209107060b2804f07960fc41e581cb0d32091429983150c7615940e043f183960edc75e802722d63abc1f18f5f00c600f40b0826504860aac7c690291dfa17da18ac4fb094e0f8c1e383b70aca2cfc7a4842d1a6d070627d81c116623d2421686f50d6e14e43848315076220e218acf131c55070627d860f03823d24216895f10720ec415ac3f31a6107064038b3682d71bec66b4165817e013c0b581650e6e06e62be845e82cb1cdc0e58699004615f469080271f7e13840dc87050e1e1c4435e806f01b6038c0e580271f7e34bc50b8a1319ae3a548b18d3d0382127c0b241b98e6e072c34c80230afa348430780271f7e13841ce81b9093e072c1f786991a423e7c01182b5062a1ce466b42b5893e348406d80e30896335c37e908c8373072c0138fbf1f3e008c1cf84c30c6634bc1ce83f1098a132434c8d21009213ec1228d3d1d2a0ffc38986b500de036c0718a11142a284c66b8fcf22c610a420386a70db2070402d8fc9002a0ad406b81b90dfa238a0e0c02703963e7c0e080b300a23a9c47288d88e6f008c78881cb004e3efc011839d1a8a008c03586b31e561c4420587631a71138601184e10afa348464f8d3a8df7038c18a44e1804634b464f80231cca39341f2c06b00661acc795895f0e2241ca05fcc5503f60f9402784e1017e129c1f183cb076e2c942b28b26817f0f940e5869909c202fc58c8023193e2c7218ac06f0d761bec28f82db043e41e418a40bf83ae008c05f839d0e1e1af403786990e6d13860e58699009e14cc011874f00de1adc38484e08e9f036c39b84a70c6f112422685d10c6e16ac1fc473798b21c360778c5e89c3008c1ce80bf094e0f1c1e491cc82d707ec027816b09c233fc36dc02300d61adc795895f0afa1ab45b784191f4519fe13083810439191e2be8c9282d7013c1f284fb048a191c0b58d45166a008c7a48d2f0aca1b6a1f2c04f07ca31720b5cd45166a05ac22fc5651a8505ae7a486b70e123b0c37a84c303961a64690860f09da148c29785e900463d2435b86ad1f461aec39b86b50d66257c20c845f1a7a127c0b591a71099117e754802f0eb601fc34f836508be19fa36ec22d1e9113862708c5c8d330e044ef44e1809e1384323c57d004601ac35b86ad1e56257c20c8fa3168118862618ed289c3013c1f2c57d18d10d7e06d806e809f191c02783e512a207ec1c684ab09460ecc011835f09c2131c1cf87050e1e3aa435e806f01b605b40b48059021e099410f8f1919f913861af84a3076612ac1c6802309c20164132821f00d61acc7548eb11bc113861c6802302da3eec06d810f00de1acc754908b1bc10d7e25183b309560e3401181c922b60994101821f06be1384263839f0e0a1c3c75486bd00de036c0778169021e3c6468f44e1900e349a1afc38d0392099410f915b0406128c1d984ab00460f2c1af84c7073e1c34382870f0d463aa435e806f01b605a4270810f1e3214bc0f491c11c550d7e10f84ab004635241e4835f0e26138406d806f0c4238b474a8e3489c312ac0b6816906ba1382310c35f0e26008c35d86b70d461c241ce83ef089203d4011852f0a3e29ec6ba902f1b09138636e83c90c52188432c84e10d311cce38780db0e650f9602783e503f61d3c570c5791a090f96323838d0392456c13281ef212a0e3432381c904ca087c8ad820303de013c0118ae11a4232cc263852f073e14fc386870f0d461af41f24ae1871a191c0e48265043e456c10181ef009e008c570839f0e1a1c3c35186bd00de15e4651852f03d2470617d853e95c3013c2638c6280fb05ac0f7826704c606bc10f807c845b00bc35986b71d521ab403f8081045a012a518ca3102d9191e027864720a62b821a0c34104bd1b7636e844a80fb00bc8328f4301b61aa40b48ea900f923967cf88e495c334fc56cd155094528c604d81688dbb462c34d464792a2013c3238a310af20e3436e8567175928c602789510c8e008c2bc824514612b5e18087d8946301ac35b86ad0d663aa42b38a31175a2b848e0464783f60914011806b0d661bd435a8729238e0f7c35b86ad1d5215e4588822704522cec22bc02f00fe012c22b809507aa2b5c56c8646a38300bc3bb807f0096089c11491c092a3254438786bd03f6442a4a8c04f0046254463151e99ee2159c66351e58c5e1a5a0e9c3b70945013e1c6804f03ae099c0f78fb5043e008c58881d318a9013e0e9804f16591d4e115875300d5128e25583e283a7072c1c681d3094547861db83e2a3b31b0c38a8e948947476425151db8ace2cfa8ecc1cb071a4254132513d8536090a84ac21f1e1d3efe1da91789e1f008c588c06b0dea)) (q (ReplayFast.packedGroup 6 0x7ec67f8023005e3d2435b86ad009a06bc37a84c309f609140cd81b5038702bc79941b594ba298436e8dba833713b413082650ac2148c10181c306aa0b3c1c941658096013c0b281fb1e56066c0e58265036a12542b38b5d131626345a983a707aa2d5a0dac6f50986013c2b38f2b0336072c2be849516ba070c5af419b892a2d3a0b2c02302ca07ec799895f02df1064795413b8e521c9c39586b51d521ab47ad887702763e8a0b2c04b009e13ec122802303f6159c03586b5085a1ca40b28c8518ea32ac0e591150afa32a4656864d07761f243fa883b033619220b2c02303f601ac35c86d70dea130c2b3804f02ca072c0b7826104ca080c1b281c318fa06d465241c389da1584344852282df07ec0b281cb004601ac35c86d7009e05bc130826504060d942be8d2d036b03a424a8f5482df15f463f4165804601ac35a87290ace013c6378c91222a13b464585610c9a070a0a2c38304c5012e011821f009605140b28b1b170a00cc04086c10d6a409a0b2c21f0372087c0fd816e828b087c011814508aa2c3a0a2c04b043e13ec1228023037207ec2b3806b085a316a025c04b166a012c0b2821f037205120c0c75d1e910516643814502df013c011806b0d6e1ab435d86a31f2a31da0a2c1ef04023f0c1c18d208097012c0a28023043e11520a2c56707a22c92025c16508be072c10f865b09f6091401181fb0ace1bd403584c30d761adc35186ad0c0213b4291852f210607a4004816f00963c8c15e81b50db21d5c0c087e70a72095c42b88250d1a0cfc15d8145109118060dc8ed688bf087c0dc804f18de008c0fd86f500d61aec35b85350d461ab43848a7b1f0111560fd8b108373008c300875d00d505960b28b35009e008c0fd8c5d03723cca0b2c21f004611540fd8b1102c9115632081cb043e013c22a84ed03f61bd426185232052064412b845f0afa008c03586b70d5a1aec3518f9518fd115601181fb0ace257c03586b50e5215f466584551e6d19060fd81c38db6191a0dcc0af19d5048e3208f7f0cce19b4425404f809e048c01c81b907a60f340e185278392009c18941b9809e048c01c81b90116149c7f181551f6916f61c68fb48a4f048c0eb81b90a66019c33f8fb48373048c0eb804f00721f141ec83d70a6608c40e190eb1fc61a640dc838d0a4e403425485bd13fa3a9a2dec5970b42178c36f4527804e178428c8ad31d4d06e6091804f038600e47f181b904620f343e289fd1d4e2b1c01c87c507b23a9c2b38aee8387013c1e681c319fd087607981628387013c1ec816b8ace3422091c04f07b2013c1e6816b009e048c1e983d7038639c45cb8e6b1daa1c143888a16838707ec0b58123009e0f4c0e181af004615e45d685bd1cad070e0e1812302d606e47d8821c8387070c293820303f6048c1e087de8a4f008c0dc81fb02d6048c027852f043a087c12285271ce22b045618d21098e147c29f8d7f0c263a5c7314527804615e45d6806b085a0d0e1e98e56843b3a4c2bc8e768387048c0b58e010af237ba091c16b03f606e4027824509f6087409181cb1f621cca091c04f043a0f4c0b581fb037214cc0118e0514fe0e3413281af03860754091808b005a3c8c5b641238776048a10ec4fb02d607ec0dc804f048a08c410e81cb0e661a6450a8e350046013c0fd816b043e08c411a8527048a06e4399838d02720eec03587b5103a1f2435d834305761a8c0b790828a4f046c09085270a3e2a7454d8f3a8e67008c5d9806b085a0f4c72e445387a6378a10ecd0902d7013c1e6821d009e05ac1e981fb087e0e3422987330406098a399c04f07ae008c2b1873312e2159c4868d208e67158c2b38e671a42328c6be4453877a008c2b185330732114c48e839f0ace1c145c98e3d0aae426210ec04f079a05ac10e81cb1f623bf210ec04f02d60f4c1eb853300ce1ccc1c6826304ca070c0ea821d0776278c045801523a2159c4cf8b6493c714cc09185a71b0a3cea091c12302423cec75085970b46178426f8520920703bc0718d788e6706e46fc416b950a05ac027821f004607ec2b18733087e28541de89030ace348455b8ab913c60f5c74b890d9cce3c447304903846213dc11a8203121215542b38563121a38f41eb8e670cb20ffc2d584011205278e01185671a42147c2b18d7c887f159c21f47338dea114e2b3845282d7013c1e68de10396013c11881fb142a3bf434c83d70ace348471a816b0e6617942f083bb0a511cce027811b12e2278c3998ec384f209d406c4733809e08d411880230566458c3998ec282d7008c10f816b0a3e35ec7888d7882d7008c25491bb0c1605aa71ac29f1c693c4613580ef20213bf60dc85671a89378602783cd1bc13b4e1358fb89d2f12a47d24e358be20eec7c64df98ace37c26f0c56719fd36162b38a749aeb15942bb8e70996b131c69f4ca38856038c3664c9fa0ce2c761e983b88143080c0504a85879a013a341c6831e2506e602783d9009e0f340dc4a8180721f143198ea70462293e7da81550115285e5cb91b31c8128561e9804e933f28544cf856723663594389842b1d2d28562b38de8933f159c6ee4527949a293c159443f8ac6159473943c589be149a1b1c3c50dca10fa08ec1cb004e3efa05fc11d06c5013e0fd8f71133e0f2c05f804f1ab615946ac499f817e013c4cf4a11a3d2) (ReplayFast.packedGroup 6 0x75c0f791e314fd07060da8b3d038229840da8023153228a47998a2d815e33ca514c1b519e628a40758ab71a9528a65168a2906912ade01781b500462a767c086ab0d521ad43838ea91f52416424d8d52953306d454c816f1a812a660da8cf3145235045168753827a0d263a98f5a838306d40e08a6106922cf47a486b30d6e257c38886ad1422117e1e38d34869306d459e81ef036a008c1a48d4b15123dac382870f01b61ed4754806507020d021a4c1b50046129c1e383c91a6a108c6a98fa908be3a520e0c1c114c2091e0da8d41036a05bc59e41c194c206d41a48b3d1a8200bc0da8023048e01a485d86b5145a0702123c1b5048e0e043dacd2901de352a123c0db0046059c1ce8023145228b46a587b50866428c123434986922a160da8a7f83ee34a21a4c1b5069235020b3c02f0e0a1c3c3848ea900ca1cac0b34349836a2cf41c081ef036a008c5148a2d0382341c38381cb073a097c1f7821f1e0a1ddc1a48d5e94f7043c2f44a61836a319252ec5430c56008c03586b50e5243048a18dc8942f15648d3816c942b0a641214a1180461ac2500cf490d6e1c2455f49f3855e090a4f1c1d70416478a4ecc4831e55275e07580ef18e5260601180ef1302267e3088f50931b1264795498b822631b24a8c3bb0a5525362c686fd0a852476105912e921b130c7ce43e580460f9246cc3e30dbe12941e591cb1f191b7629886dc82df257c011816f1e65215e06d91969093126c2244825898609ba36dc0dd0db51f9e85283df010612640888d828db71b6c03447b58d823aa43838727073a10cc1ef47538d6a070209ec023027604f41ef473189320f7a262c70f00ca3e0209ec13d02862362211c7050e1e3aa403283f482cf3e8c1ef807f015611cc0b343f5805e256c847808086f716941fa43499d521c9c8a142018e56450a0dcc0e91a5506d60da83cd040106d60fd8f7103f6012c10081b50692008c0dc837b22d6349c074806f0d66108c2628ea920f6180e1e58d58898b06d46994423836a318a1bdc1b51a090cfe08a908a837306d40dc4201836a0d24027802303f608041ec833f1a420dec3a9433f898a08060fd81b50692008c100833f1a420dee074806f0d6e1c2465a839e867f0e9c100c1fb036a013c1008f711b7108060fd81b5009e008c7b8806b12be159c63d86b31b8e1c44795875d07a236ba0dac3490096013c0eb833f004e06d41db82b900c61b7c01e803b040207bc15d90230a550aee16a80b884031a24130826706a20dec89141b580960cfc01381d70692013c01181b520d23efc05584c50eae3484100806f0d661adc38887090e620e7c2618d2f19d60f5c69e848107fe0e9421184e3057513160fd90c1009e0f642b38cf4836b013c0da84c50c0633ac1e88d2f210e1cce1ea8d3c8c0706d462e44c5869206d4690820118ba180c6a141b583f606d486081fb009e0f44011806b12be1acc35a87110e5213141ef875d19d113161e8854d098906d60fd80230e6606d22e4d0290bee17240ca41e99d4607a2301c52d0db9131627d802300d61adc38486b30e221aec35186f5098a1af44af89d713b231d42978f2b0e4a102c8398a990012180c0f5475d88161d8a3abca011a41199e11986668ea736e42b18dba885b0f64684434983f6012c1a481c9040610b437a473380d61b6e35a89f28c9b19341c191e4869307ec4a8833f80961b6c0fd8533076e075c1f1806306920cfa36fc5e50bc214a219fc33f0de91b6e67f81fb21821b6a36ec0230ea51b6e0278ce28db30e0c133468984e609dc0c7467f87063f0a336c3b322f10d268f383488ccf08dc1594649a14a3c9487d464781d22cc2025c04b079a07ec0258315161e3c3c115864187962cfa300c0910b690c56829831489db25dc4a6445786fe099218ac04b079a0c540fd81b9004601ac35b86ad209e318a18ac04b079a0c52216c4c313ce14e43f5433f8a7220e218ac315009607ec19f83c7004610b219fc1cb004601ac35986f50986013c19f852509c61c447548c53200243fc67a84ed19d10cfe011806b0d6e1ab4359871112be013c1d8833e885b01ac35b86ad015e3e3c7998c5a867f1ac46744315804607ec035804b062a0cfc1e68c8c862b012c1e6804b004607ec03586f509860c5435b86ad209e008c03586b70d5a3aec01883c719090c5635b86ad0d663aa4027824518de40040178d95085a3d0c6c681af06290cfe0278d910d6e1ab4827414184e6418a025d0530282012c69f4141809605040fd8f711675050602581fb02820f642b38f711ab106e60278cf08283012c0fd802300d61ad439485671ee206e488a814119820f5450841b9804601ac35a87290d6e1ab43598ea91ee21bd42b3804f048a371c63d81b907be471c113822908ad050603586b50e521acc7548f3310ee05041ef404b867e012c59a45e9840603ec4ed80d288ab1c24816404b809611540fd833f07a6008c03586b70d5a3aca22fc7110d65115619f804f19d50e9e0fd90c0867f0cfc02583d923b50cfe0fd90c1067e008c0fd806b048a13ec2b3842d009e159c6d990c707aa36b219fc3d300950aee2f48522836b159c0278cf483370b6c874800b018905961c1825e8097059459a816509f6008c62e81fb1e66012c0578f49009e09140118a5d14c236ac36e842c80970594027804b18ba)))) (q (q (q (ReplayFast.packedGroup 6 0x9c0119119092a1ca4798870707de0e7c26185e9234a02844ed817101ae0b7c1ac827f102a0fb209ec13b038606d44ef8a7e827701f40da8a61027604f459e802300d21adc35681b5005e3e04679413d80fa298409d81b5167a04f401780231a8233cc0758a9d1a9504f60da807d14c204ec59e813d19e504ee0da8b3d027607bc5429065035e478a09dc1b5167a2a140f7838106820d2406d81b5004604ec544434981b60e040da80231a82129c0b6917302d10d0606d81b500460d047978d4a8683008c1c08167073a0fbc78281b50b06357a0e3c1c703760aca0e1c1b51a0d07060888765228d04f609e88750a12419209dc7050e1e3aa4032834080fb04ec03e81c112be0fcc6a441c188be01f40e0813b1a9210a40e18d3f06922cec6a481ef004618841fb838107e6098c1ce882d043e1c141d98ea91d6234ca214d06b19e10d266a481ef0046108c78941c38c4235243248cf1001a070c0f7838122b634120e1cd490c9233c45128023167613341a483df01b61bc4219838115dd01f603e845f038204ec21481c31a7e1b7430141c3838607bc32084c310ea33c4074918d1a4d19062c68620885304ec0e0845f00fa070c011842900d61adc384839f09862972214c1c102760c4431043179c6e15c469641c38046289c51183171a4e07dc03586b70e120e7c26186dd1ab21e141e5854319fe18ac79584931ab501f609d81c108be01f40118b3b19e2070c0f7918d0c4101f62148d3f07920f2c2538b3b1aa2356403e8379070e0e3432b8d5b0c86213c33a867910ba3bfc42d462183ee349a214c00d167628940b78429228607bc1ef87331ab5133659d8a250851117e09d8c62864326141cf431782020e041058635067a16348cc91e2838304ec0da8d568277008c0e0813b03ae0c5c1db83c707960f8c031832103de18842a191e70a550c8613085470a9213348f38e9b0a510c5e09d81c108be1904386831712be2adc4af90c123690c5e18b8d3b19d603ac55b8f0a862f07bc0eb89e709a644dc0c889db1df2097c10f83170ea61924592431780462474198832101ae238403486b30d6a3aa439483df0fce0c5a4f3c02313ce192468049e79e5e33b2399c4730c562b0a386c1c1141a190422f80230e1a01ac3598ea913ce33ac36e8d4307a234bc01990590e65279e011806b0d6e1c241cf84c30a8618ac011806b0d6a1ca4860914319ed1c361888abe8c83070409d845f0c82283467f83e50dba33f41e88d088c8328340eb802303de285413384c3071a0e7c384872b19fe450c685445f8276070422f864118ba314c3248c5e8c83278c0118c5d18be31641f9870d09120e74385870f0dca1af4220806f13ce182c0f7913688bf070409d80230c82130c1cf870f0d7a008c22f806a8c8328342c6864113ce31748608c528c83163450689e703ae1902500c007205d245e04883f88c8316344af83ef0046317462c90c718c2127c8dd84490c1603d437d8c50827719040e0813b1452257c48b802300d61adc384839f09861ab4359871112be28442a38207078e2802514c1c1145228542698b2c945328a40118ac709862e141cf4b9381d6348a5c2c02303de108a563c1ef0a8e0702320ca2902762b1c5c286dd0c812e16011806b0d6e1ab4359871112be284436e83cb078e34da563c1c103de463450a84d3157f07dc67d4a29838204ec0118a2900d61adc35686b30e22257c58783c70d62316a514ca1509a6315250ac1ef0a8d279e0fb8c828277285459a89e7142a008c09d806b0d6e1ab4359871112be28445148d2e956f0fcc69d4a298dba0f446a14a15827607044f3816f142a05bc50ec0231e5e2cda50ac02300d61ad439486b70e120e7c26185430c56450c5a049e782760704011806b0d6e1c241cf84c30a8e081c62a473183ee2d822c7c1cb09a6279c89b429384be0a3614d8a14827728a40e08ab7027633ac54c828d20d634ea146c1ef0c6a44dc67f413b801a0a3409d858f052619244fd8977069104ee0f7802314f6108c1cf84c30a8a18ac55f875302761cc23a9c1f719cd0a36188828d0b1f2cac3248b36851b07bc188800d036a008c1228423073e0e7426185c3123a0a341ef82930c92123c67b4293943a1d4c676428d80461cac21486ad0b1e0a3414984cb12b52ade55b8ac7170a34848f88d3a970b008c7978b2583ee348a563cab703de008c5638b351a763c4c7b5870f01b603940328cd712b606bc67f84d3226e13260c889db09912bbe0b3839c958f0e0400680231e5e2cdc50e84292286353c48e84c3073e21d406d8166956f0c4454c81ef156e0f7c8a18473158618ac55f4ac38a8a215c2264abf83ee34b255bc1ef00461c9c3958ea90d5a0fd453dc1f7166128a662e81c108be472462f445f88be07dc62c445f83de18d489b8c54838306d40e081d714c228a453d83b7004601ac35986b70e221c241cf84c30a4a138c87f845e94f7075c0f7826104ce0d441db8063059a1b7c0da8a2b1f363ad46834a29838229845148a7a953307dc6904a7b836a33cc6a086491a9644640eb81b500461ca439386b50e0e3aa4034839f01d203742618d2919ba29ec6838d5d0bd20f44087908b1a6929ee1158d0714f6020a514c1c114c206d401180671a823cbc6a58a291e56257c1f2849307de34d46af83b5023a3c148db4a29836a) (ReplayFast.packedGroup 6 0x44dc192862b14f626345a0464d804643240e580230112012c1d18cf3040e134c89b819107763cbc2958ced205217c48214647840619fa2d2ccff0112169457c8e3317d516960448ce3165a168e01190c88a9f38cc579451f8c56151228cc0891655143e1ff91b30c8613b638b874d08c51336089846688cb42248d941ed801607b222ac613088110b6135873b21dd106e000902e874311142a4421d8a9e0e9204fc09f080d031e1ff811308ca10ac06f87490e961b2c38a8a01018d022610e906101120e8210ec42d01130f34044821d20c233fa10ec0890ace08721afc6cf01890876830821d1a0d02260448bd50ace0d7a200ca2f14560aca1d0c3d901122f7a1afc21d01122f7210ec3cd043a43e40448c9f17990c764d689ab05650b5e0138688843b43e40448a0d1799071638483a083870c7408680d282eb124423b8bf282af0fcc5eb41218c863022059c583189d026e60c80df17e902261e68157163a06d4044809b01660e0468382031f8502ce0da808901661ed453f802300de0d0478340b3811200e404d87c502ae06d40599069004e072405883d3077204840f786890e1a08c40e281f7152d048604d8971011206d41ec8d5d036a0224011803919ba34a407182db10e6147c037800b043e1acc04586c90d4d02ce04481c28153046c10e408982ae022458e40a784d61c9a044c09b141a278c55f8a0d19fe026c4f18a0d03ae00e43e28157011202cc05880550c8e08c426682e103ae191c11880b100721f140118e7d1d4e2a042d185a5098605d41cf801b0e1e024c35e835f12f5022604d815713c6283409080890462075c01c805b0022278c1da8a0d0f8a0f5c08d80a70cda1bf42d585990a92150c200828904ae146405482d70999022610f802300ce0f6467d841b011213b220dc41b08a913b67de8fbb0952042a22ac51f19bd106e2b88d0a86930e34254816c835b3bb407180ef19b104860eb803900b6004c1ec809b07ae055c1da89e30f8a022c2de82650242046c1c38159080e0d2422a82b3035a144c011841b07de0e7438786bd00de13b42b88d2b01c6337a276c69d01c6338222ac5b30b3e0fe42fb841a8693178486d841a8137055c58e8455036a3504287834903de13b422a809b046a06d41ec8a7f0cfe0f5c32b84b51aba354c6af84950c7f190c427434988aa06d41a4850f88aa06d467944ed83861156276850f08a9180e0118707064113b61eb8cff0c0613b452583df0e521ad487d8d008c07180c22a81ef02ae2c7431a81d7026212d45614603957e115622a864d09d9143e0ab81ef0a1d163e04c91a90a89143e2c78b1c89db338c22aca0d163a055a0a2c49d078904c610586d8814f022406c409b87a6055c053809b03de0982093c20b0289026e1e981570136029e0eb83b881370f4c0ab83b902ae0f4c01c83d70c06022c011806701360984132805b04160044009850f09da029c14e8389059e101c25a90c10eae01bc35b8709073a0fbc20d40a786a60f5c011839308aa049c0988995014e01bc35b8709073e0e7426183ef0a86469c348841a89db00e4033815701160f5c13282610416026c02d80110026143c1e983d90c7e0a741c482cf096a13b429184f90b5e166c1fc889089db008c2618541073e46ec276463f86a60f5c011839308aa049c09880a70c7e150c261839f0e1e1af4376806e8c7f469c315869115bd049e093863f01ad1156011806701b60434037862b0d6e11542a1450f86a60ab414d81ad02620e4c28785430dfa18ac08680d68e6715b42c18e048e1b00e4045815504b919b606c80d301e60b82323c03901160554132415782ae419c1ec8d0519fe19062b68d088c0706d430145558c6a44c21e2c62b2375055e83381b500720f640eb806300be004432083d70f8a0f4c05980b10c8e08c42668659078a278c17086df1f1a3a9c2d9859f0b620fe42fb8e9b071a149413385410d2e12a40ab815d0b220344452894b128e15544bc43c5878a28ac75346478c82075c0318039149d19060eb9067036a0f6432082311a0e1b7c1e98f8d0c8e07bc671864da18233fa323c267234e1522320c1d70136018a301cd4119e63f5c6a943238c5e44c218ec0d901a60c741918266878b17842f285970b460f122f4c0eb1a7513362d08ede813700e4045826501360b3405c44978c8e2caa22fc9d718f203a4650442994aa03ac53c43ad8f4219ac3d6427f92ea2cc2123c6c10d861c1c356813b9f6e0e7a050c07d01422984123813a81930314064800b078607aa123c02300d61acc38881b5078e0f2c12383c90ec645dc1ff8e8e827701f4050813b036a09fc6798349a182350213fc02300d61adc384839f09f606d468380270392142427e87c90f9e0ee41d686af1f3202c42618ad309f6142427e85070f9e1f442f2919111b606541c684db0cce099209ec36b092e052a09dca61014204ec0da83cb0279091e36e8e5a827b1b746ae413b94c2091c050c07d036a04ec530813d014229fc01180690d6a1ca43598ea91e1606d46798d07004e072413f834187e6352a13fc1b504fe35043368d3500660f2482c8d5284ff06d41ef856d222a160c2398d5d1aa619346af40a1836a028467980e91a5102860da901301b607bc6798cdd01d6352c6838027039202846a0866d1a6a0f248438d52814306d45158a2f0392)) (q (ReplayFast.packedGroup 6 0xb4e501858914560b4c0f9895f0b22405c51b42d38046130c169427784ee09cc0148213031d1f16397907a8f6303f48a547a183e61b720cbc021130d011613b8279008901b65158197003a009c3d0806d0f611ed607a80868f6301ac35a87291e5e450c8638a1b146e051450f47a18f42269a0cbc1970fe2274a0cbca2b0f421f140cb89b3032e1e8403687b50f61065e3d0827704e608440cb84c3134e008c1cf870f0d7a0a2c50147c594561f143e78a030b0e288a3e7c27704e6134c84047b18f62283a3e2c2a300f60a8411d8a2b0f42085c50189471eb91ec61f289a68f3f0224067439784ea09cc10483968ee7204c40282f510991d4e0788f588d1309d4139820b120d1a1e407880305d22072214c5030a1a1f3a12ec24304b90e5e1c083328677047c06c421b84ea09cc31a8101067501b60f98a6c805b00b4122806d07ba033c016806d0f8a00b4110821a85e71ca439386b51d521dca10dc06d0f3e00b410d81f503e6272a10dc02d048a1e7c13982a3054208ec3f7806d0fae086c17385890b0215d42c38a6715d62ba456e81330ffa12543fd86930d0e1fcc2b082550a2a1f0a036c87305e627e4016824505420a5c2c48429072e1a2456a90cd00d91a2613a82730ea510a6344802d0aea21cc21491c9159d10a603686b50e5227e48528429005a21cc1e88aa5202a0f644f4442990e627e40758a1a80db21cc179885d005a091403680db085208443d847538c6a150c42b83368d130bcc316885d0f3e46342a18211098626cc2e2c02310ea01ac06d910089b30fcc52242f3805a09141508297071e27e41518a0b06ce0bcc26c83d304761fcc2ba83d1044227c226cc02d13f20d9c42e879f136e03a403686b50e52136488a83d71551136612282a3054208ec34489e085e700b44fc8a0b06ce1e7c1228979042e0a8414b838f054609dc13982f3004e27f411d84d90fe615040ca81d10b0e08844f642f3805a27e45058367048a25e41508297071e09d413984d9100220342a088230b8a0bcc01685750b12182c4fc879f0ea6273c4e683d50c5627144e090ef1eda42923a9c85d00da1acc35b86b50e221ab4394802d0b0e15d44fc8533048a44543a98f9314ee45023a9c75307aa266a4bcca0b005a27e442e824505420a5c1c783670fb9251e0f981f11369217642e88738f3e269a42ec1f30059205610884d31f111e7e016879f14aa22042c08a668f3f1e7c3d0c88113fd1e7e01687a1102a1b6c3cf8581155d1e7e3cf87c4902b00943f8c0391cf91f9e01291ce8f3f1e7c80247a18f4227fa3d8c2a1052e09d41398333067618b41cb47a1910200b412283dd05460a84067823b11021e84016824507ba033c1508297071e1ec411087c58b0227ba3d8c27504e61fbc3f887f305d2160454a47a1805209cc13b820f031e065c1518297005a09140f084d30b021002344c2210fe5136613a8273020f200440682f5105103062d8859f04ee09cc1028029018213640cb402d94061f144fc81070059052e8078560805b00b44e940c1840a00a4344402d814203044d3814b0f4200943d8802d1cf91ec6754807f021e0b5c7618a3e85af081416b47a182961e843d8802f130d1ec6754827504f2205403f47a1818227d20a5c14b0e4e429450d440185460a8414b82a50801052e4d387a1018303040a589c10d931b2439390a48db700943da414b9456044413b82790db6009400d802d00fe1b040a58a1a8db7286c36d89868f3f3aa439391188db7044443b85378d82052e7a6849101c2109c21e85370e39030615082a5018204b44d3814b230227fa0a5c7e702221ec2083c9f90f8a280c15082a504ea09cc42e8873018204b436d89a50222041c3cf820b0c6a0cec19a80db06ca0e0c4e7849902961b4c75489468f3f26d416d87b0820f044406089c101c2041c3cf47b184ea1ec236dc0230db51b2675486c9038121ce42e89f90f8a21ca4a3c083211608ac4db83d11399241e316833491c307dc36e4891840e0b5a439c87304ea09e44d389d313ea021c06d80fb01b2282c08781f700da1acc754908b0106283c11583d1146521ce4d38649143521763e289f91406083487c898710ba21cc50d87a18f4227d2439c873004209dc13989d30222241c0d7818f13fd21ce01489fe90bb21744fa90ad13a5217613a827913a642a440ac10f01b11a260e586888827104c1ef42d783920b5a3f3c2db14151f1650183dd07b20f4c519804b141d1ed613b82791fa51e8607c80868f23204c40282e910411d9610a80788ea726442ba89a08e971b248b3470d83ee3c42090c12118091bb635990fa88ab03b422a46d986fe17da367c57917b50c562b38089062a06d4580431581120c545ea46a78d3e474a0f1c1e322de136c0c945a58d5a3aea1acc0f920fe004406980d706b23f6a025c5a50096338a33fc62d0a9116960258089165a38cc67f804ba0c2012c2d28bd48cdb0b1c3c845a58096022459a866d0096169404483151a7e350413482070e261ad433f90e30c0618d43ab467f99d617a487141c5838a1ada336c04b01122cd4336801f006216940258a0d1a8207ec7c1806a8cdb012c675464d8d46420a025c04b011219342a78af68c9b38cc5e5804b8112012c326856d1675193601190c90ada33c2025c0890096169432685190c922cf459b820709a6) (ReplayFast.packedGroup 6 0x62c0d4826088c3213c42184610f71026e444809b17d122264448d6f01d2358a444c0e301ba369a428c4d30a5510c645288ab0862229a214c8a1115222b433189aa837713ec8c881ba835706ac2868503111106ae4458505116504b61a9812c817b17940d5814109ea0de401f80bc8567178c1aa8140837710a414082b304c206ec0c5904d10a110a642882b3085206a61a885e50352050242ac50510a904b606b812c90a306ec79c85d710a50ace14081c920a20a040c281bb058e09cc1bc8ea110a106ee14082c712aa06ec4f48379056627b62cb828493d325544f4828092b313f4283895893d30724828495592aa425a082c0d9020925be0d68bc901ce2f5a4abc2c704e60a1405d85971d4e05c48d2495582b605541bc84c30502278416388e70bca05040d48171035609840c4801b01aa0a142ce809291d713845f048e992ae140c4aa48e791ce23ac474896e93cf10dc21a883c93c7028461b42318ace3a02021c0430462022a4f0c2c7069e0a142cc82e093bf225c3d384310f49225e3d5884108662132449c895112e10c4449494f822e42aa272c02900e511ee1d184e507fe13dc04f894e87d7045423d842507d5277679780011339275e3158d2c8d4300843508f48939b17cc76c85c70a8513b61ff84ed1d29272e07c820d1e7a41542a44537822214dc03f47638e0a1c2475487110e56422c3b1845b07bd23f6315909b089a0fbc47e49c78922427c852419b8d961b840cd47fd890210ac0898a6f0ffa1d240038ee0935b2e044d68dc4936b0fcc89a8440936745541f144b18d2612c2474c50511d1239e28685030a0e239a4d6c4c71b2526ae69682db1b11268e8a78d969343000479743079e161ad418390b49247433c84548fd81b63c2a479c01f1fd643fa477c0dd0ece1acc89243e9803e3f2a187c031223d0c1e3ae86b286070fa406b42ff85fe0c0c187830912490c0e17f88fd061a23ba17fc303060e0bfc479461d9d4a3c7230dc61b0b161872159c273058a0aca490c6811df50be618582f912410bae175830505fa248a4ced1150e5e41624cdc139009526662be8d74932b04e45254993840644b24c8c49f21b90e5e07e839681832204060498f876e43aa4c6c207226d0afe15f91ac931300b452f498580562aea4c1c531211209a209dc6ad0e1204ea4bdc111091a0fcc2138f6f21da360439d4979822e10ac23e83ea8ebb1c443ae48018062143e23e880088ff11fc215850e928f0ec41f14943894234924a0c0012095241e35986b70e221c2487f84fd073d227e01f8eae913722043cf41c18e5207043934741873e1d0421e48999f8235c436047e58fd614e43f2480783fa201a446c3f303e6257a439c089014121764a289430822252200ac011002a017a009c0170026017a42bc1ff1be919ce33986630cd6197c4a0414784b20b2c0a341c58046071403745a58b4a1b0a411c3f71059201635b87091f65200677783de8ffb40bc7f690908fe311f41ef90a11d291fbe01091508f9f07fc1108b108f8f085420241c18d963aa40e047379d523b1a116c6b31d523f0411646fb80da1c92344c11f21e113167898021005e131228ec2150cfd12fe07b917a834b069425f84f4891f044484543f5811201f21f5c3ff1fde1d8a176c88d05da0fac44c82eb11350fae17e82f1113d048e091884e866b0ab48ea431783f61b7210dcd2d0b060c5a0cbccf11a9203ac5ed4167804e417c03040a387d6028c04940f38f8e093c3e1406d8da21b9c7bc4069805a013c0154045800a3b02015ca2b00da065c015804503be07dc5054045945601b40b3802b032e09cc034804509f609dc03e8a7114f2405c01683d907a61ed401185470a8607bc305806b0d6e1ab44c38a0f14663e4c2b881af0df62942022ca2b00da00ac5058069145601b40b3819703ee065c01580f30046167c14b806b0d6e1ab40228ac90ada29e4567820723be0f640d7895b13d101160cb802d07ba09d43da804500fa292416d880f07a60ef2022d021008903ce810898e80d328ac0368167032e2244044807d14f201162c19017150500ae0cb802b005a0b4c06d838104361a240228ad50b062b22022c02300d21ad439483df091e28da015c197004600b416980db00d21ae437286b70d5a03cc105827504e60e0419a860b04361a2403384fb04ee278c01583f500fa011413381af1f26283a1fac99913121cdc4d14167945601b40b38857032d059e2618a2b00da00b41698167040e14720b3c02d145601b416984c302ce0e341fa84d30a3b28ac036819700460e7c38786bd00d607dc53843f58986065c011839f0e1e1af403581f71526160c6964167805a28ac03682d30986065c011827504e60fd44488277073e21d41768a93132615b40b38a9b07b227721faca2b00da16c42cf84dd09f6130c0cb82670a36147413a827310ea20dc401881d05da0cce33d813285a709d413982d2832f065c3e742d38702082c199421b8416086a0cbc4c3134e00b410690f9218a0b4c0cb839f0e0a1c3c3848ea900ca1cac3f783d707ea274a3f7ca1b237e287a3e7c547041a269a19dc27504f20cea169d0f9130d09de10381cb09a60642036ca2b00da27fc50185890b0e0b4c3e7827709a6008444089cf202e3cbc4e0427785460a5c0f08277138d1f3e15182a1052e0a944ce914f1305))) (q (q (ReplayFast.packedGroup 6 0x16c42cf82b309ba0a5c2fc88e71a09055650182810a9a0a8c15085a7076e075c1f183c71d9605547c642b394060a042a6808905460a842d3916b0392028c1db8f8d04860f8c0aac2650d260552140c28100560acc50942dd89f601f2159c3c905650a0615983c905660b74501833b009e269c5018025072e3d2c5098a1b13ea282c073828085670c641a38a030566269c02780548567280c87c89850b5a0e5c2cf80251e9618f42d882b309be1b6c2cf85b307f60a942048591063a0dd450f437b8c2626d21bac3ff141d0c764ae853912c10ace501808905460a8414b82a5112203040518985023a0dd403489a5138a26dc74a852f0e261c74159842b06390dd6501804f13750d1e1e58a32863300b418c834715660f1c55443478632283c0168319068e0f1c4dd86db15410d1e18c802d068e2b041e88aa08147280c44881c901450d1e1a38a03054a0224150813504ea09e406c83cb13e223bc5264347863226241e38a5886330c644c483cb14d50c6650f802d210e280c04489e5079627c217dc9d3143e417476180dd13e90b760168a12856700b43da89c1067627142128fcf00550a06213802b0d9a282a04bc57900420f9404b870721a109ce2cf907c837715944e7417d8ace00aa0aac59f052e17da061c0330e6d028e0138ab080ab00ac509405190160ba440c4015a2a6014400a8329065611341fb80150652425c0288381065601540dd82811a25015613982c7002a0c64194909702aa0dd402a8edd02fa063406180510146466420640a38bce3e6c05141bb802a0c9c02880c30375028e00d80d5014506ee12882fa834f094470e41938cba1f520c4cc0303e637520bdc3550c8901568a98015064e015443885d9034e0b1c139814101720dd41bd8ea68283009c0dd40d1979603845e44071804a01c202ac05100a9022e1a98351011501560618015064e0bec00a832906560a040618055002a0cac418883901a214f40a0885281a3069c0bd8d4a8187173400a82c70185015600a82c700aa1734061c43f0bed01661e783bc80ab015400a832706520cac16380590326030a02cc05500b2069c0bd8015064e0cac0c487e51c3d01568a9805900a203440d3817b002a0c9c194805500e2062470f81fb181d062616382dc8283105c41f40d1802a0ca4195828080b30b1c02c80ba8187224c06183471225030e21b8435121d016600a909706ea05540b0844b064e0ca418c832b00b2015423089db0312034415980c30281118600a8327212e460c0b081a702f60ca419582fb0502215c601444b802a0b1c21fc38501710d1e219891085f71f8c3f484170fc1069e0289153002a0ca4195844b10e20c9c01381a7037706f40c441a7802a0ca4195831904e60acc84b815506ea3a9c1c287590187376c2f085e7034e291c56d80c303750b7600a838101710a162f48cea850310fc4ef40c385020a1406187a70ce21eaa142c8190ce2204a140c7b90ce21ef20ddc7a9102e030c3dd417b802a0cac1938544802b0b1c0bd8015050206f405d40159df20b1c820852b0376278440b82c7002a05ec153838f02c2278420b8812837714ac163801502f60a9c1c7816108c20e4432d8155037610dc2df82fb0bfe16743bd87750eda1bdc14285d705ba0d1c20b88b70b7623021a3c015058e05ec153838f02aa1eea16ec34705b906ee163801502f60a9c1c78161109a06ec295cffd10820b1c00a817b054e0e3c0b08ffd107a1184163801502f60a9c1c8865b071e05544f08ffd086a14ac45f8933068e030c17d85ff1e3a1be43be82850b6e1672295c461086a0b1c00a817b054e0e4432d838f02aa27847fe85b90a56143432d84350b72176c3b587471022167617d86188a5722d4465834701860bec2ff861d0c3111868ba801502f60b1c153838f02b605847fe84610f4d022e01c808a88c311843d245298f561eb432e87a888b314342ed417b88b200547fe817b072a05840ad87a52052446a230c4170f5105ee163827302f60aac79f80b888bb25644744459858e064c22c445b88fa39b222cc0db02f60d4c4f080d501b619b414084e5025910fe06d89e7112d10c669080e719ad095e5a48b0301c62dfa0ddc41710b1069e23081a70f7e11643db41a99a5a34942418d20834f116c22e884682f70b1c4f6814081270d440d3814080a30b1c0c94015858e02ec0d482c7050a167404985d7002a0a0402a805101720de44ab817b003506a616381a9017106b604483f5178106a64f0815502b603520c9c161017106260b88192825b06b44b78bd0817b1fa417b8816816b012c5a9401585023ce42e681bb016a06a474e8fe5002a058409640159e72165c2e68273058e06a405a81bb0a560de40e380bd002a02ea05ec27303763ce42cb85d30b9a175c05a81a90a5605541bc81410086071c1c683e31d3a3f9405e818904ae08cc2a2807d087d06260b882610312006a05ec27313c23ce42cb85d70ba6173474e8ffd037602d40d4852b02aa03441bc8141038e0e341f1859b034e02f47bb8207086214a2295ce9d1fca04b60cb87a2816b06ec4f082c703523a743368fe502c202d404481c9002a04b4069809b0f4510c67f282b3008601f44f18be91832039c2184529835215847f2843f0a520504021807c8a532b9c5718571157110fe623843f189106a60e5852b0a52) (ReplayFast.packedGroup 6 0x9c26983e1078101560c3805500b2065c346809a852f16dc2d880e901da2f5a0cbc4d300aa061c3e4850d139a20da02ac29709a601541e48d3e80ab016402a81870052007426985410c1635245ed84731aa210943a281970de2478c4468d1680b3009c014801d09a6130c02c82b316762f6c69f83cd001a2894631839f23861a82159c059052f015400e84d31e5e352213dc5e50bc22352120c4790e89063634782b280b301540c684d30a82173c1fb82410bc217e44e691a7053a0a5c316861f22b2016413d8d21156e240449482fd126909ee00883c9078e101c1f6405989a609044e6862d00b2469c02a83f7031a150413d8d23086a11f42b68d4707aa353213dc3f3120224a44a2894b126a161c23b834505fa09ea120c05507ee061c26988d509c60bb41998241004e015400e84c3073e1c1438883f3166e15b48a08d4d07a234c2199c3f70665090612088ce86670dbc55b82418a1a252204dc3af0f9101560c384110482026c46a84d109a613c4199805485db0f1c1e5916e80ab061c20882410136235402a802709a2134c17683d108290bb617684f4882b401c176c3350829026e1208055082218ac02c84d31ab620c441d8665106d015631584d3139a134c26881870c56104404d82ed0852110c311805511a90ebe286883680ab179401380290022134426984c306660fb402a915886670ebc772840685db13c476c88d481371114208862b0c6a0164014801109a60bb4236849f1db2034c04d42ed8852111423584110c5618d402c818d004e00a426985410b9e11bc1718d2705da0ccc159809a8667349c199858b178230fc45d8be88b172cec69f8c630c4205ba199c159066511be008846e89e7111482a4429888a1044315863500b2061c014801109a60f1c25383cb22de3b6446a846f01370b8c04d842888df111431a905488d70f3431584d31db21044013818707b20f5c1e9916f11aa34fc6998b3b1002354202ac53300a9105e69681fd1a391046269802722a90d8603e8c9a848318ac26989cc82671f0412687d680b304cc0c68027030e134426985410986016412083d107960ef2120c605005200441208efb06c21964805862d0c561a1406c84f3021604b417681ab0822306202cc3c900b11046315862d0c0a00a4008836120160364096887486670bb46934133866606340c384d109a61504099433387aa0cca02ac02b1376265c20b8054866711ac269824108de104441842418d023bfc14c82408267181401480110666248477d83610cb2402c32d862d0c561a1406c84f3021604b446a813286670f44199865b0c5a193c340855d0b1504ce45482ed026622722c5c8d50dfa200c40788370fbe0bc409943338c0a162c32a817b054e0a6427a8eff11aa200c4078837103a1f7c17883328b17435c1ea8652882f07cc350436f91ae233c20b88d084f719ac15b836f0e021bfc377877f04f6162c2ee44f3854e193c27945bd884a3f42152c2d1054916ee1b2825501e516de4bb8bca8b670734013806300260b1c0c745b18b622e4c2cf8c168b6325dc5f745ada2661c7a194c3291de50d7612c835c88cf40ac233425b8596096c1c845a782b63d4a1c7c2cb04b60e3a193c5cb05650b0e16183270721167e0768bd08b3b08247f441e783fe08843e7852f000a00040f38ea3209516462138d6a8aa311e41f991388a7b008c402913e854b067c1524539804644fa295c4a90d35137e254919c893b1ca4476446182d228c422ec1370175112e89486b2882320bc20888368883013c694443f8e5207bc3014135853a0a6409a443d854e0a640f044378a92151c30584c30e810d4e1a98134886b241449582fd126d102621290c288033d34869843c87f73cbc87e8001215d0f0e010839780620134282914082774004361801f005e04ea030c03f076a01821bac02f004246c21aec2cb033e076a1a3c49d11f90cee0108fcd12b50c762ba87f922810c664c780ce85f71224794409d813a02e2022c1f3008a44ea16bc3f31dce1c3c35e802322763392169c02301ca109c87642c987aa12ba159c2cf0be90a961ae8a6485431704180827a850f173481242818b9a0b2414342759df6152210ec1d71f7d04f6081914a820b0044069408787fe0f0c23e80870e9a1544231408787fe1c5c10e40698c72152202bc05500d2269a02ac08700aa27e48358a1a80ab01541e6808700aa015c2cf85b307f2019c13a82790502126c55e909b1092463c31a80db0daa041450589f9146e043c09e4281810e014c15282a1026a261c17d89f8810f01540298a03050201f404384fb0547129c4d940878b220a04501805700aa014c011806700fa3b9c27d870b0e1e26cc37286bd08e6021c03781ef0a92182c2208a1a810f280c06d82d3010e04b2140c3cd00a9015e02b840080ab015c02a42738a621c920ddc20d0a8d05f6283883680af280c02b8a03036a269a0aac52d0e49028e0e5819080d3280c02bc0c113fd014e50182a305420224140854d00a6090c02b81551122028c4c2817d005a01a42de81ba82fb014c50181551122261402b82810112279418b89ba82ab014c0aa802b14e9055650180890a6602844d3805780a60a0450182d702fa29d2029c2810a9a05547a385b10b3e0acc26e805304e6117468240538632015c0298e7c86330a042a681551e8e)) (q (ReplayFast.packedGroup 6 0x1bbc16b80b50d1e0fd410585830cfe33da16bccf3072e02d437782d7082718d4147c41303de0a3c2e244138c061ca41ef847315850ea6108913685af0b5c37c4173811e4562022c6b50dc2011205acce3072e02541ee86ef082602d40a0cb5b0f3e028205ac0b50aa20fd410381412062408426184cf0e1e160c35e8d2d03ee442a0a0c3f50112081c011814108be241c88581f7006636941ea8d2508ee1d8c1d484fd099d05061fa84fb039202241838875232a31cc26184fd03ee05048d288c702e613d2390c7130e0e133a2a8c0b507ea11e62b68cf4816b025410380b5206228345af858316b102d604a8b5107ba2d54077830716260f6405a441399e611e416b84131a1a104c1ea8d9f03ee431a209c1f30b121bd41f284c3202e154216bc41303e60f941ec82d718f111e637c802308f234346d181f70a33008c28c8f288df31be42ba84138826367237cc2d71b851bbe1cb8bca8db70724044820709a642fc13081411d711a9606d84008b630fcc1cd45198ae211cc3468d1c88270b5c5f6439785f633a41cb868f08261c847ac81030a6614648b28ccd05b63b1467245198e6e3432209c3970d1e3d640819165199a009428c84130b62314a2f6c5ed203916c603a81ef07aa339c6728cef03cb08840f24413872e1a3c7ac81030d4a104a1cbc68f072e3fa41028ce2872f0e5c2d887411b3116c667286f9072f22046c68ce5072e14cc209872d0b6236720f2c2db0856045c81e86c10d961b840f280cc8d4b1a943a386db004a401436086e10dde084c8bf8ccd0ba633d23a3c5190aea31f237cc6f90e5b1cb439047418b0236c239bc5811a510e5e3908ce907aa0e5c39b91bf1cda0f7a39bd01b0e4d1cb68028ea90e4e43f2390c51918a51c06244872c8dff1d9c39346f98b02370231ec1170c791bde298822303e2002e8ae842700163f1a379c221200a1b0436586e122ce079600581e48ddf15d46ca46db8aea36a22d8c5751b85146604a851907b216c2347c095165516c61ee85b10a66033a2f2c3f3091243b22d8c5b108af15d467241d583aa115a139c531084e0b6c036c06d04e516c66ca88811b95104e6d088811b150e5e3f88dbc847317943ad4227841210120bac42320110596393872b0e221ab41cb40958b62104c1138ce9006202540ba81b50142371434790350b061b6c0f78dcd047207dc6948165035e3d0c35586a90e0e1c4426784fd228105d65fb857917e902562d88413044e33a41ee809502ea012c2b6807d17e905d61038021048a05d4377902109860e7c1ec87050e1e1c44032842307860d845db46ef9b8e2fe42c182911b9e0f7c36fc4730d1905d60188cf502ea1b7c1ec807d0a0a13f47a18fa7099d1b7e018914107521c4c38c86b50e0e01947ad84cf073a3edc2198dbe82eb2fc45fa829107be0f540ba409599d2104c2d88beb1a0a40d42c181ef1b2e40c404a45b18826089c67483dd0dde16c402580a10ace2fda2d8c4130dbe1bbc11381cb19d233cc0da8bf90b620f7c1ea847d17e51bbe36f8a0d044d1b7e27d8413044e2fac03e868f07b2365236dcdcb0af2371a2d8c02100920f7439487270e0e1c441cf914107762432209c22705f74184671422799ca16041138cf28517104c873422799ca33a411382fb0b0e0a2c5fa81f30d42162426190171b910a2e299828b0042134c2c484790a8e405c0f78bfb07ca15461ec8c7e88f316242ba8bf91b9e1a340f985b08517161c0188beb051607cc3598f8712be11e435042fb844e161c2ba85890aa218ac17d821320610bee0108d950a86130c1cf83d906ea31ba113c22723720bea352c5810aea372a17dcdc10b023672113cce519d2089c3528021179607cc17d46a597e2367418ec01f03e642da114c1b10639089e01082271e5e36742c38dbe844f453c04ad1b91b1d01fe01787270e563aa4356808100fe256c7d18229044e0254379468f87ba14460258ce8816b022405a8b5c8983130410b41a183421444774468d8c5619c656181ef2375195671c84751c750b161ad83d50ca902661628185013119b646a8edb11a519964698ee911a9194e28290fe85430c041504645870a1a6a31ec47712450ea61ef90a10751029e05391be8c431f1487e461d806616f230bcd211e562f422e0ccd11a1a039c68942a18b820a8435286168c33393c7458e891c46330461f81ff044a008c81b45ff8c0a171c80145e983ee34322f3c02320d91776111822b192d176e14e82ad03c1174e0f8872089bf040426f459f81d6167a18cc08906310c160448b3085f30c1417c44cf80460e7a260c4cf098106362e3818c845b007c11645cd8dbe3e322e5c0e112f516fe44887848b6f06d46a5432b86563b4215bc29b0ebd0a8615b82a08b6311cc794458b83e6008c11090368aa3268c6e44501a0ca23cc280887489e3008c1ce895f0e0a092443e4307860e438a23cc5c303621c4418e446f8b0e11b62ba8e9288d703f4039443580460e7438786bd03ee01ba214c29d1e2d10563938ea9082308ac04143af87ee0fb2063c481018d0dbe076899e868b0084796427984f202448ac4119823229020d9c02f036501662698bda80ab009c269805913660152120c42504810cce212855085db109423c91388567351423c8d3c832f07cc68841878b06347202ac055004e134c1e0405980aa) (ReplayFast.packedGroup 6 0x43146a9445f9f2e2cbc16bd0c5167903262c080c882d7040c7ac40c982d603244408cdc82d70b5c0b540c981920b5c0b58587048a117c1ee8881019d05ae1d1816a81930e8c16b8095091e3aa439386c10dc21b2c06080670ed6460406491150aea34941ea8d2a819307c406443199a120f5468142d78b02030416b80291e950b5e18c83d905ad0c6662a80c11f2e0c64596432991023752182c3051631042607e8764819709344ad40c180ce0e8c060802d0196042444085791a9504260659061074603041ee80cb012a429408487291e9a1244194889b09b23142194c067074603040168095214a0a443948f4d22062ca2084d0a50e4e3aa43648eb104423342065cd0100ce0e8c060802d012a0f748528291199e2cb4364802518aa1e7c8e7810900e5030619490610182188406543299a0203060658537018241842c08cd0818346e406585370052153c10280c122d23f942e081c907ba0e8c2e28313002e3ddc0c785d70652099a2e2c1c90afa456c858859306f2056c51c8fc88b83295c598454f8196109c29b85811d9e17043668d0c8a6f46e429b854f199d16c63c28b2c8a9f2cb40128a5722d233ea29bc54f0a6e333a2a7c53307ba033c62a45378ace109c019863d1fa246ba1a0c3d51a29032e1a0855101950d06065888119ba3b3c69483410a6d032e68091b90195143e1de87c881970e8c06580d507ee0f74287802521f245a41a08d291ad214de21380e70e01143e1dd84c987e620b220dc0330bd903566a590f9166d032e0658b2f19a2009406a85371a25035668980d51a29032e59680cb0992336406a8cda8197032c68083d718aa341c01287b100ea07bc20d8cfa8197153c6a58d470f6211f4215850f1eb2348c1ef800701b60b6c065454f81aa340a29bcd190f6201d468681ef00b246aa264c57507aa337a20dc2db0de50cc601080310ec6424c29a839e8193044416d80df01910c662c3802106ea40148a2839f0d86170c35687150452256a16fc58917650b268dc8b2c852f0f543b18b7484e715d463341c180ce0e8c0168095038242941488b3c8383161c2bc8e1e8283131c2d840d5883646fa026c53307ba033c2c0804c81a3033c58b40ada3de46fa02cc0e704e5013687e8c98805b050404a804d0ed602b40168bdb21fa034402c87271d52422c0878eb1043e1c440e081d121fe138c2b086ef01aa080c13040d58ed2043406a40d180b21c9c1ee8ea9067e07442488ea91d620b243e583d5049a304202cc05901a22bb42c08bb880b30164068c0891769016614b805901a10a5e18c8bc281a30f540e8849107ba0a5c1088815075244bc3058331099212cc0688887112a271c1288ae4852f12441ee810d052e0fdc2578157115d05063b58095015a00b42a7404d8ed602b45eb802da0c21be404a81410e6e00b42c08d16805b00b402690fd0e4e3aa4845810f0e523d342488581006614dc16f85c51a190b7e0e88779041e334407b8a0701aa034c16f80911432276a026c4910a9a429439487270e561c1c38886ad210a01345974737a0c21cda049c0170076024c0c7473782821cdc1ee889b0f4b160462b47378df202548528491028214cc2a685810e561ab439387110e521c1c1ee80cf009a2c5a37cc14120c218862c08d12816b07e405a43978112317a0a0c1411102355a0a0d14f012a18840a087a5229e42943938ea91d62087c1cb90051a310e5e0e886f882830e5c0a0462187b2117e631914f18c90e5e8a78d4a815b1dac056839708be159c5ef445f88be159c6ac445f812a159c76b845f0c42074485287271d523ac410f90051a361be610282608c4338cc59f445f8ace35321cbc0ad0ed602541cb8621186e312422f8bc08c431be46268c390c422f0a37cc095141a1be485287271d522ed483d900518251be661d8575181d15464408d4a872f0e5c04a88811aba42943938ea920f631921cbc09511023a141cb8cba815b02543d5876b07ae02b45ec90a508371c9c388841b1e5d02b604a8551015a14cc1ee87b50e6e0f7437c84251f9e461a37cc89b175102b637c83dd01591ede010826e815b220405645518aa214cc04a83dd0e6e0f7473d84851136033c1ef8ba1048a1ca439387b70e5515461ee88810aa11ede38387110d5a01323d5c76b17ae1eac37c8aed07ba012c0448b3e8f6b14cc1ee80cf214a1cac35687270e221ca4383849107ba0914025804c8f5702541ee889b0f5638cc59d47ab87ba226c04a8e33015a28345978575167d154603d8551019d1dae5e6816b82d602543b583d50066267468147a78d961b8406447a59c662cf23c2c08918a91df60678c648ed70f6462a40b581be02d23afc0cf19891d1e1ec8c6282d705ac3a347418e8244623a3c7471a0d1d6e05b80af07761e523a3c6f91a1215d467c90f916591d06397848e8e6f012c06740ad8f3e02b4067472d833634741b58d0c8df338cc04a438f81160e3a377d08707aa2f9a347c2bb0b9917161f98454841308ec2b04071841203dc038430f8f3e323a05ac48f022202d2056c04b176101360188021061e450402680ad073d1546742804b1975117e3e290a4872f1f1488c42d78aea34220cdc3671ed10506019899d07aa39e204acce9012a1bbc0da80950dde07ec29983dd019e0f942c08c70816b066c3604095812a0f7437782d70282))))) (q (q (q (q (ReplayFast.packedGroup 6 0x478c85888e486330c640608207231a283401683dd07460a7c04a80e90996160c6934319874603040168069012a03ac18c8396860f030481084c3060d0a7e10381c9004e16fc189829f207d0c1e43a802c859303ac6a6427384e61be41ee877d04e70b24183802d08260a3c315869d005a0a3c31580c104e63474269854703de177a139c02d051e18ac13981f30b12153a139c02d051e18ac1ec827285930b2468c85ed07ba0b2401680230b810b2601680c1060e134c16484d9942a0f92164c2c91a3600b40f985c512bd0b26164802d07b207cc2eb4307860e136437986f98bda3462379c02d08260a3c315869d87ca105c2c485e8830f00b4147862b0bda061a26cc30707ba136434e86f319360f6471446f3805a0a3c31586f30b120f6466446f38b123a4a34ec02d051e18ac2cbc587030d0c1e2cb830714a63462183c3070d3a17b468d43079a2e00b41f281ef060e13c40fe858904923ac43608ea90e0e1c9c26783df098610cc2a28e310c5a3a0a34ec5ed1a26061c060802d060e03bc686821107aa44bc34e8d148c831d8c26745ed8b1600b22cbc597005a190471485ed21bd19062c38d1a89b313642c3875e8b2f1d1c1ec858718ad14de5728f3089d32bcc8d98bd884971fd4125881c864b196c25a412584220c92016c02d0fe213a2034c2070b7e07242cb85a121621a64034402d824a00b429b44e9824a00b427443f188ee1d3a092c02d17be04942b383f0824b00b45ef80c1024a28340168575179d16c61f680a50663004488b4125805a2f6c2b683308183049406045a3a3122f3a0b2cb0b01122f12092c1250b62168c00f816521f9168e2d881250b0e40d432088010b461bcc1ea8df3062207dc69246f387aa375a2d1c3a30b6204942b690350c82168c04a88011bee37f456288088c8316c400f90b3204e341a2d8c5b107aa19022d8cd030fe216c2320c641024916c62d88cf90b0e0492377c4a90aa91a763b1858f8986133a265d031062234b225cc6631075049609280c0857b3cbc581418987aa2f7a092c6ef1c66062412281b50dde067488581ef21c6036c0118d0500fa0fd41ee83a3012a164c797840f10020eec1ef914308e60af425c81f71be61a7409244b983de036c209903b0b1e34b41848802857b37ec85c8e02833b1acc35b87110d5a1c248a08f93221a3b9c267819d057a12e42e184ca8ddf06241fa81b516d601f401183d916da3cbc5b3828f0ae218ac5b746eb80224152366c20b21e51b0e2b88e8a8c7b33242b88cc68927124c5d94189831233e2310cf2f1931177e2498f2a83130624060453787aa2f62274c3d917690fc60168bdc861f3cbc61d418980463cbc18784e90312257c1f88229a2161adc35686b30e22257c37a85c30b0208a47c944e9861e160427483e503de162412482511d621b0436187070d5a133c7c984c316d6147c5b744e98aea16041ee853703fa1624274828f0c6a275a29bc5811e5611cc2c485370d1a38141ec8c9288bf0f64593430f8bbe0c3c011845e8bbf15d418785de8bdb331c74083d708ee3a2a2efc3e512be17141ec85d792be0fcc86383d51971171638183d707e6431c73d45c19e5e02b2187c575061e0a3c31a862b0b12381420b83d907ca324a187c58107ba162c187454f9996431c1eb8e908a6f0f74274c0cf191d117e7978189805a06221a0c61f0d290cc60168bde818300b45e640b58e521cac35a86ad1e9209447a1402d805a030405a8029066102d61a0802d01f202d21a0c06707461dac060802d016a0cfe7a5801121ee3f72170cfd905c10cc6102917f01690b261ec8c5684e7162463440c184e600b405a80f90182411c67c4019803213a2139c02d016a03e406090470746019c3b5903b0b12342a064c91720a9030601680b501f21394683858119f102b60678cba805b02b40168551019102b603383a30192030405682c9038303c47f240ad8c4200b606480290dd602b40e080c900ce0f741d1889b066202540168491214a1ca43938ea90e220cfc6328c570426411c06d827307aa31842128400867f0cfc8bb9005235d0cc6060875303810b262bc802c8383032483082c9015a032444081c08593032406080f1208e02b48dc8b3c815b02b42c085de815b160429780ad0681032606482c918aa0f6432042c9816a019c1d1802d1f5e3154064c0670746032401682c901290c6601983d5133a351a164c56d0066267418c40c98192340402482c8819302d43a982c9166d02d605a9061019102d605a8cce819302d40648cd0816b0cc42a7833108be03240608cf92302343405a853307ba14da198c3a3012a0cc406080ff08be14cc06483dd0a6e3f9462a83d707b2340c2158f9701fe3f945968fcf0d5644342b380ab0afa0d246b04537819e315a198c0c10746025407f8f9708be14dc7a58fe5003a2cb41988d03093e26447d083ef056114de22f80c90bbe0e8c04a854d01823e5c0648b2f08be0cc48d7445f88be14dc2a7c3a30272019c830876a8a6f117c09c83a300ce1dac06483dd0a6e220426c45378e82117e1d1809508be032406085371a1a1ec468c4537a1ee431469444d9819e327222fc3a3012a0324060853708be13641eb8c57218a319222fc0c10192200422f4537818203241d1809505ce03fc7cb83dd05b60eec4bc84d91e6a0b8c40744d99a2a) (ReplayFast.packedGroup 6 0x9c0498526835f09e40874127884e0fcc24485e505be10ea047c7291e9a0fc200dcf9b011e006a087c0f51fb9030682a8542803303d4060801920a9034609280c181ea0a2c2a1404d809a2204131804d04620f5487c801707460eec06083110a3a095c25783f709162adc4a240c181820134118820d0a92151c2e783d501a212bc00b8d2121f20e8c1dd828907ee02dc55b8901128a24a443782fd126a469c20e89488183034400b8033009a08c487c81271a7608c40269077003a411407880db041a151c1ea84c3002e030408781af2161043e11782b3086d034600b8d21009a08c41ea90c51396043c36086cb19d634f409f8cd6809b013406841a780f601f2087d08b051e005c0d38db6809b08c40878311009a13ec1ec807c821f005c5ea827d021e013400b823107b213ec183427d821e08c4026807b05b9043e08780d08297121c504410f87b20f5400b810f1532317418c8033002e3aa467590591a79043e172810f074603d481d916307aa005c20389cd1a7e34f46a283ff04f9043e172810f0d66005c54c910a821f13ec1ec8231002e0c1c01980f520763aa4388908b1d62043c10f8759058a052a172c01705ca335a18cc6b322150b961ea83d9002e317400b8bd5002e34840718a9905ca34f2183c07d17790b9620d87670006404216fc73b00061d2a164c3950f650a960738be4852f0a242ec8631089d0a462d583030122415a147c1151ded0a2e31886230c024152142c0e319ad09f62f5884484e30a6486b404d802e013469d41a78066005c82c848f1af5013611881a700f609c403e827d04e208c40d38017009a348407780170a022cd2026c3a3077a082c0198017166a33fc28080db01ca335c02686a90e0a3d0c26781af098606448c888d284fb09c4118801704fa01a467f427d802e09f41038cfe84fb005c1428fff10e909c600b8cff002e22045ea425781fa4112118c23104ad098e00b83d918b9095e00b8d108463069c118858b01a108c6440801719fd08a633f9032834f0f641e5801718b906762868854830f06540d288e682871f3428387d0824f005c59a40d1802e2f52060c0211fe20e7a04bc579046100c659880ef166d00b659480e504ad005e00b8097002e00b4018918f08e6103c1ef40978d561c4c394828b221901961ec80a0802f005c016806500f6025c05080c101a215d42b38b7881a32ec42c08b7a818300b4032807b012e028400b83e50bda2de429d8297099d025e016806500f600c400b828f0c56025c03e856d167e00b403d807d0182005c81083d50986160c3208baa812f00c4016828f0c56104c03280170182025c1f281ef082e16247f98b76812f01940c3803080cb005c0328097005a06d400b8b3c812f0f74068822880cb00c400b802d0182104c147862b00ca025c09381431e56124c2b88a0d175d050e5068270824f025c016828f0c56005c05ac56d015b160c5d94097805a0a3c3158017018228341ec8b270b062c82032c031002e0194597802d051e18ac00b857505bd0196018801700ca0f6458b4065805a0a3c31580170b12117a018c031015a049c05a802d00f601940508a8d1c3e2a2c04b40b5806600b427880b507ca0f7c128875d0d523e4a032c07b005a019403e81431f260cec35484fd2131050e01686530a121c82032c02d00ca1362093d1b90159013638890ff09c63aa4845810f1d62087c2b085470a92178c302827901a500c60268273006216dc0164031809a091401681b5015a067406d80c1006209cc02b83a3040e049c4f5807d0ada160c81a8291197a32fc1ef847303ee328448e862d0706130c19e86970672443c13e81850c9e192c0a18f4105ca02548b18666824f03041038245005a06d40ce80db07ba015c00b83a31c66025450683d9077a1f7c0d383df08e6098c5658e8103ee1ba4718838d2162049c0b482a502d9098e2b685831d0e2b441c690b102d205b41528262834f0a446a4419d805a438c84e819c815b09cc00b8b36809b01348dc8d13063a00b2026c04d015a005c1ee81a70a6603462c080d0834f00b400b81a716e62dfc0fe910b12be3cac37a86b30e220b220d3c0ef086607cc686404d805a438c35a8729009a00b487186b50e520f7c359871110ea3c2c00b8273034e0b262e18b730aea161c839840b122908a60678b22834f42741838396815b02b4299802d07ba008c06785810c4102b626580c107ba0b240568211063201942a2862d034e13ec689802d03e608a20d3c1a71a3a160c70e41a78b0e16247414065806200b406084c309a6133c382870f0e221af403283c31e92069c7a143198182084400b802d165e07cc37a8319098644ba164c02d002e10cc8dc82c88867257c2198f2a899700b487186b70d5a1acc38880171e16008c3588f6b166d0e5e114819c86332dcc2c48ba2860f00b487186b70d5a00c484e8f4304a20672164c1f3165d005e0168017036a0b2400b802d03f60f92164c0170a660f7406787a4802f00b416488730592005c2ba8d188593005c18382c9002e00b420985750bd21462164c01705920c1e016856d07e90b2600b82730aea344a139d1c90059005e139802d0112028416480c1141a081c0e48027005a0f741d18413051e18c41898017031e3bcc8ad42c9860e0c640608207005a0e8c16480950182072401683f50b06)) (q (ReplayFast.packedGroup 6 0x18b4315860b02f2072412f823704661bf42e0818707723ba4332828705e1061e71e8e4f1842391c0bdc425004611dc077874482f301a41e88503034212f41628185077a14cc026837d03ba130c103862d0c560c2a034c2c511020f641ea8533009a0f441be81dd05ea0b140349021031a151c0f785d9077205f432040698a6601341e8837d03ba01a431182f502f618d41188179056e16ca0bcc533009a0f441be81dd00d2188c17a817b058a01542a08635031a09640b8829f031d05c61de85c5028f199414d817080d30f641ea8533009a0f441be81dd05ea0b140bc80690a8e08440a3825b06aa166c2b0406982f20b1402683d10a660df40ee82f500d20d142ec8027031a151c0f78211056e178c473818709ea16a47754179809a0b141e8853306fa077417a8069068a130c11885bf02f20b2c00d8625072105e6299804d07a20df40ee82f5046201a426185bf0a820b140bc8345831a14cc1be83bd106e0cac41983450a1e0b2c2ed843d1d4220d427f84e6868b142c71e8b8918420cf4723432b877a130c1a2838b0342026a034c2c5040e173c0348547031f0b140e48027040e0bd4299804d07a20df40ee84c30462435c195818f034a158420980928b9f0b14103854705ea14cc02683d106fa077411890d70b9e09660d082590ac1173e1e88533009a0df40ee82f5031a173a0b8c17120650bd61ea82f48b373c0c2cd85a90c710ad66878bd30c420ad44af42f5858a220417a82c520420bd41e8804d0a8e07bc2ec864b0c01190671e8e4f13b23082281d0bd05890ba630282e90bbd0c365438a8f061a26e200dc01b22b10bd61e8804d05ea140a300c2f30c81140e28185d88b673ba410445038c96343a273ce590c963832186c1fd0de90bd6299804d07a20df40ee82c50a820c340e4825f04660ee417a441395462aac52d89b9004609ba17ac1c9011243e417a430d858a0c341e88533009a0df40ee8ee311020f642e283bd07a206841c5c8370a0620d2186c04d07a20b1444083d9077a14cc1be81dd0a820c32178c2e90826141449882f112590df60158aa083bb0f540ee430d84be08cc17aced90cca171213dc0951b5507760ee854284af139c8374231854e0d541a8823083bb0b141e88549040e08440ee818b030601342ef830d04ae0ee4031883910063d4c17a834f101d095e12b82c50a9207740c1830d07a20ee41e8804d06fa09ec556437d87160df4162802707a23e6c189430d809a0f442a482c5040e08442ef818b0a6601443b483b9054107761628549040e0c340ee8542861b150c16283d10a9208441038213009a130c0c585df077a1f2441c8803061a21d43008f4f184107361de81cc8a13101c1d741cd906620743e4850904aa38320bcc3b90b65006e01381cd02f2006c54845b3804e017c2d98f9a8c0321d460545cf877a026c2e24257858a22041ec825685e7381c2418e0a84af15242e7804d07a207bc12b864b0c01095e7218c271a3a32b411082f304ad19760f28be28ca7038c66a464b8b0a162471e46419c0e3cac605462183e62f4a302c6051a1a07cc60a42ad804e0ab414d81bd22be00547e4461787720c02302c1f103ee302a300ce070b2e38322f6c8810589178e6108e471c9e260471645df9c5a34842c38d0c8bb3390c2cb8e588baf348460a8e2b067a2df2150c839100620ec40e85fd0cc20a822dfc9b915462a9c2df8aaa868b38f45c48e47068a393a2e7c90b0589024e162820707a2024a185c30b0b81171603e8c208b83348460a8e2b1a4a16fe0118f2c8b6f0b142c7c4d30a85153e0d486168a4f208433d884a851f0a3c4c58c768a3b141c68e40b1816200548af8ea68a33146433b867b10b11466413866f105114363b083fd0321141e3f182490ff5140633e8679104d1386010802315e504ce2708132867713c419d44fd904219ac42744f18cf219a442d44e3909614343e544e184a209243e1433b86762132174c8fb11e20ba447b436586ca35120a1c1430cf619ac42d44d99ef63482265c4370fba2b5c3f544939a4234342c48d2c874723ac69642ef85de0e8a0bec17d106512463788bda891f008c3a2445f88be25a433d893c88bf19dc33a866f127510ee32f8675127d064e3e981930fa110de68e81f11a590d0601188de860320e441b865d10750bf61a090190d290bbe17782f122210bbe3ff82fd1019050e41386631055041e0a1850d0a12214a028c10700a20bbc18087fe854b0a94690441d87822352152c903054a30a217cc07d18590bae17588f905f22494178892e86cb21d41b241ab886610740d5443380fa312a20ec4e106cb311461e834516190bae1b282eb11f1106e1e0830b8fbe200c18582f110721bf44074413918a233417e88c8881f00bc4ad86bf0101102e0f881e4827f44544a9813e811f023c8df43f5805e26721f8c3bb0d0d0f960768b2a8787124448c43a38fb21f6c17487dc848f0084123414b822a03a40a54397819a001c042416f83e605ba1c1c02f0d4214247c3433d803e3cba19dc66f10950c7661685eb18650c6636a86d30d963aa48824307800e3aaa172c13523250b7e24c84851ca90b161e8804d19f90ace68e8e1313023852145c5891a710a262c7854684fb450c72a4279842e1512131c4fb07ea2f4a073c0e7024d095e4768e5484633ba42b040938392) (ReplayFast.packedGroup 6 0x1e0c0498051020d024e46e81330126124429440518a92081c02680470f060adc00c823f0bf623748038051078223543fa88350aae3a4a028c193012614a40ce8490809b150c00c804d00a203040248207047e04e40c1848b095a117c3fd88210f96138c0db40c19db2150a028c04d040e01441fe85191ab6165c6a24051809a081c00c80510182146408381339a3a11b473940c1803214cc06086570ca20a642cc85f481831d840604051809a081c00c80470a66062c249805106b603061e082a081630e8c1b2404d809a151426b8047092602c478d80990a32132a058c54509ae02c42f985188163013400c8d1d047e04ca026c54509ae011c00c915b009a3c6c04c80b10ce6402c17581a9095a117a058c545098634b417f8364809b456c2a284d709a2006412f91a121c2013414c85f50ce61074219404d80321514268825f21c246848ad84d70986011c02686731a5a02c40d58d448163036c1b2409382be0cea026d13d0be9011e1088548803702c47e4401987b20f541e88533009a0df4060801b058a134c2a18a0d0a8e024c0928047202e0e5400c914f03de08e40c3815103a23c040bc85610a2a145c06c815f0f46194c0d04151858a006c26980c10a8e283402390170a860f44299804d06fa18c43118779012616d409283950032453c0f781bf004e05dc1f781cd07220b0c14e911d0662101c12b40d989e2213c331884a81830f540b3801b058a453c2698047031e3fec1e8804d063e0544299837d0126189c3bc861f0b6a069404880d9032a03020a8c18f008e0c7c0b3801b058a453c2698ffb07a201341ca816303a2069477c833101b205440604163808e063c11c804d00360b148a783d102c606fc78085610a2a145c11dc4b9106d08e61aa90d6837f0f4400d82c5037e0eec428402d80ce00b211bc0f1067d08ce27d866c84633b6428642298cee10ea104c54d08f507761c6852a837f011c8d3818e832b05447be417792be061a0b3c047058a006c4c68ef904ed024e1578176808f0f5402683d1058a006c023914f0126283426981250c0a405c0e886330ef214cc1be81670a4606fc068855d032906fe0928605037e061a0e6c2a90532101c2d841958286390c6da82df032906fe88586b50e5234bc863827c82cf0b1400d84d30a86405c506816704e2410a0d2c605034a061c0ef8e3908fa39120c3c605030d0696302818722163cac3598e3b194e35cc1528766830f061c60a415d82ba018a0cace431e56309a049c01b058a01341e8914f01260ad20b3c5c703a240a42fb855905360a640b3823b0a2615820c3cc1f177619746054093858a006c02683d1008e453c131404787aa0b1400d914f012601341e884d3030e011c80b854703de05e40a182c500360f4426983bb0aba14820bccc27195a2e3468e910b005e112a023c179058a006c8a7804d07a2175c02381cd058a0f440ca817f07e106561628ff3003505de155823b0471011e0ca81a5030e05e4162801b009a0f443bc84d30a660df40e681bf0dfa1da417182a905560bf42a38091008e05da0e6c187058a006c26983d112a1069602683d1058a006c8a7818702c614042568526832b01341e882c50036453c0bc85d7030e134c89b851902c61a543b4805102fe25420c3c2c50036134c0c381cf0a86410c0ca41a19a420a2c6864187858a01341e8801b012605e42f0877909a614cc1be83bb0a4a13bc0c785c7032a405c3119043205216d414e82990662101c86b86fd04760fb4221818707e234b20cac2c500361de4299804d07a20df42f0818f0b8e453c0bc85ff032a187c2da85d703420a1c1f841a18dfa0b8c15480910a1106562458163095a13f20c7c5b70035061e27e81a905e60da40798185849a1fca0a9c2870662042c06b80d902a61e44096c67d0cd220aa085c12d02160eb20bcc2c50036134c7fd4171a0523afc0e7819082c7390c7268c27067a2e320a3c16323ce05a2049c2c5217e006a034c07d184d006e02683d100d214cc1be81dd0c5605c40c686910772006c0be88311c7a1224723401b809a0f441dc80690a660df40ee8171031a024c30f862d0c56182c162854100aa0f54118832b0036051c71e8e471c9e0fcc047401b898614cc1be801b11020c320b8c3d5009a0f44299837d03ba01a431682c502e21c6c04981790c56182c2ef8187077205f20bcc1790a6601341e8837d03ba01a4313887e82f30f54299804d07a20df40ee82c5012601a40b8871b02f218b4315860b0bbe061c1dc88d282f30f64162817102f2009c299804d07a20df40ee80690d02024c31391910bf2065414d8299034a08220bcc04d07a205c404981cc82e30b1444083d102e20684162818500d20f54299804d06fa07742a084c30c3e18b431585bf0b82220c195801b0c9e15841ab82ee82e30f441dc804d07a214cc1be81dd0c1601a431582c507aa130c31685c1030e01542a08147009a0f44299837d03ba182c034862b07aa024c261862d0b82061c2a08171054e3ba430288c50a0a24220b8c541050e1bf417440938bda0b14103854700d205e41c68533009a0f441be81dd0d0a063416282070c5a130c02a83d504b20f640b8841300d214cc02683d106fa07743428259058a01541c48207012615840d2822882f30b1481083d5058a14cc02683d106fa0774261820700d2))) (q (q (ReplayFast.packedGroup 6 0x1ca4301863503ee36a2058c4b50aa901362b880410099024e79390e2809b006467a86491a990106020804d1a7901b62b88d5480d30b6c37d404d8b12010400c8571009a389c5068dfc808301a42b9804080ab08bc2158d788083024c0348055008202c41e9806d1a22022486289711602307423f8be480db024c02080b11a2201544b8809300d215ac69f8a0d1a4207dc2988d6508560b6c071806c8163196c00c83110c6a006c1d48dd28083024c0348055008202c4688856b1a7e283469d8d2118023ebc218899f04d61cea058c09300823484034865b016207dc15940b19a42008c05e8a0d153226046f3404180ae024c02a87b1016226f46068041180102c602a8057012601a405880bf1c26030613591d2817f28346f3820b04d61c1414440b18ad62ae405840bd8ad61c3473040b18ad6196c00c801b00823412049c57100d301442c4801900d2350a020c6cd046a082c1c08267038e01042a385491d3e18940b9406980aa006403480931a3600648628bdf09060f7c795872903de1c1c14440938032024c7108d0d1bb202c44408c12816318440bd409380f6024c05e80b102c902f68308d088163008461d8c1b0c220cca049c483002e3cac1e981f71c5d01a603483110032346a034c0550032024c3d88c13004601a2049c0190b06024c6fb827308a5024e50683d31d0209cc72b4055816215cc02a80930cb6015c00a8dd28163024c028409b80323422049c01900aa196c299802b002a15c42c48dd880d33cbc71040558cb6091402b801519fe196c00c824500ae00542b88d0880a300646a1404d8b061b0a023c02101de1844120401b80a2024c02a8e16802b220400d8069002a026c31a84371a3a01340138019008e074404c801702660ed4030855910a1011e00d8069002a026c31a84370032011a04dc06900360064026809b086e34740138099008e005c0e88fbf0265026e00c823f0422347424584ad0a0d01a60268027003201a40e88fbf07b501a600d801900a2024c7388cb3185a1e8470b40558ae639c2026c015009a18d400d801900aa347421b80990aea313c8638e9080ab005402686350036006477d806903de015418f91a701b211140ac81830eb2026c2a785890ae6061a04dcd110ae2346a02ac06900aa005400d8019047e3bec0a1809b0182073c75f409b8032005477d801b028617840f784d3009a18d40b184c101a204b427e84451d7e04dc0a3406980aa134c00a804d0c6a006c00c8efb01e60c7c0b880d9088a01a469085891a1901a60c180bd0cc61fb417b881a80ab005400d801900aa3474237815080ab006477d8055031a0f0411d404d802a02c410881ef009a134c00d801901363bec03480d90286057c0c184d90b1234342b8816080d308fc77d85c70c72181c8d385e10216046405f8199018201a2058c04d0036006411f80b1002903ce0b881428163134c00c8efb095a122c0b880d90a39026e68e80f3013330cc73b87a1196d01564e68142809b006c00c8015009a08442a0823f1df601540bf81430b8e3b8c31c80c10c0e01a60a98d0c809b006c00c804d0029015668e80f302a1013677d809900aa06340268068813334fc0498d4480ab0154034c0f31a39015677d82310285006e00a8019003609dc02a8ef9040e134c31a81cb09aa05e202ac0150036081c0e5827700323be412f828d014a0054103801b09a609dc77c80550396276c31984d509f6189404c806902e2148c42884eb07560ebc2da4099802e0b7461940558036081c2698019002a3bec0b881228037081c2a3801500aa02c404d8635040e006404c818d003610cc1e081071d320e2a083c387040e235426d90328133005405881070c6a026c6968207003205dc219816701320bba0b3c20722b6006412f83c10465026e1038547002a06140c68379016218d4103801900aa006c0b38d2101360a0c20d409b85f20f0404d41879862038c6bf401b86f2072400d89f304c1059e00c8166830b005410380191df605dc0a1417984be0a348ef41078c6a188c17181070df902c60c38179040e00540c28547040e015477a85a10162006e1bc83870035061610381848163130c058418782f2081c1c08185a2b600640a884330ada35820a8cc331cee39cc0a88cb682ff12b40c680d882f300540bc801902fd060e3d486630f5905fe0c68efb009905e600a80191df6081c09181779dc60a4c77f4123891612b409141678b0615c403e8c4882c7059c00b816282cf302c64a86dd1c21058e6068e1b0dba325a0b0cc131c4226047134133984e32b436e8e5c802b163c00a40f38aea313c743833d1765030607985bb0309005600a80c101fe411a060c0c1002a242c0b183270032058409988dd0c2d0586060890b0032237400a85fb0a9207bc0b08167008d058601f802702ee016c0ad8161089905de0c1854282cf0f041804163888e057c227415182762e62099c1331a390306060890b003215240f78047808e165c62590c71d1904ce2ec80171866162c65b40c181821462083c2ab035d006e0e4801a809b12b406c4015802a0132049c56b0b0a386a028c5890b2e15c4714404d80320f6a023ce77196e1b7461940159102011c0268051007e152410386af091612b41c8849305520d3c00a817f0ee50056013805b002a1dca028c019008e01342fd8549040e) (ReplayFast.packedGroup 6 0x34413c8d21098607f41428f210389017669e80991a8a042c1e98d2f1a760ffc01183f308ea201c0ec8d21015603b2028cd3d0002026402e8050821734ec66b83f308ea0b4a02ec03907a60ee467f802700ba017c0de8d3f041234ba04cc0010032042c04c8d1c82173444085811989521a32085c0191a8602fc65780c1196102fe00c808f8f42350a03ccff522ed006e38c86c71e310006000803f1a31000600d803f0216023c0a38d1119ca11f405f80cf0232315c08a800121562cba000cd1d0af201e41e89119133a1c9c000856704de35b429a826c80f3345c03c8cf88233159c08c414b8042416a03cc3d1004a01e40304147819e006c01f808f02963d846cd8c97022a10940a383d11c35052e06784250296025400b89dd1929052e6cd8e070ea2325a0a3cc9702aa1b1c2ee8082811f006c01f8d1d0216023c6888f61165e344406788ed004215e43948707228a0fbc0a384a921b9051e5468a8b00fe326205fc1231a21023e00d803f0216344405f8f971a2634347cb861315ca023a09ac5791a2d04b68e48d128247005c687410b807e006c091810b179d048e00d803f019e325c60681fb22161acc09183d1062e386a091c7111d2a381a08cc3d11c41042e0fd90c6819303e489580c90899034608084a90c5e0e140918697050204b2035c021005e07f40358f870d6609341b8403f807e034408583d11569042e01f814301a3160401f4079a3023e5c07c8a4301720a6409a85f1059a288480586fd0d2901b6000901c807f350401f801b019e3174036807880c30744030407999d6421c697403f9a8a00fc0678c5c807f00fc068801b023203fc67f8029230201e469081ef028e052c0178021095208840858080829707945a3414781fe12a489586e3019318a4064411983ce2f52085c6c10abe4372068c03f01d6033c06840eb9f2e2f5201fc03f1a96006c07580cf007e042c08c91bf0e4e3aa44a08f2e823346e4591410b81d600fc085814300aa294a085c03f1a0d03ce1f98ff71d2903ae6a0803f8b0201b401f40bf81fa3d62036c3d114e500fe69d80cf007e006c212806d194e02fc13d81151f9e08843608082817f10946ee8ecf1a42184c32a83f30a5e430a036c01b019e187462e403f8b0200fc00d80cf023207fc067803f0036442c35987110a7a02fa01fc581003600fc1e88c0100da442c3598de7084a44246a1403f81d600fc07983b51d5d03ce06780d10af630b2075c01b019e03ac0858b0081d7008c89f86b70e1203ac78980f28287005c69a4137802e2f4a099c4a902020e140918f05231605b2085cbbd005e042a096d00b066d048e254862f0c8904665de8c1d0066042e61485bd177903ae0758c288117022c2d34107822a1cf207bc42508ea184c21c40f383ce2c6a076c385015103ae0f38cae80bb00e402e40d183ce317205fce391d2a32ba036c1ff180101561da889e803734546a985811a79003e007801900da34f2007c00f017e015400d8487001e010432d801901a234841b580ed1a86190c07b8019041a09d469080eb01f23f9479e829701a604d48c988a311fe0c2449340eb9a4200647b9828f025e03cc07540ed801e010400c8d4301da03de0258f0c81db0064007801b00aa01046a1856b064a03b2079c27507422212076c0ed040e01f460040eb851e04bc07588dd117903b600c80d11a42350c321836b090e196c13a893f00fa03b45de40eb851e04bc46140d18cb6006424380510c8612d432d820b04ea18d42c6844712da175433782290db225aa02ac01b090e003c020865b003212cc02a8d2106d603441ca80eb0c2224f477d893f0c86350a075ce630ae6384a068c01b001e010432d84b301d60342076c11505ca230a075c20d0cb6006413a84870c7e0142068c01b001e0154690836b01a230a407480eb01122e3c87186b90dae3d5a075cc2901d232bc8718ef10295034606880ed0c2210b2068c4870032398c618842501da18442474055801e015405fc0510ae6344202ac20b0036121c00780bf00a2190c8a580db01ee015469d840119ae1d2426640bf8036003c00c80bf00a215ac068808901d630a47698b0081d734ec06cc26b0dd90346243853101a230a45de8425022a119a068c02301a2321c08a822b0106379c36086b521f503460688caf196603ac1d4860b0859034608a822b01061b0435a90cb1a7502fe24386430cbe398c618842500463fe200dc04119d6003e2c480bf0036010400c85711a3615c4241801901a2038c106813d00ee0e8483b800f0cb6083413a865b01b213f4167919320e20e4a071c01917bd034600c857119ea03442b88c6721f215c4241811521562cfa068c0190ae22f7a05fc0410cb612cc00d80190ae202fc68d857119ea022403d80d101c605948308b6c81c7120c67a83df0f6e1ca42618f4d037630ec1b78c1a81a3022459f820b0906196c01087b70986151477d830f22960cbc27e40bf8ae2346c2b88483017e15c424180d1167e43e461d89dd178903461ef87271d5246f463340bf97f2370c106842507be365439486a5208d02f600b83d31a1d024e0f7910a809b0f4c04a401b809a120c020865b003215c405e8da3003602fc0498d0c817f006431a83a91bb102f62b88483003202f401180bf09060064695809381d2024a05fc8250b1902f679583df03de)) (q (ReplayFast.packedGroup 6 0x4cc1de813f1cba395c72984831e56378c0f780a2827f046400b856d0ae23962099c3dd141a003c6f240b387ba00641eb83d3012a05c41de80b307ba006431584a9071a04cc34d869720160a1c09f4171803228340078c090c5612a41c681dd0bde1a5c2a184470a360fe413285ab046a196209fc0170d0e3052052c62b0d1a11cc1ef843f1e55022e03f83d302860f4c0da83d9010f159c043407f80fe022c0ba8065011605c403f80a518aa00a48c0917f18c2316409f8c50814b02940bac20518a902964b38c5280ff05c40458065004201fc8a8820d218a0294014917f199a0f7400c802f19de33d42989092814b4314671407f8fde05c4045806500fe08146718237014a333c08b8d0280ff05d4010857912ce33bc4fd89f708fa01fa0bac96719e505c60b88017079e316a0b8c3dd00ca022c0b881750032063c0bb417580ca022c0ba817107aa05de010817a82eb159c0b88021145a455a0b8d0c501fe264424f8fe507de4514383817107aa32442b38c8e82e300847d0408b80ca0f7402b808b02e2028403e801902ea05dc0be819518fa445424287291e561ad40f790e30c0603a431a8ca482fb0f7400c856d198505de1ee8019004200bc1c181ef08460e7c261851f02ee267423c417787ba00642b685831d2105d603e83dd0142006408c856d002a34220b8cbb501160f74017817102ee06142bc8175003215b45fc899d188505de27d802f004205dc4ce847d135e26c403f4177a2a22fca0bacc41133a2fda0b8c08b00ca0f74093801917be05c41ee8019016612a431586e30ada060a0b8c3dd001e2f84315898d1799049e093812d826e0f445ef41278ace2f72045c06507ba022c050807d00320d1c27d817700fa02841a383dd003200840178383048e07bc0938423200200841cf84c3070607bc27d83dd078204b4118817c825b00848a88d94824f01f41c184fb01420d1c1ee8019158a07dc10d408b81162ed2051c23122d9022e051818f07ba022c5ef40a5a156449c0c688768147159c0da81888133005c6f14065a3720264032409787ee1322032c0211e5e025c0328c5f014600848a88cec81470f7400c8d4b004215e468082051d9e108c1cf8d490986164c05180a50a761f9204bd1b918be06740178065012e04b422d812707bd04b66e1899d1cf5025e0b88097025905c60c98551004237d41068174825b05fc4408c89005e04b4123817082ff05fc742419d802e0f3c69841938ace15f46fb8fc51d0d05c66fb9001191101961ee8193003201940b84199803201920b8c19307b206648dc83dd0326006401089c3137e2efc61c857902e201fe03f83de83330f540c9c1932372026600b80988327064c8dc8d4c8327064c0cac56d00f9064e8dc8bbf031f08ac0178081219e00bc0108f370102063620c82b10d81062e05b8796830f11f468a4185978230fc1fa8bf483072f040c18be9129e30fa0c1c47d187d05fe2b68e7e82f7454467a4179823e1d620bbc63d0ada160c66541738e663412059c1730ada02ca0b9c3dd001e312a096c12d1d0105c623e8e5e80b301646b54167815e3392000c3dd0afa00020a8cea902a1059600b8b3282c7109c59440698a6207dc034416187ba006459e415f87ba006459f415987ca2cc20a9cd25174e295c5a54151822a3c242a98082825b15b468241278e5e4002085ccdf14ae34aa045c01917b900e601c838f0116016a05fc65b000101462158117072d0106256883c801702fc028800b079e010205fc0bf0246344405fc00b0b120144005804107ae3174028810b110202fc5ea410b80a2002c00c85731bdd042646d902907fa3b6488940e5802e2ffa047c01719f901460478d1900a215f4005408f80a2162400540519a2235042bf800b80a20f3c047802501ca3d6406d81090ea600647cb800b021634340938d128217005c076c5751a6d039602883cf0016014407283d51a36159c68c40e5802e3e2a047c00b011e039468e80190aea3582072c0e50016023c02883cf002e302c011834701d9039602883cf001604dc005808f003201442ba801700463cbc1a38e4a811f023c68c808f001601445e783d718ae039418b8d1a81cb0f44091408f8016014404783cf0285023e2c0800a800703944478003060d002e688808f02160094084875300323e5c69d8d2103e2335c0058d428217023c0858ecf19fd042e0478f971a7634843a98d4114ae335a061c0c30e09023e0478d1081a30fcc1b1408f97aa0144068808e81fb009c030408f811e0f5c62e40d187aa0146000801900a21d4c4408f59004a3e5c07e807503de034468080db025a036c0858ccf19f6002e29882230015042e0858d2a828f346c2b68d16825b3434093c12719a1042e0938cde81a30004028888119fd021e00b8c2480bb005c69b405180a22f3c000805100ba00643c0405d97aa0146000801900a201740688d1d010e12a481d81010bd20f12043cd1507a6343c68d80871a26109435340ed802e3822068c051000201741e980d10232005c69c40d180460f4c87280171e5e391204cc3d31a61017602e8051000214cc0158099023200546ff4099800211f486383df03de1ca430186350c56105a02ec051025a0144000801900ba008c2ba8f2f1cf5017687280519a22014402e80011a8a02642699016813312a431586e30032) (ReplayFast.packedGroup 6 0x1a4052c57500c901b60328575014e01b400b83dd003202942c48e5c814f01940f9806500da15d400b83dd0032077c725406d80ca0f4c0f980211e921acc75486b70d5a01b42ba83dd0032319a04cc24904a2103a036c0cb0eed01a68dc83dd00323532021c031005a01fc032806900862bcc0368af30c6a082c04c83dd0032180c3949115175215c41ef86df1755026631a820b16ae180c24e404380ca01fc018806907a6026457b8b0315e22c1408a804281330f74257845b00fa20c427d83c080d301fc032805100d22bcc036c1b5167901a61e98af307ba006403e8347016901460328050808747241fd8af0806301940b2802d00ca00c47678b2c806300b403f80650062010c1ee801900d1010e021806987a60332021c20b07a60f7402886350dde2b1403480430e521c1c270832080a328740538b0280630f74032807f005a00c4028801907a6028457a83cf015a10ac23e813280a30f4c02880a11616159c5844051820218d4562820b20760f74594806900861ca439387070c063aa41908af100da2c12021c56d07be2ea42418bb2806301fc03283dd008600641e9803107ba00640508af5084e1224099404380fe01941e98098805b0144016807f0086019407c8fe5165900b60168065018a2bf459584970179031659580bd01d22bca05ed1190e521ad48718af2808700b403280bd01de2cc459480431656037c06283dd00322c8c58f842b146903be1ea80bc81cf04443d386c1214e0024003835f03d5031688c86ff167102f6032807f005a2ca405e8b51060a2e0c0888415223102f60218b2b01be0b6c5878111018a2cfa028c065166e019401680bd16560564598805102c102f60328b3f00ca00b40218b2b214a2c3c393822b017902460488b0f1672054439340c58a6208ac20886c10d961b840f680c480a3184c02840bd9d522684040409187860f7a028c3f3138d00b603f806500ae00b40488051046e02f44b880cd81422bca05ec97101ea40ec1ee8015165902b6582804f174d01a603e80bc80a301fc016805101fe3f940328b2c80a30244016807f00ca01440518afd07ba00645c18d25168a14c413687050d66008c26784c300d209fc037406987ba00640f787310a3e283410d4051812200b403f806507ba015c0348af5160a0b6c21580ad15e2045c0288b0b00322c240fc852f0e4a1b44373914d01990146215853104561c9436386d100a102b657a8b0508560b6c0568b0903f214bc7e787250e261b9c1e990e914d22bfa056c3dd003205c4585856d160d01a64ba83dd00d20284073820703ee179c261851f002901a64ba804f023e02b45a68ba7085601a407740ad92ea28340568145165102b610383dd003225f45d685e70986147c056414592ea05ec59c411f92ea0f745b58b6916860064215806916d903be1ec8bb081cf0f740508019032a2db2048c02d093e03bc07380f5023e05e4344916301221da4201847081df01fc03280ef20c22d82077c07f00ca0f740518afd003203bc5c140e780fe0194073814507aa41842b38b6c828b01fc0738065009e2bca073c02d00fe019416b802d00fe01940738b0907ae0282073c0e702c60f5c10383dd093e05140fb8af2828b2bcc2f3807d028a46ec26184fb23460f0447a416387ba00641eb8af9162a23845b640e784fe2bca016c065166201fc0b18065005a0704596402d80ca00b459b80e714ae2ca2073c0e71699058e016807f00ca029c0184133961221b41ef40a789c23cba051c44115f9010e1e9816480632c0c0278b9e805b00b403f853300ca035483b801d208a03c406d81630bc900b603f8065026600b405180a7160500b60168af30236010c1e983dd003200c45bf8ba1170e07dc5b38a0d040e2e741de84f71d5900c60188b3107e610d2099c3dd00320f5c04c402d82ce04cc1ee8019005a05d45bf8ba117362d240bdc42b00d105d6099802d00461ebc2f241338266059e5818afd01ce2bd2099c3dd003200b47b58ba101df0f5c0ca40bd801e2c32053cb0507ba00640538b0a81470f7400c807d014615b45d080ef1705028e87181950d6a2e846698ba88133138415e8195167d022e03e8b0680ff2cbc032c06500fe022c0008d1881170f54032807f079e005c70785671c2101fe03283dd0116028c032808b02ea026403f81330c5628f405e808b025e01940108167016e34540c391210f1231ac0898c70817b019405e417587de4514384872b030e0f7a099c0ff20750266032808b00fe0f7404c80a3801e347204cc0a5179d022e03283dd0032346c03f809900ca028c045909b07de29f48a240a399ca03fc4c8903b07de34748a28709040102661ee801900fe019405180991826368c1a38d1d093204ca04cc0a300fe019401083d70132454462b409981322fb2051c3dd0032019468d807f00ca0f5c5628d0d014623845e740a3977202661a3808b8ae2347203fd1b91a2601961ee806500fe022c1e98099218a028a04cc07f01160f4c00b8d3520c2159c1ec8098827f03e483f86eb0899028e3ad8094811701fc032802101160f5c051801707a604fc16f83df0e521ad4383839f098605d487180e90b1a347a0bac01707ba003c613413f802e02945e9413387ba006479583df03de1ca4059c6030d6a18d40dc90e281470f5c1ee801907a6025405980170232)))) (q (q (q (ReplayFast.packedGroup 6 0x23c00b40d999d2462467240cb805a032c1e3806081972f6c01680cb176a0f1c2d18bd281ab1aa4066c22b0ea9032e5ed802d078e0914047804c818b00cc7d587190d8e41ea016c0a5012a00040158d3f005a02d600080b48173000467f40b58ade3442059c001166900b6122802c815b4184680402d800200b48628d10805b00047a58029005a3412052c0011a75024e1568242811f024c052808f014f000468840a5a1f2083486283bf00ee025404dc3a107c502560008cea81272f3c5ed8bcd040e40c42b58be0811f3394030c4a71f2e0efc1f14017802e158c67940179f2e0efc00b404d8ac62f72016c5631a8100ae0008bd4802f03fc25390f7094618da000c00107a6005c052400187ba000405680178aea01840168017011200ac24a8537009901862ba802b005a005c0448093009900ae1ee802d002e02240058456802f0134030802b005a026c04a808f002e015406c8c89011e025402685750125026e030802b005a025400b8055191602541e78017802e00ac2ba8c94811f0134047857501350256026808f85ba0182026c08f009a15d4016808907a60f7400583d7095e02544ca83f715ca20f2026c02d011e0224000804d014e00941e987c722ca0f5c2ba8d0d00a3014468740a7814e023a026c04d011f023c2ba802b18ad026e015802d07ba002c638408f800200ac047802c80c3018404d83dd000200640158cc7002e0d0a04dc061013602cc05c83dd000200640168089016a161c8358e20817302cc030809b005a022405a8587012502d61ee802d0016000400c85871b45026e030800107ba006401680b30136226c5ef404d87ba00b4044804c816701841ee8001015b00640158c6680c315d403040a7802e298a026c00b0099024e000849521820f7c0f787290c0618d42f44061800201841ee8019028d023e87c8bb480c300b400090f9005615b40d6405d8bd6190c42d402b814e01841ee8001003200ac3248d4d0056029c88c87290d6a024c053806107ba000400c80b2805701740158001014e008c03083dd00323cbc6a6402b80c20f74000801919ea000404780a700f614cc01583dd02320f3c00a405d87ba000400c806100b9029e000808f11020004053806180c21e84016808f017202b402a812280c315d405a808f000202e4269802d03a2084c0c89047004e031403090d90a9503160568122817302b42b685751a2d02d65e780ad815a02d40008a0d011d02d6000802d21f215b45ed40ad80f60652047c09b011e15d467c408f8ada01ec03e802d000243e4047802d000243e4056408f811e301408a8415222902b61e780e48137026c00040a5802e0f740568000811f01ec04780a507ba000400c8d950ada15d403e8d8a814b023c03d83dd005a002c16e80a500460f7400080191a0a15b47978df6814b0f740008019023205ca048c07d0015023e00083dd011e006467a802d0002024487c808f0aea362a048cbeb011f000401683dd001643e45e64001811e15d4000809107a23572048c0010285023e0008d19005a0f743cf80a1011e4184093408f8002341a043c02522d100062c08001005a0f743cf80870122023c02a8017036a3252048c001005a0f743cf80870af20d82047c001010e06d404840878002079c01680a5011e021c02a8134811f00040438017062e023a052c001010e00b41ee800b002e0e9c6cc40878002010e03d80a08003010c0438000812300b41ee879f1901023e8b08dd0810f023c830808f010e005c0168025043a33f2047c5670259021e02186cf00024184570406d987e050461a40438b02010c1e78122808701b4830802d00da0094021821d011d010e0218d010732238c1fb83f3107d01fe1f9842080eb0504610406d802e00b43678bcd023a2f4a021c3d5008616042b38017079e3842034c0f90899010e016804300d200941134069879e04da02dc1c9004e016c05c82030392022414d829906fe0972021c3cf00864184043404380860254016808901ca00948b280751eb207bc06d8567002e14bc6558d7701ce0b6c7174043879e010a032c2a92335000e08880028087005c02140519a2a031c6684043805a3e5c5e9403f946205a422e816c806302bc67a402d80a200fc0328017008600b403f803100f601a40508aff23022d8a021c3d1005a00c401f8091002e2e2c021918101223422018c03f166e00c4028c58100d900c60328031007e00b40288b2b0d92029425f8b28814b00fc596403180da1604018406d807e01b2028c0510b0200fc0348b0923922e7a032c03f002e2ccc01f83d3161d00fe0348065014a00fc05a40bd81f2041483f40b58042160451682211e6d00fe0328069007e01942c08065014a0dd48a283ef00d2005c01083cf1e5e39244c8816f18450296032806907ba0914067801718b60244032806907ba091406783d118cd00fe12283dd0b1200fa048c567014a01b659e806980d2005c59983dd003201a459f806d012204f42ba802c812315d403483cf006201b403f8533016a0f4c04880d4816b01a4595406d80da01a40af406d8aea010a034c06900da0192056c0191a6d01b600b83dd003203b2034c3d3014a01a41ee8019015901a603680a500d2019407f904707ba00642c4903b1c0902b60bb8c66814f0f74071406d87ba0064052806d17bd026e1ee809a80d3) (ReplayFast.packedGroup 6 0x60409c807b012206bc0508167002e06342128f851e2506be0d78186830304e403d80c70122002c0c08167002e0634212847507e614b434f84090e0a18343098141030a064432380de830302840054091879201ec09c81d500ce005c0c0807b02720754033801703be02440f58f130e0a3eb409b80f1208a029a0f5c88101d5077e1e481df00f604e40ea8067002e060644c818083bf05d40ea81df014e070405c41df80f604e40ea8067002e14b40c08f130e0a1a7c21381368347068c1214181812202ca04cc023044a02640c041d583aa1e840ef41e9862e387a0efc07b03aa02440ef41c7862e05ca048c07b027202440e383c920c2002a01cc32d007102fe00c80be8213009c08441e58986239a0efc3c9014e077603e813b0165030e0618fb2812307540ee83c909f602420eec1d502420f241e7800b0392009c2a6807d07720c4c050803d040e42c427b810911a9076644c8186819b3c4c066870481170fcc2d6869f098e1c14789808a83ab0f2401541bf9a96158c6a441b3801602ca0d5c06504c9048667180c78172031c0df81c703661e840d58033180a109423a889915f2074c09083c709da2ffa0d9c0c7017206fc0e38bfd1a26375c01180f3078e37420d5ccf9036606ac67c41cf87ee023a0d5cd0107e606ac1d98822835706ac68241cd9c4645dc70541b38f4200cc1f98d0503662be20e3c3c9017107160f98180837f02e40638bcd05ba340468283c707e63b9c382871122ee33f2063c42f005a031c0df4117822e0fbc39c8cd0837f1e8467c41af809e05f2063c0c709f610bc03e802c813f075c1db83c700c60f8c04f84a7153d031e06380b90546338a063c0c71a0a06bc67183c70015031e217802d19c6031c07a80b9094e25fc39c91d70ba202841fc85af060613744a640c79a0a02e41e383c9199e33f46818e95022e10ac1ff87170e2a006c38f874d0ab611a205ac3cb0031021600b8033016a031c0d68084837b0f2468a40c7816a06f40638085965a021467c40c7878e0f2487b80d516522cc459980c7167106f606a80b2837702bc05941b9815e2cb205ac09b0272153405c83c7076e3d648b280cb0792040c09783e3047e129478a872d016a08943f940b5816a04540888d6a816b08ac45c409b813602d463180b520c215bc62b40b5a0c202d444083c70372345c2b48d56837306e48c4857b1a6906e62b18d18816b060c83080b4836f02bc587409b813634142b78cf8835f33e40d5d18919f9026e0d590f9035e026c06c41afa1f206bc04dd155013506be87c80d501d506b687b8358835734142b18d068037006c8bb4085805e06aa019cbd7002e00ac0198bcc80bb2c14583854d04ea08c402e8b0c80672ed401983c915e600bc0428ea9237a2f620d5c5a51f8102163548ebb15e500ce5da83c7010a00ca0aec4a5064502161e48bd303562f62019c15d0a9a07248b581ad035e081c1e4826704c240c42fd88dd043e014c019856b178d014e10381c904c2099c1a8824500a6272404940338066307c02e8c26806700cc8bb87190d8e021408a856b188906be2a6804d035b45ac0e48027076e0ae48ee803d013d01360268bda81ab00bc06a8eba82bb0f2460890871815056e54f809f8b9a0b5446c4081878e2f4a00bc02d19da005c01681ad014a06bc62f854d1a0200a48be88811e3e08fc04f8b371a46352c66c802f0101027e01484e503a60f1c1db81d11ebe47741e4801302ba056c04f85c907ee103442e824b15c906be01680ad035b2f5c016c02d035a0f1c04a41ad835a314c04a83c919ca33a40d58cee835b0bec5e5409b841a026c03b40cb804a075c15c806300e700f401d868e805b005c2a6802d019603fc0d784a700e613941e383c912ce00440d690c520761ec4087803f889225fc2e88541142e0fe42d7803f056e13e47668522835b03fc27281ad0ad2341a0d6c0ff079206b42728cf8835b129c07f90f7046e06b431b41af81fe139405c41ad81fe0e3423083488197005c065802a8357476476440cb805a032c5da83c915e60f1c5e98bcf09d21dbc7e040cb894e00b42a68947079206ac5e68a0d01962bcc5ec8bc908562f4c5ee852d08c9032e50680f522c6032c31b41ab870204047a28a31066a02ec14c824303a900060008ab68353000426c41a5800208ba0d0c0010639065e0008196833b0004218419580021d5a0c9c0011ce906460008d20831f0004618418d800230ba0c4c0011b75061e0008b00830b00046194183800234fa0bfc0011cdd05f60008b9482f700046f64179800238fa0bbc0011cd105d60008d4082e7000470c41718002384a0b7c0011cc105b60008e6482cf00046154165800236da0b1c001172105860008d3c82bf00046a14159800235120a8c0011cd5051e0008e62828b000473b41438002385209bc00119ad04d60008e6682670004720412d800238ea093c0011a5d048e0008c1c823f000471c411d8002390a08cc001173104160008b7081df00046f440ed800237c2075c00116c9039e0008de681cb00046f740e38002303206fc001185903660008c5c810314b411581f905b607a404040cb83960e341a48265051a02ea016c02d076e129c1f1402d800203aa00bc017005a2f5c6a483c7015a34c4689918918bd023e11f87f6802f00b406583c719e22f2c62980d9048a)) (q (ReplayFast.packedGroup 6 0x98410f9170803b010c00dc01b009a131400e906100f60214680404d803a41840068ce2803b006c00e807b098a00ca00ec00d1795001622a80630e7e00147f0401b803600748308af2803701cc00e916b0392009c03d906100660fcc1228057001a153400d804d040e078c133826106a201b40988053021207941cd87050e2245dc4dc809280db0d44146806c803745ac0e480270035013600e9061009901d60c8807180e204da039c02b20c20072031c45503f219343a1401d801a153400e80b900c600545964063803a02e4579807b006610bc006854d076e075c1f18063153e0f1c2e683c9057612c40d5405d928634b200ec0b9179a01740398075041a01dc06d9077003a0fcc1ce870b0dca3f541e48b6880eb003405b842f07ee0fcc03a839903722dac471887a80eb00345a74073878e167487c8f5901b601cc2468cfb00b2341a039c00d135a33c41f9800d07361c14388856322ee36c202ecbcd00f6021459b90f9037d0166471837a80ab003404a401b876e0ae403991dc802b0f1c1db80ca801b01ec006842f07ee0fcc00a854d0456023a00ac01b002a010603d8086803715340488055001a005409c807b00ce031c00d8079141a2b640608ba50ad62eaa00dc09100aa003400a813900f6019c063842f07ee058423a80b307e6081c21781c92162010200ac01b001a3b4c00680150036024444c8d148037015402c888101222f640068475085e01ec1fb8157003600542a6823f0456246c1f0891e80b3006c00a800d085e01ec2a6805908ea08fc02e83f704562cbc1f98573123e12ac5b7405d80f604e4090800d1eb2036c1f9807480b3024459c801500f6015409c81210f620244692800d1fd21d4c0f780590dee359a00dc01b002a003444c80a6803706cc00ac015005e0334006401580aa024403d854d002a006c8308207141a01e456c805c8037003402a8015012204e403d812121f241dc00e83c716d203cc5994015801a10bc02a8091027201ec2a683f3002a031c0b38187040e11d40e486db2162068408484ad07ee258a00ad0f903d5003609c807b002e006c00680150132344a006c01500f604e400b8067018e015400680990036281404584fb09a608b409285e91e91022e00a807b0272005c04c801b0276345a00ac01b002a04e403d80170f422cba00dc055027201ec00b8067018e005400d8097166e021e09d807c803701ec09c801703ba00562a68055027201ec00b8067018e028c00a87a11a25005609c807b002e1e8400a854d00aa04e403d801700ce031c05183c71a1e015409c807b002e019c063854d002a021c051822b0116129c74a87131a2e1c1c00d81171dcd028e03d8078810f021c09c807b002e02443d08d14810f015409c807b002e019c04380c6807b00f41214015827201ec00b8067018e0154048800b1122081c0e490b10029025e50682a28117074c1db84d303a23d7c4288ebf0a85021e2a68079840e07248ad869904c20e1c1bc806d8392081c01381a32065015603d813900aa019c00b808b00f201b404383c7167a1a0c69a408b828601e6036807b02720154033801707e6021c2968079084a41d4784871d01b61c1438984e51e263a541e38b6280f301b403d813900aa019c00b809100f200a4272906122fa3c7c06d8d2502a6034444c859080f30244681406d80f604e402a8067002e0fcc04880251eb21d4c23580db00da354c03ac53120e901b67ac80db07e614b483a8d251ec6034202ac055010e0244036807500f2008c1e3808b01e634d2045ce250186394203cc05517b901d60368055027201ec00b87a11a3101b602a807b01422f7202ac31700aa01b403a852d012201e478487051e2615a457d4079960a2264608407580f604e418b801680db0154296813900f6031c027801707e601b40e5869900ea11d478484090e0a184c78980a280eb013c0488bd880db01ec09c804f002e01542968091011610942b18c3e80ab021c048807500aa01b41db842f012d01b6217852d078e01b42128f090e3e1c1438a81411d2a15a4706406d81d601b202ac13900f6031c01380870a9a01e40e983b700aa0744082407980f604e400b8075010e02441e380eb00f604e400b856900f2158c70640799d2a1c4c03c8d1681d715a403d854d0c32073438980798e0e37aa03ac52d027201ec0638087012215348b5804f01d6005c217806d084a3c2438f87050e2a3a5403a406d983e30fc03c806c828702446a94119876e4772075c1c922d6009c0e983b705723af407541059d5e004c075cf5f007a17242e64087827201ec0c08067002e021c0758163020a05f444c8172820b01ec09c8067002e02440a18475084a0fcc29681551e12102437387050e76182c30686131e26471408c8191020a036c1c2820f06720b643b84163830203ac014808700f604e4033801707e602440e08fe522d2069406d819101a205dc0be8475004243b20a1c1431132058a075c08700f604e40c08067002e024407581771da605f2075c07b0272019c00b80910a5a03bc78487051e2603aa043c07b0272060403380170122002c0438191035e3f940e080db034a05d4068c52d0c2603420d7c00b0302021c0c8807b0272019c00b809102f60fcc296861301de11d42044181827201ec0c0824500161e840ec8016830306040e380e28303) (ReplayFast.packedGroup 6 0x1401f405380360034603403380a2005c0018061006501461e38016809b003400d8d4d000600a400d800d218a2f7a01dc04d0075013e00d800d1a6e03cc6aa404d8036003459f80030052005c440801b00f601e41e380330036003469b858b1a35010e31a810112fd00c60148881006500a600d800d1aba010c018801d00360034684800300360034014917d1e3e042a021c031000603fc272803b8036015a018c033002e0f1c021803b0792006c0184043801a006c6ae403b8006013c00d800d005e14e435987111d2a34da019c01b0099005e00d8016805f006c01d401d8066006e05a83cb02ea0f2c1ea801d0036010c05f802f091612b405c8059032218ec02d805c805f006c017801d008601440c880a7026e102c0b0402f8036007402180bf005e0644029805b0c76122c256805d87ee00044b2405b8c1e184c0b64053805e006c00e80430006014c07882191e7a043a029c01b000603c4272402f803600740218053017e12b4245805901de0084017805b0b7a039a02dc1711a3a0fcc30682ec80b3083c05383f7000207d44874053803601468c080b88087014402c8053008501660018ecf0171014e00180ff1fca02e2028c003046e0704028819101ce0fcc789870b0dca03dc077405181e243d2021c191014a067430981a51599007600d80b300060154005401b879600ac00d817503ce029a00dc0430055000e001800d19ea0f2c0018094800b18ac252844c8007000c00b83c9001a355400683c7210e34da001c0b5000a014c1b3801d00a2000c00d8245001a01641fb8d4d091a0fcc41e8063103d016600d800d1aba007400d8005001a35340838d54803b01441e4801d00360014006805306ce355402e8b3e80a7003400d80031a55007602883c9000a006c028800300b24594006807b025e014c02d801c80bb02bc2408115237a1b140a6405b8902355200ec2450f7212940cd82c88007016c00d800d00ba000c6a68cdf091a044421380e10632052400e8fe9041e3422001c01b000a00346a68d5d17be337c0ff800280bb006c0068059097e342202dc0510792016c02c81031eb202dc006801b003a01ec09780530f11016e02883c900a2057402c8103000a091403d805b08520d4c51080d306360044202405b800a003400d8059230201440818f59003a0574702836d016e091403d823f0442219a02cc01b000a00345ef81e71ab9014e08881151b0d0146006815f00370f2c1e88127210e0f540b04005801a006c68d83d500360014597814b1a2900161ea801b000a014c02c8f59020634341e3916500a1016600d80a680a7016c00dc01b00a6418402bc00d1a11006e029801b0099014e1e5805300ab418405c405380360f2c015401583f2183c29f4005800a00ec00283cb014d001600d800d000a005461d90611bed00561e580a4800b006c02a800d00a600146ae848d001a057c00690610b3a3d6400a80db00b234aa002c005079605d2002c48d07960fcc2e580050306050438586e508aa01d2002c3cb03ae0fcc2468071032202e400282051d6d014e00d804d003600ac029801b17b20fac040405380362f7422883f707e6123402b810d0b3e22bc25080530c7622c202bc01b0b962f2400d805700aa2f340e48993040609844d48667011a04a40e1405580aa02b45eb4055801a131459f83d507e6123405b83f700aa06ec257887880ab0f1c262805480b7006c5e7405596660fac59c40538c26183402e404d801a2f7a020c3cb013d006e00d804300820f441e480528083010c01dc00d1a3500ce0068d4c806300346aa401d80622cfa00dc07b0142029a00bc15f001b01ec00e804d002e1e8400d801d001a339200ec07b0076013400e806700820074026803b1102340200ec01d009a01ec3d08032803b013401d801b00f60074019832900832204042401d8036007402a90e30d663aa411580410105015606e8cd0803b00ec00d801d1e160fbc572897311c2343200ec01b003a013401d80e91a1a344c2aa849b078e014a026c42f07ee0fcc115854d003601ec04740418222334201dc01b0a9a01ec026822500aa0194033805b085e026c0428029230234a41b3804103a208fc0ba8f59076e017c3f991dd00763a7202dc05500b6352a020c05500822cf2032c05517ba1e84026406389420e5202dc04d044a006c2a6807b07e6073a02ac569009b006c68c805500ce00342a6807b00b610bc04d8085003a01341e383b703a2056c8ee405b8036344c02a80410036016c06d8f59165d016e296801b15ca007483a81bc80ab006c68c807b00aa10bc18b803280ab006c5e7801b03d2006c572910680a734548438d0e809b010400d8b2e8083006c00680d519ca01ec1128899038a005a00ec0a70037014c1e4807b0036013402d804100aa028400e82070456238459886350c061b0404181151671014e02d804d001a014c27d83c1016e06ec3ca40558082016c02a8b368083010400d405b803a006c006807b0a9a028401ec1c9040e0984133806d00ca0dcc01e805a80ab006c835804c803b0074029c1a70035007600e83c70171007600e801b009a03148358dde803b0074188801b157e1b7400d404d803601ec03e801b0276006c03d807d0036019c03d8121001a0154026916b165501360068ce9003a0034595801b00ce01ec09082070392))) (q (q (ReplayFast.packedGroup 6 0x44263800502b1003600183d900060f4c00e800d0026001c018801b00d2005a00dc01b00050076001800d002b004c00080071f5e061406f83d90ad6063a006c033001900460098007030500360338007004a000c003800d02360044040800101610036001801101f6034c1e9808d0002001c044800d070202a405d82c705a2467c34c8014801b02040008007096a155400640179332064c2b5817e8027001c01480030026005c0e5869912e1005e00180170002001c1ec8014802f000c009831112e10056072817b0aca03b2006c003000e005c00080890016020425a8015005e00341f4801c8063000c000800700620512009c007002600440008081096a00bc03d80248063012c08e4011800e00a2000c0070052000c00380310026000401a802501f241fc05e80110256035c27982e0806b0004003801321ee0092000c0270006001c2998001007d0036001803b001900ce00381988063000c1ec800307a6000c0038001010202240058017002a02bc240818a8003000c003811b071a000407a84a902d100be87b813e801b0034001402d8f2609543c5402787a6000a012c003003a06d40ba4023836a00fa009c3d90005001e1e680038102013c0018075006e008c0264003800601c40308063000e00c2001c02f005a004c0278003006e01d401383c700be0092001c027002600b4001804f008a00dc02c8074805b009c0098003085e02840168052802700cc009804d004e15a402940278796013a011c035004d004e001804f00d600cc253801323c202d402b856f00a5004e027800300d6129c019803700ea008c299800b00260f1c02e86710c6a01940fe913b12be1a8480f86bb0d660fbc2e181b10d461c4439c914100da174c3fc4013806e01d4019800b000601ac027804300ca07f435084c30b0a405c0394003810e01c400180750026002c1f4803180ba0f1c0274013809e004c1db8041079610bc027803100a5004e009804d0272015c05a805b00a600f42b78032804f0f2c0294013800601d4009905300ad004e00180750272013c0fd805b2046009c0094003810e01c4027800322ca3d641e3806d01b61ff402e4003806e01340438071090204e4027800b016e000c03e812f00da10ac089914910be218402e84a5076201cc2bb805680fb00dc02681ad00fa00cc2bf807280fb013c252808280bf01f401b80750792008c253808b0e2601c481c8052804b017c01b807500fa02142b5802480b301f4042856b00b1022e35a8707099e3b9c26183ef0a8e435422440878792013a042c4a50d19002e00583cd0165020e0ae80c881030f241eb804e800f001c7d9407f910202e203cc049016d01a6014807900d218ac03dc00f02b101a601c82e700f203e451e82910c1201a203cc3d7006d01a601b8faf00d2405c25a403980f200e409e819080f300a401cc3cd006f220402d4035806a15a40194035a0c2016a009c3b703a204647578013013a0b1c88e400787fe0fcc23a84250e0a1c2c38887230e6a1b9481783a5230a118c20f807f0872001c01a8037069a17f42dc82c11e120f9c14a84bb0b290026059804f0072022400483ef032e257a01cc0b300720644014816b005500e605980b9007201ec027808900f100e603d8039001101ee44d804e80f307dc0f880e280ef12040b0403987de00e40154003800606da03ac003176901ce0018c6880e3000c630406d80063142035c00318a501960018c5880c7000c4e840618006275202fc003195501760018c5a80b7000c62a4059800631fa02bc00318c5014e0018c66808b000c63e4025800632b2005c003161d00260278053009e0224053815f001215cc0ac4009809e1e7c0148057004a013c044800b0c56426c4b9844703220654239809501720d9c0af81f302c2442c02286bb0daa1c4c2b786a3029e060c76080ab001203f4817812680af00a402b909b004a057c0f9910b0d6604dc298826d02c1015e3cf804e804b00ac0278089014e015c0af804f0f3e1f9c0c880250112002c014907f07ae025409b8a3b02c1015e027805380321e7a028c0950056037409b404f8006036201fc175024e0064025815e80770c540994031806200ec01f83e2809b000c632403f8ae6000c2528c6880770f34019403981d20d02019c00318ad00c601783cd0053000c014402f8006317a014c00101b100360c9804b02f1000600683d301120fdc00083bb105900760c68315031d006e0c7804b0245005e2888188802b05940a8899b02590036052800d019e029c00b8095002a006c3f3802a803700041fb848d016e06ec43c801b096e18b41d4801d10ca0854015401d84a60944124886b10c60d74434401b878221ba00bd06b012900560538015032202542468367002e00ac7f4802507ae3d6401c84af07ee000449c4017812a06440598f911eca3c4a00ac0a7100e0642006c0a5019e003400a87b100550056053800b0166007c7f3913a801b033c05c8881005602948f88190800b14bc00a4003802e0f24001803b00420f1c0274003800a00ec00e80170052006c001800d005e3534021806b1a55007600e80050076012400b801b0006003403d807d09f60a8c6fb401d802e000c014803b0092006c00680971a990016026803b0062012401480170036000c03d801d094e0144019805301fe259c09e813f0792) (ReplayFast.packedGroup 4 0x196c00e80af00f21e6c00f86930d16003c3cc879d0b7217f430a877b0eea1db43bf845906961e2c3c782cb0015007e09c800900f202bc03b8796803b0034003801703220d9c00d4013801a04e4003801703220d9c009801a801b0074003800c803b001c00e8451012a12a403d401d800e01fc0158671002318ac00e400b833e002a007c007001e18ac03f85490a86134c008401d800e003e0ac8081000e003a00dc009027201e47ba401585360a6400a400b8092002a002c0490009000e0038002800300047b340038006000406740178002029a00ac0010479004e00083948023000410b400b80020782002c1db0003001c00183d7017205840008011026e000c2158089000a02d4005815f0306260c1e9812680232834002400d81020582002c005036a001c0ba4005800e015401540018006001c0088017002a000400c83d30035000600180890016001c00880170042004c06f8001030a00340c8818d098e001200bc00307b2000c0068007002200744b881a90112004c1e98081032200040ac81f7002d00760018007004e008a00ac0150005005e0058017003e01bc3598711004a184400e402582de09a408f401d8d721b94359871100163d4409682690269005e0a3804702a10046003806902ea000c044800b000e008400680010322)) (q (ReplayFast.packedGroup 2 0x2400d80af00f200b4127878f002a067c002400180160e1404a800b070a0b9c01c800906ee196c00c80170c6a14cc21780af00f21e6c30d877b0eea1db43bf800d0aaa01443c3832d0f1a09241288000801b1a4c34587990f3a0afc1a580018f1600043c7400b8a6610bc008800d0272001c00480810026) (ReplayFast.packedGroup 1 0x380290006001c040807b0016137c04a80010016005c0048019003602bc03c80050422094c3c64005802e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28509 : (runProg 6 (evenMask 217) (s28509,get4 s28509 0) p28509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h21 h34 h36 h38 h44 h56 h72 h74 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s28509 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4827 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1115,(R (R Z6185 u10 10) u74 74),Z1115,Z1115⟩,⟨(R Z2217 u108 108),(R Z6951 u18 18),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z3117 57),(R Z7562 u18 18),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z5033,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1354 u74 74),(R Z6397 u18 18),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2442 44),(R Z7083 u18 18),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3291,Z7838,Z3291,Z3291⟩⟩,⟨⟨Z713,(R Z5464 u36 36),Z713,Z713⟩,⟨Z1513,Z6723,Z1513,Z1513⟩,⟨Z2651,(R (R (R Z7209 u10 10) u18 18) u74 74),Z2651,Z2651⟩,Z3616⟩,⟨⟨Z921,Z5946,Z921,Z921⟩,⟨Z1646,Z6835,Z1646,Z1646⟩,⟨(R u56 Z2875 56),Z7386,(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z4852 u8 8) u72 72),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u21 Z1151 21),(R (R Z6217 u10 10) u74 74),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7005,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3187,Z7676,Z3187,Z3187⟩⟩,⟨⟨(R u91 Z550 91),(R Z5128 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z6570,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2469,Z7122,Z2469,Z2469⟩,Z3322⟩,⟨⟨Z755,Z5587,Z755,Z755⟩,⟨Z1533,Z6744,Z1533,Z1533⟩,⟨(R Z2694 u120 120),(R (R Z7240 u10 10) u74 74),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3666⟩,⟨⟨(R u91 Z971 91),Z6022,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6872,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u121 Z2935 121),Z7431,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4874 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u85 85),Z6249,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2355 u38 38),Z7028,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3211,Z7774,Z3211,Z3211⟩⟩,⟨⟨Z618,Z5292,Z618,Z618⟩,⟨(R u27 Z1404 27),Z6622,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7163,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3384⟩,⟨⟨Z784,Z5750,Z784,Z784⟩,⟨(R u27 Z1558 27),(R (R Z6763 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2797,(R (R Z7269 u10 10) u74 74),Z2797,Z2797⟩,Z3746⟩,⟨⟨Z1021,Z6078,Z1021,Z1021⟩,⟨(R (R Z1870 u98 98) u108 108),Z6897,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u57 Z2953 57),Z7476,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z4930,Z191,Z191⟩,⟨(R (R Z1250 u72 72) u120 120),Z6319,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2401,(R (R Z7048 u10 10) u74 74),Z2401,Z2401⟩,⟨Z3268,Z7804,Z3268,Z3268⟩⟩,⟨⟨Z675,Z5394,Z675,Z675⟩,⟨(R Z1495 u85 85),Z6695,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2593 u98 98),(R (R Z7187 u10 10) u74 74),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3519⟩,⟨⟨Z822,Z5794,Z822,Z822⟩,⟨(R u91 Z1598 91),(R Z6795 u18 18),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2854 u117 117) u120 120),(R (R Z7292 u10 10) u74 74),(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩,Z3833⟩,⟨⟨Z1040,Z6134,Z1040,Z1040⟩,⟨(R u103 Z2042 103),(R (R Z6916 u10 10) u74 74),(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7535 u18 18),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R (R Z4804 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4835 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1135,(R (R Z6189 u10 10) u74 74),Z1135,Z1135⟩,⟨Z2222,(R Z6958 u18 18),Z2222,Z2222⟩,⟨(R u121 Z3144 121),Z7654,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u103 Z346 103),Z5083,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1358 u74 74),Z6464,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2446 44),(R Z7089 u18 18),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3297,Z7843,Z3297,Z3297⟩⟩,⟨⟨(R Z720 u74 74),(R Z5468 u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1517,Z6728,Z1517,Z1517⟩,⟨(R u56 Z2660 56),(R (R (R Z7213 u10 10) u18 18) u74 74),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3635⟩,⟨⟨Z926,Z5966,Z926,Z926⟩,⟨Z1650,Z6852,Z1650,Z1650⟩,⟨(R u56 Z2879 56),Z7394,(R u56 Z2879 56),(R u56 Z2879 56)⟩,(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4857 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1162 21),(R (R Z6221 u10 10) u74 74),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z2290 37),Z7010,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3196,Z7683,Z3196,Z3196⟩⟩,⟨⟨Z560,(R Z5154 u36 36),Z560,Z560⟩,⟨(R u91 Z1388 91),Z6582,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2477,Z7140,Z2477,Z2477⟩,Z3351⟩,⟨⟨Z763,(R Z5608 u36 36),Z763,Z763⟩,⟨Z1538,(R (R Z6748 u10 10) u74 74),Z1538,Z1538⟩,⟨(R Z2698 u120 120),(R (R Z7245 u10 10) u74 74),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3690⟩,⟨⟨(R u91 Z980 91),(R (R Z6036 u10 10) u74 74),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z6876,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨(R u121 Z2939 121),Z7442,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4884 u8 8) u72 72),Z141,Z141⟩,⟨(R u56 Z1205 56),Z6278,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z2377 u102 102) u109 109),Z7032,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3236,Z7784,Z3236,Z3236⟩⟩,⟨⟨(R Z642 u5 5),(R Z5342 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1424 91),Z6658,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u34 Z2558 34),Z7169,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3441⟩,⟨⟨(R Z799 u8 8),(R Z5758 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1570 27),Z6773,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R Z7279 u10 10) u74 74),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,Z3752⟩,⟨⟨Z1027,Z6088,Z1027,Z1027⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z6901 u10 10) u74 74),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u121 Z2974 121),Z7485,(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4970,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1254,Z6341,Z1254,Z1254⟩,⟨(R Z2408 u39 39),(R (R Z7052 u10 10) u74 74),(R Z2408 u39 39),(R Z2408 u39 39)⟩,⟨(R u56 Z3272 56),Z7809,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z685,Z5405,Z685,Z685⟩,⟨Z1501,Z6702,Z1501,Z1501⟩,⟨Z2621,(R (R Z7193 u10 10) u74 74),Z2621,Z2621⟩,Z3538⟩,⟨⟨(R Z827 u72 72),Z5850,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1621,(R Z6801 u18 18),Z1621,Z1621⟩,⟨(R u56 Z2863 56),(R Z7317 u18 18),(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3854⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6146,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2100 121),Z6928,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3052,(R Z7541 u18 18),Z3052,Z3052⟩,(R (R Z4810 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4840 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1139,(R (R Z6201 u10 10) u74 74),Z1139,Z1139⟩,⟨(R u44 Z2229 44),Z6977,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3174,Z7658,Z3174,Z3174⟩⟩,⟨⟨(R u65 Z450 65),Z5091,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1368 27),Z6509,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2450,(R Z7093 u18 18),Z2450,Z2450⟩,⟨Z3306,Z7848,Z3306,Z3306⟩⟩,⟨⟨Z726,Z5479,Z726,Z726⟩,⟨Z1521,Z6732,Z1521,Z1521⟩,⟨Z2677,(R (R Z7230 u10 10) u74 74),Z2677,Z2677⟩,Z3642⟩,⟨⟨Z931,Z5982,Z931,Z931⟩,⟨Z1654,Z6858,Z1654,Z1654⟩,⟨(R u57 Z2925 57),(R Z7407 u18 18),(R u57 Z2925 57),(R u57 Z2925 57)⟩,(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1180,(R (R Z6225 u10 10) u74 74),Z1180,Z1180⟩,⟨Z2341,Z7014,Z2341,Z2341⟩,⟨Z3201,Z7719,Z3201,Z3201⟩⟩,⟨⟨Z596,Z5163,Z596,Z596⟩,⟨(R u91 Z1392 91),Z6605,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2484 u108 108),Z7147,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3359⟩,⟨⟨Z773,(R Z5667 u36 36),Z773,Z773⟩,⟨Z1545,(R (R Z6753 u10 10) u74 74),Z1545,Z1545⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7259 u10 10) u74 74),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3697⟩,⟨⟨Z995,Z6043,Z995,Z995⟩,⟨Z1850,Z6881,Z1850,Z1850⟩,⟨(R u121 Z2943 121),Z7458,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R Z4889 u8 8) u72 72),Z176,Z176⟩,⟨(R u56 Z1214 56),Z6290,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2382,(R (R Z7037 u10 10) u74 74),Z2382,Z2382⟩,⟨Z3258,Z7788,Z3258,Z3258⟩⟩,⟨⟨(R Z665 u69 69),(R Z5375 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1428 91),Z6668,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2574,(R (R Z7176 u10 10) u74 74),Z2574,Z2574⟩,Z3449⟩,⟨⟨Z806,(R Z5765 u36 36),Z806,Z806⟩,⟨(R u91 Z1584 91),Z6782,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u56 Z2808 56),(R (R Z7283 u10 10) u74 74),(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3757⟩,⟨⟨Z1031,(R (R Z6101 u10 10) u74 74),Z1031,Z1031⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z6906 u10 10) u74 74),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R u121 Z2978 121),(R Z7503 u18 18),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5013 u36 36),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6358 u18 18),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2431 u109 109),Z7070,(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3276,Z7813,Z3276,Z3276⟩⟩,⟨⟨Z699,(R Z5433 u36 36),Z699,Z699⟩,⟨Z1505,Z6713,Z1505,Z1505⟩,⟨Z2641,(R (R Z7198 u10 10) u74 74),Z2641,Z2641⟩,Z3570⟩,⟨⟨(R u65 Z859 65),Z5874,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1631,Z6821,Z1631,Z1631⟩,⟨(R u56 Z2867 56),Z7351,(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3866⟩,⟨⟨(R u21 Z1097 21),Z6162,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z6940,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨Z3096,(R Z7545 u18 18),Z3096,Z3096⟩,(R (R Z4814 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4847 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1143 u85 85),(R (R Z6209 u10 10) u74 74),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2236 44),Z6988,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3181,Z7664,Z3181,Z3181⟩⟩,⟨⟨(R u91 Z541 91),Z5115,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z6525,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2455,Z7112,Z2455,Z2455⟩,(R Z3315 u120 120)⟩,⟨⟨Z751,Z5535,Z751,Z751⟩,⟨Z1527,Z6737,Z1527,Z1527⟩,⟨Z2687,(R (R Z7235 u10 10) u74 74),Z2687,Z2687⟩,Z3651⟩,⟨⟨Z935,Z6006,Z935,Z935⟩,⟨Z1658,Z6862,Z1658,Z1658⟩,⟨(R u121 Z2931 121),Z7425,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1184,(R (R Z6232 u10 10) u74 74),Z1184,Z1184⟩,⟨(R Z2350 u38 38),Z7024,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3207,Z7770,Z3207,Z3207⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5224,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1398 27),Z6616,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u57 Z2490 57),Z7158,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3376⟩,⟨⟨Z777,Z5718,Z777,Z777⟩,⟨Z1550,(R (R Z6759 u10 10) u74 74),Z1550,Z1550⟩,⟨(R u56 Z2764 56),(R (R Z7264 u10 10) u74 74),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3739⟩,⟨⟨(R Z1015 u18 18),Z6068,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6889,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u57 Z2947 57),Z7464,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R Z4901 u8 8) u72 72),Z187,Z187⟩,⟨Z1232,Z6314,Z1232,Z1232⟩,⟨Z2388,(R (R Z7042 u10 10) u74 74),Z2388,Z2388⟩,⟨Z3263,Z7793,Z3263,Z3263⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5382,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1447,Z6675,Z1447,Z1447⟩,⟨(R Z2588 u98 98),(R (R Z7182 u10 10) u74 74),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3508⟩,⟨⟨Z813,(R Z5780 u36 36),Z813,Z813⟩,⟨(R u91 Z1591 91),Z6789,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2815 56),(R (R Z7288 u10 10) u74 74),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3786⟩,⟨⟨Z1035,Z6111,Z1035,Z1035⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z6912 u10 10) u74 74),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u121 Z2982 121),(R Z7510 u18 18),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5022,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6378 u18 18),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2438,Z7076,Z2438,Z2438⟩,⟨(R u56 Z3281 56),Z7833,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z706,Z5452,Z706,Z706⟩,⟨Z1509,(R Z6717 u18 18),Z1509,Z1509⟩,⟨Z2646,(R (R (R Z7203 u10 10) u18 18) u74 74),Z2646,Z2646⟩,Z3596⟩,⟨⟨Z913,(R Z5898 u18 18),Z913,Z913⟩,⟨Z1640,Z6826,Z1640,Z1640⟩,⟨(R u56 Z2871 56),Z7371,(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3875⟩,⟨⟨(R u21 Z1104 21),(R (R Z6174 u10 10) u74 74),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6944,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R Z3102 u108 108),(R Z7556 u18 18),(R Z3102 u108 108),(R Z3102 u108 108)⟩,(R (R Z4818 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1132,(R (R Z6186 u10 10) u74 74),Z1132,Z1132⟩,⟨(R Z2219 u108 108),(R Z6953 u18 18),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z3124 57),(R Z7565 u18 18),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z5039,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1355,(R Z6398 u18 18),Z1355,Z1355⟩,⟨Z2443,(R Z7084 u18 18),Z2443,Z2443⟩,⟨Z3293,Z7839,Z3293,Z3293⟩⟩,⟨⟨Z717,(R Z5465 u36 36),Z717,Z717⟩,⟨Z1514,Z6725,Z1514,Z1514⟩,⟨(R u56 Z2652 56),(R (R (R Z7210 u10 10) u18 18) u74 74),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3620⟩,⟨⟨Z922,Z5954,Z922,Z922⟩,⟨Z1647,Z6837,Z1647,Z1647⟩,⟨(R u56 Z2876 56),Z7387,(R u56 Z2876 56),(R u56 Z2876 56)⟩,Z3884⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4853 u8 8) u72 72),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u21 Z1152 21),(R (R Z6218 u10 10) u74 74),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7006,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3192,Z7678,Z3192,Z3192⟩⟩,⟨⟨(R u91 Z554 91),Z5147,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z6572,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2471,Z7124,Z2471,Z2471⟩,Z3326⟩,⟨⟨Z758,Z5596,Z758,Z758⟩,⟨Z1534,Z6745,Z1534,Z1534⟩,⟨(R Z2695 u120 120),(R (R Z7242 u10 10) u74 74),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3668⟩,⟨⟨(R u91 Z973 91),Z6026,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,Z6873,Z1765,Z1765⟩,⟨(R u121 Z2936 121),Z7432,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4876 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1200 u85 85),Z6261,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2367,Z7029,Z2367,Z2367⟩,⟨Z3219,Z7775,Z3219,Z3219⟩⟩,⟨⟨Z621,Z5297,Z621,Z621⟩,⟨(R u91 Z1421 91),Z6624,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2541,Z7165,Z2541,Z2541⟩,Z3385⟩,⟨⟨Z790,(R Z5753 u36 36),Z790,Z790⟩,⟨(R u27 Z1559 27),(R Z6765 u18 18),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R Z7270 u10 10) u74 74),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,Z3747⟩,⟨⟨Z1022,Z6079,Z1022,Z1022⟩,⟨(R u37 Z1885 37),Z6898,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2954 57),Z7477,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4943,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6325,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2403 u39 39),(R (R Z7049 u10 10) u74 74),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R u56 Z3269 56),Z7806,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z679,Z5395,Z679,Z679⟩,⟨(R Z1498 u85 85),Z6696,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2594,(R (R (R Z7188 u10 10) u18 18) u74 74),Z2594,Z2594⟩,Z3521⟩,⟨⟨(R Z824 u72 72),Z5799,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1603,(R Z6797 u18 18),Z1603,Z1603⟩,⟨(R u56 Z2860 56),Z7303,(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3835⟩,⟨⟨Z1041,Z6135,Z1041,Z1041⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z6923,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7537 u18 18),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R (R Z4806 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4836 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1136,(R (R Z6190 u10 10) u74 74),Z1136,Z1136⟩,⟨(R u44 Z2224 44),Z6973,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3158,Z7655,Z3158,Z3158⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5085,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u27 Z1362 27),Z6469,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u44 Z2447 44),(R Z7090 u18 18),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3300,Z7844,Z3300,Z3300⟩⟩,⟨⟨(R Z722 u74 74),(R Z5470 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1518,Z6729,Z1518,Z1518⟩,⟨Z2662,(R (R (R Z7214 u10 10) u18 18) u74 74),Z2662,Z2662⟩,Z3637⟩,⟨⟨Z927,Z5969,Z927,Z927⟩,⟨Z1651,Z6854,Z1651,Z1651⟩,⟨(R u57 Z2915 57),(R Z7399 u18 18),(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4858 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u21 Z1164 21),(R (R Z6222 u10 10) u74 74),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2291 37),Z7011,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3198,Z7699,Z3198,Z3198⟩⟩,⟨⟨Z565,(R Z5155 u36 36),Z565,Z565⟩,⟨(R u91 Z1389 91),Z6584,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2481,Z7143,Z2481,Z2481⟩,Z3352⟩,⟨⟨Z764,(R Z5610 u36 36),Z764,Z764⟩,⟨Z1539,(R (R Z6749 u10 10) u74 74),Z1539,Z1539⟩,⟨(R Z2699 u120 120),(R (R Z7246 u10 10) u74 74),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3691⟩,⟨⟨(R u91 Z982 91),Z6038,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1799,Z6877,Z1799,Z1799⟩,⟨(R u121 Z2940 121),Z7453,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4886 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1206,Z6285,Z1206,Z1206⟩,⟨(R Z2378 u109 109),Z7033,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3239,Z7785,Z3239,Z3239⟩⟩,⟨⟨(R Z643 u5 5),Z5354,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1425 91),Z6660,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2563 u18 18),Z7172,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3443⟩,⟨⟨(R Z801 u8 8),(R Z5760 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1571 27),Z6774,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R Z7280 u10 10) u74 74),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3753⟩,⟨⟨Z1028,Z6090,Z1028,Z1028⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z6902 u10 10) u74 74),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u121 Z2975 121),Z7486,(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5003,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6342,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u103 Z2416 103),Z7056,(R u103 Z2416 103),(R u103 Z2416 103)⟩,⟨(R u56 Z3273 56),Z7810,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z686,Z5409,Z686,Z686⟩,⟨Z1502,Z6706,Z1502,Z1502⟩,⟨Z2623,(R (R Z7194 u10 10) u74 74),Z2623,Z2623⟩,Z3540⟩,⟨⟨(R Z828 u72 72),Z5851,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1622,(R Z6803 u18 18),Z1622,Z1622⟩,⟨(R u56 Z2864 56),Z7338,(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z3859⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6148,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2106 121),(R Z6932 u18 18),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u44 Z3069 44),(R Z7542 u18 18),(R u44 Z3069 44),(R u44 Z3069 44)⟩,(R (R Z4811 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4842 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,(R (R Z6202 u10 10) u74 74),Z1140,Z1140⟩,⟨(R u44 Z2230 44),Z6980,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3178,Z7661,Z3178,Z3178⟩⟩,⟨⟨(R Z455 u74 74),Z5093,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1375 27),Z6518,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u44 Z2452 44),(R Z7094 u18 18),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3309,Z7851,Z3309,Z3309⟩⟩,⟨⟨Z728,Z5492,Z728,Z728⟩,⟨Z1522,Z6733,Z1522,Z1522⟩,⟨Z2681,(R (R Z7232 u10 10) u74 74),Z2681,Z2681⟩,Z3644⟩,⟨⟨Z932,Z5986,Z932,Z932⟩,⟨Z1655,Z6859,Z1655,Z1655⟩,⟨(R u57 Z2927 57),(R Z7408 u18 18),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1181,(R (R Z6226 u10 10) u74 74),Z1181,Z1181⟩,⟨Z2342,Z7015,Z2342,Z2342⟩,⟨Z3202,Z7721,Z3202,Z3202⟩⟩,⟨⟨Z608,Z5184,Z608,Z608⟩,⟨(R u91 Z1393 91),Z6610,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2485,Z7148,Z2485,Z2485⟩,Z3372⟩,⟨⟨Z774,Z5677,Z774,Z774⟩,⟨Z1547,(R (R Z6755 u10 10) u74 74),Z1547,Z1547⟩,⟨Z2753,(R (R Z7261 u10 10) u74 74),Z2753,Z2753⟩,Z3726⟩,⟨⟨Z1008,(R Z6046 u18 18),Z1008,Z1008⟩,⟨Z1851,Z6883,Z1851,Z1851⟩,⟨(R u121 Z2944 121),Z7459,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R (R Z4891 u8 8) u72 72),Z177,Z177⟩,⟨(R u56 Z1216 56),(R Z6293 u18 18),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2383,(R (R Z7038 u10 10) u74 74),Z2383,Z2383⟩,⟨Z3259,Z7789,Z3259,Z3259⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z5376 u36 36),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1429 91),Z6669,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2580,(R (R Z7177 u10 10) u74 74),Z2580,Z2580⟩,Z3469⟩,⟨⟨Z807,(R Z5771 u36 36),Z807,Z807⟩,⟨(R u91 Z1585 91),Z6784,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2810 56),(R (R Z7284 u10 10) u74 74),(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3763⟩,⟨⟨Z1032,(R (R Z6102 u10 10) u74 74),Z1032,Z1032⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z6908 u10 10) u74 74),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u121 Z2979 121),(R Z7504 u18 18),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5014 u36 36),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6369 u18 18),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2435,Z7071,Z2435,Z2435⟩,⟨Z3277,Z7814,Z3277,Z3277⟩⟩,⟨⟨Z700,Z5441,Z700,Z700⟩,⟨Z1506,(R (R Z6714 u10 10) u74 74),Z1506,Z1506⟩,⟨Z2642,(R (R Z7199 u10 10) u74 74),Z2642,Z2642⟩,Z3572⟩,⟨⟨(R u65 Z866 65),(R (R Z5886 u10 10) u74 74),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1634,Z6823,Z1634,Z1634⟩,⟨(R u56 Z2868 56),Z7362,(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3868⟩,⟨⟨(R u21 Z1098 21),(R (R Z6169 u10 10) u74 74),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6941,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R Z3099 u108 108),(R Z7552 u18 18),(R Z3099 u108 108),(R Z3099 u108 108)⟩,(R (R Z4815 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4848 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z1145 u85 85),(R (R Z6210 u10 10) u74 74),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2239 44),Z6990,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3182,Z7665,Z3182,Z3182⟩⟩,⟨⟨(R u91 Z544 91),Z5116,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z6526,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2463,Z7114,Z2463,Z2463⟩,(R Z3316 u120 120)⟩,⟨⟨Z752,(R Z5542 u36 36),Z752,Z752⟩,⟨Z1528,Z6740,Z1528,Z1528⟩,⟨Z2688,(R (R Z7236 u10 10) u74 74),Z2688,Z2688⟩,Z3661⟩,⟨⟨(R u27 Z941 27),Z6010,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6869,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2932 121),Z7426,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1195 u85 85),Z6233,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2351 u38 38),Z7025,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3208,Z7771,Z3208,Z3208⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5248 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1399 27),Z6618,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u57 Z2499 57),Z7160,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3378⟩,⟨⟨Z778,Z5735,Z778,Z778⟩,⟨Z1551,(R (R Z6760 u10 10) u74 74),Z1551,Z1551⟩,⟨(R u56 Z2766 56),(R (R Z7266 u10 10) u74 74),(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3742⟩,⟨⟨Z1016,Z6070,Z1016,Z1016⟩,⟨(R (R Z1866 u98 98) u108 108),Z6892,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u57 Z2948 57),Z7466,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4902 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1238,Z6316,Z1238,Z1238⟩,⟨Z2389,(R (R Z7044 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3264,Z7794,Z3264,Z3264⟩⟩,⟨⟨Z671,Z5383,Z671,Z671⟩,⟨(R u21 Z1455 21),Z6688,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2590 u98 98),(R (R Z7183 u10 10) u74 74),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3509⟩,⟨⟨Z815,Z5789,Z815,Z815⟩,⟨(R u91 Z1592 91),Z6790,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2821,(R (R Z7289 u10 10) u74 74),Z2821,Z2821⟩,Z3813⟩,⟨⟨Z1036,Z6125,Z1036,Z1036⟩,⟨(R u103 Z2009 103),(R (R Z6913 u10 10) u74 74),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7520 u18 18),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,Z5023,Z300,Z300⟩,⟨(R Z1330 u10 10),(R Z6385 u18 18),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2439,Z7078,Z2439,Z2439⟩,⟨(R u56 Z3282 56),Z7835,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z707,(R Z5454 u36 36),Z707,Z707⟩,⟨Z1510,Z6719,Z1510,Z1510⟩,⟨Z2647,(R (R (R Z7204 u10 10) u18 18) u74 74),Z2647,Z2647⟩,Z3603⟩,⟨⟨Z914,Z5918,Z914,Z914⟩,⟨Z1641,Z6827,Z1641,Z1641⟩,⟨(R u56 Z2872 56),Z7372,(R u56 Z2872 56),(R u56 Z2872 56)⟩,Z3876⟩,⟨⟨(R u21 Z1105 21),(R (R Z6175 u10 10) u74 74),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6945,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R Z3103 u108 108),(R Z7558 u18 18),(R Z3103 u108 108),(R Z3103 u108 108)⟩,(R (R Z4819 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4831 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1133,(R (R Z6187 u10 10) u74 74),Z1133,Z1133⟩,⟨(R Z2220 u108 108),(R Z6954 u18 18),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z3132 121),(R Z7566 u18 18),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z5072,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1356 u74 74),(R Z6399 u18 18),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2444,(R Z7086 u18 18),Z2444,Z2444⟩,⟨Z3294,Z7840,Z3294,Z3294⟩⟩,⟨⟨(R Z718 u74 74),(R Z5466 u36 36),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1515,Z6726,Z1515,Z1515⟩,⟨(R u56 Z2654 56),(R (R (R Z7211 u10 10) u18 18) u74 74),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3632⟩,⟨⟨Z924,(R (R Z5961 u10 10) u74 74),Z924,Z924⟩,⟨Z1648,Z6848,Z1648,Z1648⟩,⟨(R u56 Z2877 56),Z7388,(R u56 Z2877 56),(R u56 Z2877 56)⟩,Z3891⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4854 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1158,(R (R Z6219 u10 10) u74 74),Z1158,Z1158⟩,⟨(R u37 Z2278 37),Z7007,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3193,Z7679,Z3193,Z3193⟩⟩,⟨⟨(R u91 Z555 91),(R Z5148 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z6578,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2475,Z7126,Z2475,Z2475⟩,Z3339⟩,⟨⟨Z759,Z5606,Z759,Z759⟩,⟨Z1536,Z6746,Z1536,Z1536⟩,⟨(R Z2696 u120 120),(R (R Z7243 u10 10) u74 74),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3670⟩,⟨⟨(R u91 Z977 91),Z6030,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z6874,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨(R u121 Z2937 121),Z7438,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4880 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,Z6269,Z1201,Z1201⟩,⟨Z2371,Z7030,Z2371,Z2371⟩,⟨Z3233,Z7782,Z3233,Z3233⟩⟩,⟨⟨(R Z639 u5 5),(R Z5317 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1422 91),Z6625,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u34 Z2547 34),Z7167,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3386⟩,⟨⟨Z796,(R Z5754 u36 36),Z796,Z796⟩,⟨(R u27 Z1560 27),Z6768,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2801 u117 117) u120 120),(R (R Z7271 u10 10) u74 74),(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩,Z3749⟩,⟨⟨Z1025,Z6082,Z1025,Z1025⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z6899,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,⟨(R u57 Z2955 57),Z7483,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4957,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),Z6333,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2404 u39 39),(R (R Z7050 u10 10) u74 74),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3270,Z7807,Z3270,Z3270⟩⟩,⟨⟨Z680,Z5400,Z680,Z680⟩,⟨(R Z1499 u85 85),Z6697,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2600,(R (R Z7190 u10 10) u74 74),Z2600,Z2600⟩,Z3524⟩,⟨⟨(R Z825 u72 72),Z5800,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1606,(R Z6798 u18 18),Z1606,Z1606⟩,⟨(R u56 Z2861 56),(R Z7312 u18 18),(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3840⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6138,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u57 Z2070 57),Z6924,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7538 u18 18),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R (R Z4807 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z4838 u8 8) u72 72),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1137,(R (R Z6197 u10 10) u74 74),Z1137,Z1137⟩,⟨(R u44 Z2226 44),Z6974,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3172,Z7656,Z3172,Z3172⟩⟩,⟨⟨(R u65 Z443 65),Z5089,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1366 27),Z6471,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u44 Z2448 44),(R Z7091 u18 18),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3302,Z7845,Z3302,Z3302⟩⟩,⟨⟨(R Z723 u74 74),(R Z5472 u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1519,Z6730,Z1519,Z1519⟩,⟨(R u56 Z2665 56),(R (R Z7227 u10 10) u74 74),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3639⟩,⟨⟨Z929,Z5971,Z929,Z929⟩,⟨Z1652,Z6855,Z1652,Z1652⟩,⟨(R u57 Z2918 57),(R Z7402 u18 18),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4859 u8 8) u36 36) u72 72),Z88,Z88⟩,⟨Z1167,(R (R Z6223 u10 10) u74 74),Z1167,Z1167⟩,⟨Z2299,Z7012,Z2299,Z2299⟩,⟨Z3199,Z7701,Z3199,Z3199⟩⟩,⟨⟨Z582,(R Z5156 u36 36),Z582,Z582⟩,⟨(R u91 Z1390 91),Z6588,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2482 u108 108),Z7144,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3353⟩,⟨⟨Z771,(R Z5612 u36 36),Z771,Z771⟩,⟨Z1540,(R (R (R Z6750 u10 10) u18 18) u74 74),Z1540,Z1540⟩,⟨(R u37 Z2703 37),(R (R Z7247 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3692⟩,⟨⟨Z985,Z6040,Z985,Z985⟩,⟨Z1801,Z6879,Z1801,Z1801⟩,⟨(R u121 Z2941 121),Z7456,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4887 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u56 Z1208 56),Z6286,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2379 u102 102) u109 109),Z7034,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3245,Z7786,Z3245,Z3245⟩⟩,⟨⟨(R Z644 u5 5),(R Z5363 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1426 91),Z6665,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2568,(R (R Z7173 u10 10) u74 74),Z2568,Z2568⟩,Z3446⟩,⟨⟨(R Z802 u8 8),(R Z5761 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1572 27),Z6776,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2806,(R (R Z7281 u10 10) u74 74),Z2806,Z2806⟩,Z3754⟩,⟨⟨Z1029,Z6094,Z1029,Z1029⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R (R Z6903 u10 10) u18 18) u74 74),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u121 Z2976 121),Z7487,(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5011,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6354 u18 18),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u103 Z2417 103),Z7060,(R u103 Z2417 103),(R u103 Z2417 103)⟩,⟨Z3274,Z7811,Z3274,Z3274⟩⟩,⟨⟨Z687,Z5431,Z687,Z687⟩,⟨Z1503,Z6709,Z1503,Z1503⟩,⟨Z2626,(R (R Z7196 u10 10) u74 74),Z2626,Z2626⟩,Z3564⟩,⟨⟨(R Z829 u72 72),Z5852,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1626,(R Z6804 u18 18),Z1626,Z1626⟩,⟨(R u56 Z2865 56),Z7341,(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z3860⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z6154,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6934,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z3074,(R Z7543 u18 18),Z3074,Z3074⟩,(R (R Z4812 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4843 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,(R (R Z6203 u10 10) u74 74),Z1141,Z1141⟩,⟨(R u44 Z2233 44),Z6983,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3179,Z7662,Z3179,Z3179⟩⟩,⟨⟨(R u27 Z518 27),Z5095,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),Z6522,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2453 44),Z7109,(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R Z3312 u120 120)⟩,⟨⟨Z733,Z5533,Z733,Z733⟩,⟨Z1524,(R Z6734 u18 18),Z1524,Z1524⟩,⟨Z2682,(R (R Z7233 u10 10) u74 74),Z2682,Z2682⟩,Z3645⟩,⟨⟨Z933,Z5997,Z933,Z933⟩,⟨Z1656,Z6860,Z1656,Z1656⟩,⟨(R u57 Z2929 57),(R Z7409 u18 18),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1182,(R (R Z6229 u10 10) u74 74),Z1182,Z1182⟩,⟨Z2345,Z7022,Z2345,Z2345⟩,⟨Z3204,Z7723,Z3204,Z3204⟩⟩,⟨⟨(R Z612 u74 74),Z5199,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1394,Z6613,Z1394,Z1394⟩,⟨(R Z2486 u108 108),Z7150,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3373⟩,⟨⟨Z775,(R Z5708 u36 36),Z775,Z775⟩,⟨Z1548,(R (R Z6756 u10 10) u74 74),Z1548,Z1548⟩,⟨(R u56 Z2754 56),(R (R Z7262 u10 10) u74 74),(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3727⟩,⟨⟨(R Z1011 u18 18),Z6058,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1854,(R (R Z6884 u10 10) u74 74),Z1854,Z1854⟩,⟨(R u121 Z2945 121),Z7460,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R (R Z4774 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z182,(R (R Z4895 u8 8) u72 72),Z182,Z182⟩,⟨(R u56 Z1219 56),(R Z6294 u18 18),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2385,(R (R (R Z7039 u10 10) u18 18) u74 74),Z2385,Z2385⟩,⟨Z3260,Z7790,Z3260,Z3260⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z5377 u36 36),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1430 91),Z6670,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2582,(R (R Z7179 u10 10) u74 74),Z2582,Z2582⟩,Z3470⟩,⟨⟨Z809,(R Z5774 u36 36),Z809,Z809⟩,⟨(R u91 Z1586 91),Z6787,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u56 Z2811 56),(R (R Z7285 u10 10) u74 74),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3776⟩,⟨⟨Z1033,(R (R Z6103 u10 10) u74 74),Z1033,Z1033⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z6909 u10 10) u74 74),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u121 Z2980 121),(R Z7506 u18 18),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5018 u36 36),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6370 u18 18),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2436 44),Z7073,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u56 Z3278 56),Z7815,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z701,Z5443,Z701,Z701⟩,⟨Z1507,Z6715,Z1507,Z1507⟩,⟨Z2644,(R (R Z7200 u10 10) u74 74),Z2644,Z2644⟩,Z3579⟩,⟨⟨(R Z878 u85 85),Z5890,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1635,Z6824,Z1635,Z1635⟩,⟨(R u56 Z2869 56),Z7366,(R u56 Z2869 56),(R u56 Z2869 56)⟩,Z3873⟩,⟨⟨(R u21 Z1099 21),(R (R Z6170 u10 10) u74 74),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6942,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z3100,(R Z7554 u18 18),Z3100,Z3100⟩,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4849 u8 8) u36 36) u72 72),Z35,Z35⟩,⟨(R Z1146 u85 85),(R (R Z6211 u10 10) u74 74),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2242 44),Z7001,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3184,Z7674,Z3184,Z3184⟩⟩,⟨⟨(R u91 Z546 91),(R Z5117 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z6528,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2464,Z7115,Z2464,Z2464⟩,Z3317⟩,⟨⟨Z753,(R Z5545 u36 36),Z753,Z753⟩,⟨Z1529,Z6742,Z1529,Z1529⟩,⟨Z2689,(R (R Z7237 u10 10) u74 74),Z2689,Z2689⟩,Z3663⟩,⟨⟨(R u27 Z945 27),Z6014,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z6870,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2933 121),Z7428,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4869 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u85 85),(R Z6237 u18 18),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2353 u38 38),Z7026,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3209,Z7772,Z3209,Z3209⟩⟩,⟨⟨(R Z616 u108 108),Z5261,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1402 27),Z6620,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2516 121),Z7161,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3380⟩,⟨⟨Z781,Z5736,Z781,Z781⟩,⟨Z1552,(R (R Z6761 u10 10) u74 74),Z1552,Z1552⟩,⟨Z2771,(R (R Z7267 u10 10) u74 74),Z2771,Z2771⟩,Z3743⟩,⟨⟨Z1018,Z6072,Z1018,Z1018⟩,⟨(R Z1867 u98 98),Z6893,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u57 Z2950 57),Z7474,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4903 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1248 u72 72),Z6317,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2392,(R (R Z7045 u10 10) u74 74),Z2392,Z2392⟩,⟨Z3265,Z7796,Z3265,Z3265⟩⟩,⟨⟨Z673,Z5387,Z673,Z673⟩,⟨Z1470,Z6690,Z1470,Z1470⟩,⟨(R Z2591 u98 98),(R (R Z7185 u10 10) u74 74),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3510⟩,⟨⟨Z816,Z5790,Z816,Z816⟩,⟨(R u91 Z1596 91),Z6791,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u103 Z2849 103),(R (R Z7290 u10 10) u74 74),(R u103 Z2849 103),(R u103 Z2849 103)⟩,Z3823⟩,⟨⟨Z1038,Z6126,Z1038,Z1038⟩,⟨Z2011,(R (R Z6914 u10 10) u74 74),Z2011,Z2011⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7531 u18 18),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z5026,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1344,(R Z6393 u18 18),Z1344,Z1344⟩,⟨(R u44 Z2440 44),Z7080,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u56 Z3284 56),Z7836,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z711,Z5462,Z711,Z711⟩,⟨Z1511,Z6720,Z1511,Z1511⟩,⟨(R u56 Z2648 56),(R (R (R Z7206 u10 10) u18 18) u74 74),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3613⟩,⟨⟨Z918,Z5930,Z918,Z918⟩,⟨Z1642,Z6830,Z1642,Z1642⟩,⟨(R u56 Z2873 56),Z7373,(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3879⟩,⟨⟨Z1109,(R (R (R Z6177 u10 10) u18 18) u74 74),Z1109,Z1109⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z6947 u18 18),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z3106 57),(R Z7559 u18 18),(R u57 Z3106 57),(R u57 Z3106 57)⟩,(R (R Z4823 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4833 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1134,(R (R Z6188 u10 10) u74 74),Z1134,Z1134⟩,⟨(R Z2221 u108 108),(R Z6957 u18 18),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z3138 121),Z7652,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u103 Z345 103),Z5081,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1357 u74 74),Z6460,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2445,(R Z7087 u18 18),Z2445,Z2445⟩,⟨Z3296,Z7842,Z3296,Z3296⟩⟩,⟨⟨(R Z719 u74 74),(R Z5467 u36 36),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1516,Z6727,Z1516,Z1516⟩,⟨(R u56 Z2658 56),(R (R (R Z7212 u10 10) u18 18) u74 74),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3633⟩,⟨⟨Z925,(R (R Z5962 u10 10) u74 74),Z925,Z925⟩,⟨Z1649,Z6850,Z1649,Z1649⟩,⟨(R u56 Z2878 56),Z7390,(R u56 Z2878 56),(R u56 Z2878 56)⟩,(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4856 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1160 21),(R (R Z6220 u10 10) u74 74),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z2285 37),Z7008,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3195,Z7680,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z557 91),(R Z5150 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z6580,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2476,Z7137,Z2476,Z2476⟩,Z3341⟩,⟨⟨Z761,Z5607,Z761,Z761⟩,⟨Z1537,Z6747,Z1537,Z1537⟩,⟨Z2697,(R (R Z7244 u10 10) u74 74),Z2697,Z2697⟩,Z3689⟩,⟨⟨(R u91 Z979 91),(R (R Z6034 u10 10) u74 74),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z6875,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨(R u121 Z2938 121),Z7440,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z4882 u8 8) u72 72),Z139,Z139⟩,⟨Z1202,Z6276,Z1202,Z1202⟩,⟨(R (R Z2376 u102 102) u109 109),Z7031,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3234,Z7783,Z3234,Z3234⟩⟩,⟨⟨(R Z640 u5 5),Z5322,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1423 91),Z6628,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u34 Z2553 34),Z7168,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3390⟩,⟨⟨(R Z798 u8 8),(R Z5756 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1565 27),Z6771,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R Z7278 u10 10) u74 74),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,Z3750⟩,⟨⟨Z1026,Z6086,Z1026,Z1026⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6900,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R u121 Z2973 121),Z7484,(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z4968,Z247,Z247⟩,⟨(R (R Z1253 u72 72) u120 120),Z6338,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2406 u39 39),(R (R Z7051 u10 10) u74 74),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3271,Z7808,Z3271,Z3271⟩⟩,⟨⟨Z681,Z5403,Z681,Z681⟩,⟨Z1500,Z6700,Z1500,Z1500⟩,⟨Z2616,(R (R Z7191 u10 10) u74 74),Z2616,Z2616⟩,Z3525⟩,⟨⟨Z826,Z5820,Z826,Z826⟩,⟨Z1620,(R Z6800 u18 18),Z1620,Z1620⟩,⟨(R u56 Z2862 56),(R Z7315 u18 18),(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3841⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6145,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z2086 u33 33),Z6927,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7540 u18 18),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R (R Z4808 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1138,(R (R Z6198 u10 10) u74 74),Z1138,Z1138⟩,⟨(R u44 Z2227 44),Z6976,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3173,Z7657,Z3173,Z3173⟩⟩,⟨⟨(R u65 Z447 65),Z5090,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1367 27),Z6500,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2449,(R Z7092 u18 18),Z2449,Z2449⟩,⟨Z3303,Z7846,Z3303,Z3303⟩⟩,⟨⟨Z724,Z5474,Z724,Z724⟩,⟨Z1520,(R (R Z6731 u10 10) u74 74),Z1520,Z1520⟩,⟨Z2676,(R (R Z7229 u10 10) u74 74),Z2676,Z2676⟩,Z3641⟩,⟨⟨Z930,(R Z5974 u18 18),Z930,Z930⟩,⟨Z1653,Z6857,Z1653,Z1653⟩,⟨(R u57 Z2920 57),(R Z7405 u18 18),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1173,(R (R Z6224 u10 10) u74 74),Z1173,Z1173⟩,⟨Z2329,Z7013,Z2329,Z2329⟩,⟨Z3200,Z7703,Z3200,Z3200⟩⟩,⟨⟨(R u44 Z583 44),Z5158,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1391 91),Z6590,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2483 u108 108),Z7146,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3355⟩,⟨⟨Z772,Z5661,Z772,Z772⟩,⟨Z1542,(R (R Z6752 u10 10) u74 74),Z1542,Z1542⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7257 u10 10) u74 74),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3696⟩,⟨⟨Z989,Z6041,Z989,Z989⟩,⟨(R u103 Z1808 103),Z6880,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u121 Z2942 121),Z7457,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4888 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u56 Z1210 56),Z6288,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2380 u102 102) u109 109),Z7036,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3246,Z7787,Z3246,Z3246⟩⟩,⟨⟨Z645,(R Z5373 u36 36),Z645,Z645⟩,⟨(R u91 Z1427 91),Z6666,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2571,(R (R (R Z7174 u10 10) u18 18) u74 74),Z2571,Z2571⟩,Z3447⟩,⟨⟨(R Z803 u8 8),(R Z5763 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1580 91),(R Z6779 u18 18),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u56 Z2807 56),(R (R Z7282 u10 10) u74 74),(R u56 Z2807 56),(R u56 Z2807 56)⟩,Z3756⟩,⟨⟨Z1030,Z6098,Z1030,Z1030⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z6905 u10 10) u74 74),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u121 Z2977 121),Z7488,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z5012 u36 36),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6357 u18 18),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u103 Z2425 103),(R Z7068 u18 18),(R u103 Z2425 103),(R u103 Z2425 103)⟩,⟨(R u56 Z3275 56),Z7812,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z691,Z5432,Z691,Z691⟩,⟨Z1504,Z6712,Z1504,Z1504⟩,⟨Z2627,(R (R Z7197 u10 10) u74 74),Z2627,Z2627⟩,Z3566⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5854,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1628,(R Z6805 u18 18),Z1628,Z1628⟩,⟨(R u56 Z2866 56),Z7349,(R u56 Z2866 56),(R u56 Z2866 56)⟩,Z3861⟩,⟨⟨Z1095,Z6158,Z1095,Z1095⟩,⟨Z2117,Z6935,Z2117,Z2117⟩,⟨Z3089,(R Z7544 u18 18),Z3089,Z3089⟩,(R (R Z4813 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4846 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1142 u85 85),(R (R Z6204 u10 10) u74 74),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2235 44),Z6986,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3180,Z7663,Z3180,Z3180⟩⟩,⟨⟨(R u27 Z522 27),Z5100,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),Z6524,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2454 44),Z7110,(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R Z3314 u120 120)⟩,⟨⟨Z739,Z5534,Z739,Z739⟩,⟨Z1525,Z6736,Z1525,Z1525⟩,⟨Z2683,(R (R Z7234 u10 10) u74 74),Z2683,Z2683⟩,Z3647⟩,⟨⟨Z934,Z5998,Z934,Z934⟩,⟨Z1657,Z6861,Z1657,Z1657⟩,⟨(R u121 Z2930 121),(R Z7410 u18 18),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1183,(R (R Z6230 u10 10) u74 74),Z1183,Z1183⟩,⟨Z2348,Z7023,Z2348,Z2348⟩,⟨Z3206,Z7728,Z3206,Z3206⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5201,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1395 27),Z6614,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2487 u108 108),Z7151,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3375⟩,⟨⟨Z776,(R Z5710 u36 36),Z776,Z776⟩,⟨Z1549,(R (R Z6758 u10 10) u74 74),Z1549,Z1549⟩,⟨(R u56 Z2755 56),(R (R Z7263 u10 10) u74 74),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3729⟩,⟨⟨Z1014,Z6066,Z1014,Z1014⟩,⟨Z1863,Z6886,Z1863,Z1863⟩,⟨Z2946,Z7463,Z2946,Z2946⟩,(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,(R (R Z4896 u8 8) u72 72),Z183,Z183⟩,⟨Z1229,Z6313,Z1229,Z1229⟩,⟨Z2386,(R (R Z7041 u10 10) u74 74),Z2386,Z2386⟩,⟨Z3262,Z7792,Z3262,Z3262⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5379 u36 36),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1446,Z6673,Z1446,Z1446⟩,⟨Z2585,(R (R Z7180 u10 10) u74 74),Z2585,Z2585⟩,Z3472⟩,⟨⟨Z810,(R Z5776 u36 36),Z810,Z810⟩,⟨(R u91 Z1590 91),Z6788,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 Z2813 56),(R (R Z7287 u10 10) u74 74),(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3784⟩,⟨⟨Z1034,Z6109,Z1034,Z1034⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z6911 u10 10) u74 74),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z2981 121),(R Z7507 u18 18),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5021,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6372 u18 18),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2437,Z7074,Z2437,Z2437⟩,⟨(R u56 Z3279 56),Z7817,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z705,(R Z5444 u36 36),Z705,Z705⟩,⟨Z1508,Z6716,Z1508,Z1508⟩,⟨Z2645,(R (R Z7201 u10 10) u74 74),Z2645,Z2645⟩,Z3589⟩,⟨⟨Z910,Z5894,Z910,Z910⟩,⟨Z1636,Z6825,Z1636,Z1636⟩,⟨(R u56 Z2870 56),Z7368,(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z3874⟩,⟨⟨(R u21 Z1103 21),(R (R Z6173 u10 10) u74 74),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6943,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R Z3101 u108 108),(R Z7555 u18 18),(R Z3101 u108 108),(R Z3101 u108 108)⟩,(R (R Z4817 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4850 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,(R (R Z6214 u10 10) u74 74),Z1148,Z1148⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7004,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3186,Z7675,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z548 91),Z5127,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),Z6569,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2465,Z7119,Z2465,Z2465⟩,Z3321⟩,⟨⟨Z754,Z5552,Z754,Z754⟩,⟨Z1530,Z6743,Z1530,Z1530⟩,⟨Z2693,(R (R Z7239 u10 10) u74 74),Z2693,Z2693⟩,Z3665⟩,⟨⟨(R u91 Z967 91),Z6016,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6871,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2934 121),Z7429,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4870 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u85 85),(R Z6238 u18 18),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2354 u38 38),Z7027,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3210,Z7773,Z3210,Z3210⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5282,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1403 27),Z6621,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2529 121),Z7162,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3382⟩,⟨⟨Z783,Z5737,Z783,Z783⟩,⟨(R u27 Z1554 27),(R (R Z6762 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2778 u38 38),(R (R Z7268 u10 10) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3745⟩,⟨⟨Z1019,Z6077,Z1019,Z1019⟩,⟨(R (R Z1868 u98 98) u108 108),Z6895,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u57 Z2952 57),Z7475,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4927 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1249 u120 120),Z6318,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2398,(R (R Z7047 u10 10) u74 74),Z2398,Z2398⟩,⟨(R u56 Z3266 56),Z7803,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z674,Z5390,Z674,Z674⟩,⟨Z1483,Z6693,Z1483,Z1483⟩,⟨(R Z2592 u98 98),(R (R Z7186 u10 10) u74 74),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3517⟩,⟨⟨Z819,Z5793,Z819,Z819⟩,⟨(R u91 Z1597 91),Z6792,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2850,(R (R Z7291 u10 10) u74 74),Z2850,Z2850⟩,Z3830⟩,⟨⟨Z1039,Z6133,Z1039,Z1039⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R Z6915 u10 10) u74 74),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7533 u18 18),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z5029,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1351,(R Z6394 u18 18),Z1351,Z1351⟩,⟨(R u44 Z2441 44),Z7081,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3287,Z7837,Z3287,Z3287⟩⟩,⟨⟨Z712,Z5463,Z712,Z712⟩,⟨Z1512,Z6722,Z1512,Z1512⟩,⟨Z2649,(R (R (R Z7207 u10 10) u18 18) u74 74),Z2649,Z2649⟩,Z3614⟩,⟨⟨Z920,Z5938,Z920,Z920⟩,⟨Z1643,Z6833,Z1643,Z1643⟩,⟨(R u56 Z2874 56),Z7375,(R u56 Z2874 56),(R u56 Z2874 56)⟩,Z3880⟩,⟨⟨Z1111,(R (R (R Z6178 u10 10) u18 18) u74 74),Z1111,Z1111⟩,⟨(R u44 Z2175 44),(R Z6950 u18 18),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z3112 57),(R Z7560 u18 18),(R u57 Z3112 57),(R u57 Z3112 57)⟩,(R (R Z4826 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28509 ok28509)
