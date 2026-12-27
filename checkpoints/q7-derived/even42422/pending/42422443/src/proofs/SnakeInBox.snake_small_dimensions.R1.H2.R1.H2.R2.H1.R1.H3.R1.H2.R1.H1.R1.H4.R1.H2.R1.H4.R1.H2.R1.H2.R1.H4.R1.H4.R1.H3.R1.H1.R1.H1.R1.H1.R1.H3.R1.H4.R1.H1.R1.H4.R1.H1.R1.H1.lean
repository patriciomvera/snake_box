import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s33010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 57349) (lf 57349)) (node (lf 16040452263) (lf 1008892088102420508) (lf 16040452263) (lf 16040452263)) (node (lf 1827023) (lf 9150593984532266614870) (lf 1827023) (lf 1827023)) (node (lf 13503516619794991923246) (lf 130857453863016) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13892837521) (lf 3424627) (lf 13892837521) (lf 13892837521)) (node (lf 1466519) (lf 7895918118056491204636) (lf 1466519) (lf 1466519)) (node (lf 14967070875) (lf 17181892736) (lf 14967070875) (lf 14967070875)) (node (lf 16712114389) (lf 9445795942803289505896) (lf 16712114389) (lf 16712114389))) (node (node (lf 981886983952629915) (lf 1008913529384468508) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 95509714830349899919622172) (lf 7084360459103108497438) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345490653) (lf 1044909887320522760) (lf 141302345490653) (lf 141302345490653)) (lf 141304224719085)) (node (node (lf 26940786663433) (lf 1135014320964337722) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620096901296) (lf 1008916279371497518) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 136905372803303) (lf 8781442897289941483546) (lf 136905372803303) (lf 136905372803303)) (lf 141303956250849))) (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 106114751783081) (lf 963865987433283630) (lf 106114751783081) (lf 106114751783081)) (node (lf 8043744303020015894674) (lf 12013633548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762365821102) (lf 8781541988576371720240) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161240211) (lf 3473789) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 8412490002516081475612) (lf 3825541145) (lf 3825541145)) (node (lf 12839492372788973043740) (lf 16576544836) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2023639)) (node (node (lf 12684861581) (lf 878296496611885096) (lf 12684861581) (lf 12684861581)) (node (lf 103915996946589) (lf 9298167911833444024360) (lf 103915996946589) (lf 103915996946589)) (node (lf 59930430971973) (lf 120955675049996) (lf 59930430971973) (lf 59930430971973)) (lf 2089087)) (node (node (lf 15637815465) (lf 126457260564582) (lf 15637815465) (lf 15637815465)) (node (lf 12027736550504384708614) (lf 1144046258828066868) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8855486620552901755048) (lf 108863462883376) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227913))) (node (node (node (lf 1122313) (lf 3211609) (lf 1122313) (lf 1122313)) (node (lf 8855301943827497320616) (lf 1135012668878323776) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1108007568553951382) (lf 11812134960) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011597586608) (lf 1071965570347876420) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 2080579607) (lf 107214867136570) (lf 2080579607) (lf 2080579607)) (node (lf 8254890043) (lf 7822257242551085383708) (lf 8254890043) (lf 8254890043)) (node (lf 53332690034719) (lf 1112519965682810988) (lf 53332690034719) (lf 53332690034719)) (lf 8523833435)) (node (node (lf 999903581552459926) (lf 878307491996762156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341883) (lf 900825490133614636) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 8560136003903971360780) (lf 1892455) (lf 1892455)) (lf 9445881518900173848766)) (node (node (lf 4094042157) (lf 1144031966183538774) (lf 4094042157) (lf 4094042157)) (node (lf 745551) (lf 1144046259230720058) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 140750105870396) (lf 16846282987) (lf 16846282987)) (lf 3408159))) (node (node (node (lf 900812294115631238) (lf 3457383) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12685090997) (lf 139654084034686) (lf 12685090997) (lf 12685090997)) (node (lf 6376104027) (lf 14764703795) (lf 6376104027) (lf 6376104027)) (node (lf 1859763) (lf 1044943972181082182) (lf 1859763) (lf 1859763))) (node (node (lf 10268893321) (lf 878307490654584856) (lf 10268893321) (lf 10268893321)) (node (lf 33539064504349) (lf 1080987066340999196) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699579551) (lf 8707556831907562078216) (lf 140202699579551) (lf 140202699579551)) (lf 68727732019261)) (node (node (lf 125355869667490) (lf 1135014320159031342) (lf 125355869667490) (lf 125355869667490)) (node (lf 35738222010417) (lf 8486511174787770613804) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076870068535266394278) (lf 9445777877827245113356) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141304359002361)) (node (node (lf 12684992653) (lf 1144040762276560998) (lf 12684992653) (lf 12684992653)) (node (lf 1053962173398220994) (lf 1117010368754810966) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104396091565) (lf 14764703824) (lf 139104396091565) (lf 139104396091565)) (lf 3309873)))) (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 26941189365801) (lf 1116978479159509020) (lf 26941189365801) (lf 26941189365801)) (node (lf 22549241934) (lf 1144046261780856928) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735787) (lf 140753461313646) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113261375897744) (lf 3252619) (lf 113261375897744) (lf 113261375897744)) (node (lf 1368215) (lf 900812294920142876) (lf 1368215) (lf 1368215)) (node (lf 1810525) (lf 891811144321777712) (lf 1810525) (lf 1810525)) (lf 16980549813)) (node (node (lf 33537051025421) (lf 1135014318951071772) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187741) (lf 8264916056523206393896) (lf 106115557187741) (lf 106115557187741)) (node (lf 17181712606) (lf 8707854069482969071624) (lf 17181712606) (lf 17181712606)) (lf 141304224653501)) (node (node (lf 10920940896786848227366) (lf 963877535526600768) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1630403) (lf 8264979113515059462196) (lf 1630403) (lf 1630403)) (node (lf 128108608430249) (lf 84667764604954) (lf 128108608430249) (lf 128108608430249)) (lf 9482770506747171700960))) (node (node (node (lf 1543577607) (lf 3195211) (lf 1543577607) (lf 1543577607)) (node (lf 132504104607919) (lf 109963243552820) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241820741) (lf 98415686483980) (lf 6241820741) (lf 6241820741)) (node (lf 141303419363565) (lf 891816085010546748) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12147990675) (lf 3408255) (lf 12147990675) (lf 12147990675)) (node (lf 12416622745) (lf 9371720694350722990108) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928797) (lf 135805256138820) (lf 123709890928797) (lf 123709890928797)) (lf 141303956283625)) (node (node (lf 990895282651873420) (lf 954870334661230632) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697964) (lf 1080959579623637036) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13134604257418583777378) (lf 130851279847436) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 115457138711704186634616894)) (node (node (lf 101716705222793) (lf 139651400097918) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023044231) (lf 8486367067296275890234) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 127555160834096) (lf 1925227) (lf 1925227)) (lf 3244301))) (node (node (node (lf 1188972293469052934) (lf 3195229) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 8855301943827363070096) (lf 16107765904) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6510272597) (lf 557107) (lf 6510272597) (lf 6510272597)) (node (lf 111830139851395718072385586) (lf 129749620490308) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671562903) (lf 117660831580246) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393243) (lf 9297996768450533867548) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364451415) (lf 7305541231908302716936) (lf 69825364451415) (lf 69825364451415)) (lf 16980599019)) (node (node (lf 1859747) (lf 1035935128222482476) (lf 1859747) (lf 1859747)) (node (lf 12953575611) (lf 9371810775139363586092) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118798918) (lf 1044912086343778316) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 70927023841377)) (node (node (lf 7315365933) (lf 131956429316192) (lf 7315365933) (lf 7315365933)) (node (lf 876635) (lf 1080981571198697536) (lf 876635) (lf 876635)) (node (lf 1639378441399517284) (lf 14898937924) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3408169))) (node (node (node (lf 147337511018500) (lf 3195245) (lf 147337511018500) (lf 147337511018500)) (node (lf 16443220149) (lf 8264843990133075312664) (lf 16443220149) (lf 16443220149)) (node (lf 6376087635) (lf 14899634270) (lf 6376087635) (lf 6376087635)) (node (lf 8389599349) (lf 999920069864292432) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738724379) (lf 1008913529116033048) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860061) (lf 8486529180390187106332) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161129118) (lf 108860778528776) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 68727329366109)) (node (node (lf 1368103) (lf 109964250480692) (lf 1368103) (lf 1368103)) (node (lf 11806492703664705601592) (lf 9371954890327439704108) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 10335322138) (lf 1908841) (lf 1908841)) (lf 141304358969585)) (node (node (lf 1062952877965025420) (lf 1135043458626453624) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 129757137707148) (lf 1035953272043389028) (lf 129757137707148) (lf 129757137707148)) (node (lf 130307497500845) (lf 15972810832) (lf 130307497500845) (lf 130307497500845)) (lf 3424565)))) (node (node (node (node (lf 548899) (lf 3178821) (lf 548899) (lf 548899)) (node (lf 1369121227842879528) (lf 810742500590780460) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5839167571) (lf 1135039062794535012) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735759) (lf 96762392510512) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879456905) (lf 3449251) (lf 11879456905) (lf 11879456905)) (node (lf 1515577) (lf 9150341751067296202780) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 103358656905267) (lf 68725718605853) (lf 68725718605853)) (lf 9298276040562678857908)) (node (node (lf 1279072875734867994) (lf 878304192522305566) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 103916399599773) (lf 1080966176425066536) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789603) (lf 9445804897225986129928) (lf 15369789603) (lf 15369789603)) (lf 139104664395965)) (node (node (lf 11879653543) (lf 131954483134528) (lf 11879653543) (lf 11879653543)) (node (lf 1459212463387459588) (lf 1080969475765305396) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136904835899593) (lf 8117459189826991996954) (lf 136904835899593) (lf 136904835899593)) (lf 9482770504547611443392))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 106114751766673) (lf 109963646206010) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 1112519959240359948) (lf 1761367) (lf 1761367)) (node (lf 141303419363505) (lf 1071960072789721148) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295670937) (lf 3309953) (lf 14295670937) (lf 14295670937)) (node (lf 16711688377) (lf 9297942725255005323292) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344076) (lf 135805658841156) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445854497302812360888)) (node (node (lf 10551960982613777399830) (lf 1035935127954047016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298023808193998979228) (lf 1080962878158569516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307766132963) (lf 7305703363693911605260) (lf 130307766132963) (lf 130307766132963)) (lf 141304358887647)) (node (node (lf 8560118009301034123400) (lf 131955624009812) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 9371810782835944980538) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960547) (lf 12617023548) (lf 7449960547) (lf 7449960547)) (lf 3162395))) (node (node (node (lf 92919001325703) (lf 3318163) (lf 92919001325703) (lf 92919001325703)) (node (lf 1482931) (lf 1008923973939626070) (lf 1482931) (lf 1482931)) (node (lf 6510272537) (lf 13288128563) (lf 6510272537) (lf 6510272537)) (node (lf 2007251) (lf 1062970465587003460) (lf 2007251) (lf 2007251))) (node (node (lf 14429642899) (lf 16107307075) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486450842) (lf 1026930676673052700) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105785658228184424664121374) (lf 8559919828922833928200) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 17114816731)) (node (node (lf 12148121763) (lf 1135014320024813612) (lf 12148121763) (lf 12148121763)) (node (lf 12819325103) (lf 1035937877001551916) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777123) (lf 1044912086343876620) (lf 131407277777123) (lf 131407277777123)) (lf 70927023611969)) (node (node (lf 59926672416781) (lf 1035953271707844708) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794253) (lf 9298167925027583557696) (lf 1794253) (lf 1794253)) (node (lf 1639378441399468076) (lf 17180917828) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3162411))) (node (node (node (lf 112711552868493) (lf 3342701) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123072213014) (lf 1117002668952191000) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255135771) (lf 15839158380) (lf 8255135771) (lf 8255135771)) (node (lf 8389566565) (lf 1153043558988234832) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404369013426366930962) (lf 1135014318682636312) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221912093) (lf 1080990364875931676) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690051153) (lf 127552476479496) (lf 53332690051153) (lf 53332690051153)) (lf 114852675792889672658288700)) (node (node (lf 11745435815) (lf 1116999922052169780) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728441) (lf 9298276000423524368428) (lf 141300197728441) (lf 141300197728441)) (node (lf 66527500738601) (lf 122056126218266) (lf 66527500738601) (lf 66527500738601)) (lf 141304358904001)) (node (node (lf 7449485359) (lf 1008889889079164952) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 1117019164847833190) (lf 7449747535) (lf 7449747535)) (node (lf 8855504637150434525356) (lf 129757136912476) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408183)))) (node (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 97318524526761) (lf 1008900884195442732) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698586323) (lf 98415418146824) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452463) (lf 1071953475719954480) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237139) (lf 3219847) (lf 1237139) (lf 1237139)) (node (lf 8120639541) (lf 7084324429206577840156) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556701) (lf 990895278289027123) (lf 68725718556701) (lf 68725718556701)) (lf 974935)) (node (node (lf 14832345243) (lf 1008913529518686238) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472885) (lf 1026930677478359080) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 103363488743436) (lf 1876069) (lf 1876069)) (lf 9445872513900345000124)) (node (node (lf 128104984289447) (lf 116561655914580) (lf 128104984289447) (lf 128104984289447)) (node (lf 56630687948871) (lf 1080987067951611956) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803241) (lf 9445723842328297963546) (lf 136905372803241) (lf 136905372803241)) (lf 3547567))) (node (node (node (lf 1368199) (lf 3260753) (lf 1368199) (lf 1368199)) (node (lf 132504104607913) (lf 109964048859200) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976631495) (lf 84670381850650) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419314353) (lf 108857020432452) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 116560313385106) (lf 107213659177000) (lf 116560313385106) (lf 116560313385106)) (node (lf 9150449853405299277976) (lf 9150395794262824747036) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298154428528259072156) (lf 135805524607056) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 2056315)) (node (node (lf 12819095707) (lf 1144021519011135528) (lf 12819095707) (lf 12819095707)) (node (lf 4362592287) (lf 900822191598682156) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 8707655913298387664908) (lf 15906709733) (lf 15906709733)) (lf 140203773386943)) (node (node (lf 1342130966965370924) (lf 1035945575126450262) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 127556839325832) (lf 9298167921729048674362) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040960235) (lf 122058407919676) (lf 16040960235) (lf 16040960235)) (lf 3326235))) (node (node (node (lf 110512261177481) (lf 3457381) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 1117015862554853472) (lf 1482805) (lf 1482805)) (node (lf 8120868889) (lf 655411) (lf 8120868889) (lf 8120868889)) (node (lf 2056419) (lf 1071978764487606340) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 139651064135806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026797) (lf 8265096193911231774748) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862815) (lf 84671522357256) (lf 140202833862815) (lf 140202833862815)) (lf 9372081034554964132026)) (node (node (lf 15369347241) (lf 1008913530592428078) (lf 15369347241) (lf 15369347241)) (node (lf 17114325167) (lf 9298113870836938735660) (lf 17114325167) (lf 17114325167)) (node (lf 128108608413863) (lf 8781641047976964751372) (lf 128108608413863) (lf 128108608413863)) (lf 70926620958785)) (node (node (lf 15906250925) (lf 1144039662764933220) (lf 15906250925) (lf 15906250925)) (node (lf 1925327) (lf 1144046259633373248) (lf 1925327) (lf 1925327)) (node (lf 139104396091621) (lf 127556637229126) (lf 139104396091621) (lf 139104396091621)) (lf 3309867))) (node (node (node (lf 112161729937549) (lf 3309935) (lf 112161729937549) (lf 112161729937549)) (node (lf 1515671) (lf 8265105198911463276568) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 15973376110) (lf 16846135515) (lf 16846135515)) (node (lf 7852564533) (lf 8707863122861712195676) (lf 7852564533) (lf 7852564533))) (node (node (lf 120407194837147) (lf 878307490923020316) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570810925) (lf 9372062967922403770396) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321745) (lf 792708305771692040) (lf 6510321745) (lf 6510321745)) (lf 141304224768189)) (node (node (lf 11745419399) (lf 1008913531397734458) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 9297969756748374245422) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132506789404901) (lf 140747824168986) (lf 132506789404901) (lf 132506789404901)) (lf 141304224751809)) (node (node (lf 131403519221927) (lf 837755302262030364) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966972615) (lf 9150548947436481200212) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 129757271130206) (lf 1957999) (lf 1957999)) (lf 3522871))))) (node (node (node (node (node (lf 155653) (lf 3277117) (lf 155653) (lf 155653)) (node (lf 16040583343) (lf 1026906486611935260) (lf 16040583343) (lf 16040583343)) (node (lf 1958095) (lf 9150621006130030886998) (lf 1958095) (lf 1958095)) (node (lf 13503584176538449985582) (lf 140753058660456) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 95668115996806) (lf 3473779) (lf 95668115996806) (lf 95668115996806)) (node (lf 1564839) (lf 8264852999531353325596) (lf 1564839) (lf 1564839)) (node (lf 14698569883) (lf 846775148047990832) (lf 14698569883) (lf 14698569883)) (node (lf 16712114357) (lf 9445804950002544263272) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983818403986) (lf 1035935127148740636) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 95509714816837451367415836) (lf 7084387480700872769566) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140752589668572) (lf 8117459179931387346952) (lf 140752589668572) (lf 140752589668572)) (lf 141304224719069)) (node (node (lf 31339370061833) (lf 1144021520219095098) (lf 31339370061833) (lf 31339370061833)) (node (lf 1597507) (lf 1080987067548958766) (lf 1597507) (lf 1597507)) (node (lf 132506789404873) (lf 846761396904886298) (lf 132506789404873) (lf 132506789404873)) (lf 141303956250817))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 97318524493969) (lf 1008901983707070510) (lf 97318524493969) (lf 97318524493969)) (node (lf 1744981) (lf 9396215820) (lf 1744981) (lf 1744981)) (node (lf 9372026984762097385646) (lf 9445624775231123537968) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10537345171) (lf 3539325) (lf 10537345171) (lf 10537345171)) (node (lf 8120639529) (lf 1080958479038251036) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218715) (lf 135804450734148) (lf 139103322218715) (lf 139103322218715)) (lf 2039929)) (node (node (lf 14832345229) (lf 878304193193394216) (lf 14832345229) (lf 14832345229)) (node (lf 139100905971885) (lf 1135039058768003112) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328477483077) (lf 122055186694156) (lf 64328477483077) (lf 64328477483077)) (lf 70927023726687)) (node (node (lf 12416524425) (lf 16107765955) (lf 12416524425) (lf 12416524425)) (node (lf 113812943986823) (lf 900825491073138746) (lf 113812943986823) (lf 113812943986823)) (node (lf 9150634525732254580904) (lf 11811815472) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326217))) (node (node (node (lf 9740061028098481635332) (lf 3227993) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8855234388183685070992) (lf 1144019868133081152) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108003719927611542) (lf 16577331248) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007733) (lf 120952453726276) (lf 1007733) (lf 1007733))) (node (node (lf 5838675991) (lf 107215269789760) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 8264979100320919928860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 5682227753418909384712) (lf 69825498701911) (lf 69825498701911)) (lf 8523833403)) (node (node (lf 1335331) (lf 109964250415148) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 8265006130714777223212) (lf 4228243487) (lf 4228243487)) (node (lf 61029942616135) (lf 8781496932788888633356) (lf 61029942616135) (lf 61029942616135)) (lf 9408965512754617893054)) (node (node (lf 3288702989) (lf 1026943873429831776) (lf 3288702989) (lf 3288702989)) (node (lf 876623) (lf 963880284305670208) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 13288128580) (lf 1941613) (lf 1941613)) (lf 3440927))) (node (node (node (lf 900812294652502150) (lf 3539303) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1515701) (lf 1135043455203901560) (lf 1515701) (lf 1515701)) (node (lf 6241869907) (lf 14765416540) (lf 6241869907) (lf 6241869907)) (node (lf 1728691) (lf 8191345269503022563398) (lf 1728691) (lf 1728691))) (node (node (lf 12416393353) (lf 109964250251288) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860085) (lf 9150593952646429409308) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699514015) (lf 96766150443016) (lf 140202699514015) (lf 140202699514015)) (lf 70926889492573)) (node (node (lf 125356406538402) (lf 1144021519413788718) (lf 125356406538402) (lf 125356406538402)) (node (lf 70922862567473) (lf 1080987067414741036) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076843046387410583718) (lf 9445795892225754628108) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141304359002353)) (node (node (lf 15906349229) (lf 136355549569144) (lf 15906349229) (lf 15906349229)) (node (lf 15906611405) (lf 1035951073020133472) (lf 15906611405) (lf 15906611405)) (node (lf 132507057627309) (lf 14898937936) (lf 132507057627309) (lf 132507057627309)) (lf 3326257)))) (node (node (node (node (lf 286727) (lf 3440961) (lf 286727) (lf 286727)) (node (lf 35737416622125) (lf 1134992877669023772) (lf 35737416622125) (lf 35737416622125)) (node (lf 184724396580942) (lf 9298276029010826690656) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192090799) (lf 846773491532791856) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 113261375897734) (lf 3375481) (lf 113261375897734) (lf 113261375897734)) (node (lf 2023591) (lf 8412471988117571960860) (lf 2023591) (lf 2023591)) (node (lf 53332555817045) (lf 1112497971423395888) (lf 53332555817045) (lf 53332555817045)) (lf 16443547861)) (node (node (lf 51129237069837) (lf 1144021518205829148) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472891) (lf 6862999535715749363752) (lf 139101174472891) (lf 139101174472891)) (node (lf 17181712604) (lf 8781641045777941495816) (lf 17181712604) (lf 17181712604)) (lf 141304224522429)) (node (node (lf 10920940892388331929608) (lf 1008913531800387648) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1728707) (lf 9150422829054728552500) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 990876586591420442) (lf 136905372803301) (lf 136905372803301)) (lf 9482770506747171700928))) (node (node (node (lf 2617319431) (lf 3244363) (lf 2617319431) (lf 2617319431)) (node (lf 132503030849681) (lf 131953476108340) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832804051) (lf 135799081828364) (lf 14832804051) (lf 14832804051)) (node (lf 132507192107185) (lf 990895278289092668) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295670931) (lf 3441023) (lf 14295670931) (lf 14295670931)) (node (lf 16711622837) (lf 6862972507520915324956) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218701) (lf 129754385449028) (lf 139103322218701) (lf 139103322218701)) (lf 136905641238713)) (node (node (lf 1302559) (lf 963877533915988008) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697948) (lf 6862999537914772619308) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134568226422340206660) (lf 140746884644876) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 115457101795695841518534718)) (node (node (lf 128105521225897) (lf 963886881576763476) (lf 128105521225897) (lf 128105521225897)) (node (lf 7896134315035445444742) (lf 1080969476167958586) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 129754184122416) (lf 7449976939) (lf 7449976939)) (lf 3260685))) (node (node (node (lf 1188972293469052932) (lf 3277149) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 434227) (lf 136352864796792) (lf 434227) (lf 434227)) (node (lf 8120885333) (lf 1466436) (lf 8120885333) (lf 8120885333)) (node (lf 2023669) (lf 140746078945348) (lf 2023669) (lf 2023669))) (node (node (lf 10268893319) (lf 123158389719136) (lf 10268893319) (lf 10268893319)) (node (lf 855787295844221082) (lf 8265006121918684200988) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364451359) (lf 630578719991365640) (lf 69825364451359) (lf 69825364451359)) (lf 16980599003)) (node (node (lf 11611218083) (lf 131952938606636) (lf 11611218083) (lf 11611218083)) (node (lf 12953575599) (lf 954873083708735532) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 1062926485121695756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 70927023841345)) (node (node (lf 7315234829) (lf 1117015865977405536) (lf 7315234829) (lf 7315234829)) (node (lf 1486246157188972610) (lf 9371909865326282195008) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1639370194860933164) (lf 15570108484) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3424553))) (node (node (node (lf 147337511141389) (lf 3244397) (lf 147337511141389) (lf 147337511141389)) (node (lf 16443220149) (lf 9150395792063801491480) (lf 16443220149) (lf 16443220149)) (node (lf 8255168603) (lf 15570722920) (lf 8255168603) (lf 8255168603)) (node (lf 8121131109) (lf 1044956066809086032) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404224882845128286226) (lf 1035935126880305176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738221977645) (lf 1080989265364287516) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371950412022486253726) (lf 9127460872) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 68726792364093)) (node (node (lf 3154452519) (lf 1008913530995081268) (lf 3154452519) (lf 3154452519)) (node (lf 11806492703664705568816) (lf 1080990365949673516) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 66527500755045) (lf 108861986488346) (lf 66527500755045) (lf 66527500755045)) (lf 141304358969569)) (node (node (lf 1433647) (lf 1144050657881211000) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 131956697792612) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 17180917840) (lf 139104127393965) (lf 139104127393965)) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 1369129474381430828) (lf 837764098355052588) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6107603027) (lf 1135043461646352504) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735727) (lf 990888681219326000) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97316510998665) (lf 3473785) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362543157) (lf 6420241642551826022428) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057749) (lf 103366106054716) (lf 68725987057749) (lf 68725987057749)) (lf 991351)) (node (node (lf 1279072875734867980) (lf 878307491057238046) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 139100906021037) (lf 8265006128515753967656) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772475619) (lf 84671790792716) (lf 15772475619) (lf 15772475619)) (lf 139104127525053)) (node (node (lf 11342766217) (lf 1116999922857476160) (lf 11342766217) (lf 11342766217)) (node (lf 1459221259480481796) (lf 9150449850652492824628) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835899561) (lf 1044919782925271066) (lf 136904835899561) (lf 136904835899561)) (lf 9482761497348356702400))) (node (node (node (lf 11208302727) (lf 3178833) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607917) (lf 1008908580776837178) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839151175) (lf 12013748250) (lf 5839151175) (lf 5839151175)) (node (lf 141303419347177) (lf 1153024867290349628) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295670941) (lf 107212585435160) (lf 14295670941) (lf 14295670941)) (node (lf 12416524441) (lf 6862999529118679597084) (lf 12416524441) (lf 12416524441)) (node (lf 8265136760400524181660) (lf 1112510067527876678) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1153058410315284664)) (node (node (lf 1288081174635470870) (lf 131954482937896) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1564735) (lf 9150395803058917769260) (lf 1564735) (lf 1564735)) (node (lf 15638241507) (lf 792710505600253964) (lf 15638241507) (lf 15638241507)) (lf 141304358887615)) (node (node (lf 3959808045) (lf 1117009268907638868) (lf 3959808045) (lf 3959808045)) (node (lf 15570903238) (lf 1008916280176803898) (lf 15570903238) (lf 15570903238)) (node (lf 8255299691) (lf 108864268189756) (lf 8255299691) (lf 8255299691)) (lf 3195163))) (node (node (node (lf 110511187370119) (lf 3514795) (lf 110511187370119) (lf 110511187370119)) (node (lf 1532083) (lf 1026943870007279712) (lf 1532083) (lf 1532083)) (node (lf 8120885273) (lf 13289021510) (lf 8120885273) (lf 8120885273)) (node (lf 2007219) (lf 1071977664975962180) (lf 2007219) (lf 2007219))) (node (node (lf 10671546503) (lf 16107724944) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998078618) (lf 1035937875927810076) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424395685918) (lf 8707493781512778776584) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 17114816699)) (node (node (lf 15369347235) (lf 1144021519279570988) (lf 15369347235) (lf 15369347235)) (node (lf 12819325087) (lf 131954818514988) (lf 12819325087) (lf 12819325087)) (node (lf 128108608643271) (lf 1062926485121794060) (lf 128108608643271) (lf 128108608643271)) (lf 70926889590881)) (node (node (lf 59927477723149) (lf 131956697751652) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925325) (lf 9371954901322555981888) (lf 1925325) (lf 1925325)) (node (lf 139104396091627) (lf 13288210502) (lf 139104396091627) (lf 139104396091627)) (lf 3195179))) (node (node (node (lf 112711552966797) (lf 3162479) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515699) (lf 7896161310237346398232) (lf 1515699) (lf 1515699)) (node (lf 104576584825608357357961242) (lf 15838666860) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566549) (lf 1071984262045827152) (lf 8389566549) (lf 8389566549))) (node (node (lf 10404369013426501148690) (lf 1144021517937393688) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723839311917) (lf 9150620974244193681436) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510338129) (lf 129751499767816) (lf 6510338129) (lf 6510338129)) (lf 114852565098911132447113276)) (node (node (lf 15503532199) (lf 1135014320561684532) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728433) (lf 9372062976718496792620) (lf 141300197728433) (lf 141300197728433)) (node (lf 1621361843598311524) (lf 127553684439066) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 141304358772929)) (node (node (lf 7449600047) (lf 756690508969213980) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 1135033563357347942) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368015970476) (lf 130856648556636) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3424567)))) (node (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 106114751783085) (lf 131952939237420) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698602707) (lf 1153019920025387016) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762366017742) (lf 8117459201921619902512) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269907) (lf 3375485) (lf 1269907) (lf 1269907)) (node (lf 4362543145) (lf 900814493943431196) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861204) (lf 1112519962461585468) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2040055)) (node (node (lf 103914386186381) (lf 1116999920575774750) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557073053) (lf 1035937876733116456) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930430972003) (lf 9395798028) (lf 59930430972003) (lf 59930430972003)) (lf 9445872513899808129212)) (node (node (lf 128104447402121) (lf 117661167542358) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736550504854511682) (lf 9298167918430513791028) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789159081) (lf 9445804907121590779930) (lf 132506789159081) (lf 132506789159081)) (lf 3383707))) (node (node (node (lf 1630343) (lf 3293521) (lf 1630343) (lf 1630343)) (node (lf 132503030800529) (lf 1008911879311720512) (lf 132503030800529) (lf 132503030800529)) (node (lf 118211661586583) (lf 135800021450778) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587504) (lf 990900775847247940) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 116560313417874) (lf 107213927612460) (lf 116560313417874) (lf 116560313417874)) (node (lf 1531963) (lf 9297969746852769595420) (lf 1531963) (lf 1531963)) (node (lf 9298167940976408625308) (lf 135805658841168) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8523849851)) (node (node (lf 14966579355) (lf 878297596391964716) (lf 14966579355) (lf 14966579355)) (node (lf 8523358271) (lf 8264979109117012951084) (lf 8523358271) (lf 8523358271)) (node (lf 16443580645) (lf 8781442889593360089100) (lf 16443580645) (lf 16443580645)) (lf 9445881521099734106334)) (node (node (lf 1342130966965354530) (lf 131955758227542) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 127556839325832) (lf 1080989267377553466) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906726115) (lf 127555966140476) (lf 15906726115) (lf 15906726115)) (lf 3375389))) (node (node (node (lf 110512261243017) (lf 3539301) (lf 110512261243017) (lf 110512261243017)) (node (lf 11363716799950966136882) (lf 131956831551590) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967193) (lf 1466448) (lf 8120967193) (lf 8120967193)) (node (lf 2056403) (lf 1153043558988234820) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 878287699444989976) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 9298113862040845713436) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699612375) (lf 7305604282303086018568) (lf 140202699612375) (lf 140202699612375)) (lf 2072701)) (node (node (lf 15369412777) (lf 1035935128356700206) (lf 15369412777) (lf 15369412777)) (node (lf 17114325151) (lf 8265105209906579554348) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526599) (lf 9445723834631716569100) (lf 131407143526599) (lf 131407143526599)) (lf 14167680482238421467200)) (node (node (lf 103915728511117) (lf 131956831969382) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794243) (lf 9298276011418640646208) (lf 1794243) (lf 1794243)) (node (lf 132507057823949) (lf 129755660517446) (lf 132507057823949) (lf 132507057823949)) (lf 3326251))) (node (node (node (lf 112161730035853) (lf 3482023) (lf 112161730035853) (lf 112161730035853)) (node (lf 2023609) (lf 9150548914451132366872) (lf 2023609) (lf 2023609)) (node (lf 14832853147) (lf 15972884590) (lf 14832853147) (lf 14832853147)) (node (lf 7852433461) (lf 8781650099156684619868) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008776339) (lf 109964250284060) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570810909) (lf 7895981169550786134046) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838173) (lf 7305757404690416893960) (lf 8657838173) (lf 8657838173)) (lf 139105067180253)) (node (node (lf 15503581351) (lf 1035935129162006586) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231151800) (lf 7084387489496965791790) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835916005) (lf 792718201376342042) (lf 136904835916005) (lf 136904835916005)) (lf 141304224686305)) (node (node (lf 12819243183) (lf 864776900026302492) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 9150593983432754987092) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291503) (lf 130856782774366) (lf 69826438291503) (lf 69826438291503)) (lf 3359035))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 1071961176731410598) (lf 1035913685866692636) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184724396580942) (lf 1117024664016584800) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538181550126) (lf 130857722298476) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 113260302041222) (lf 3506547) (lf 113260302041222) (lf 113260302041222)) (node (lf 1564823) (lf 9371657643955939688476) (lf 1564823) (lf 1564823)) (node (lf 16846119067) (lf 98418102403120) (lf 16846119067) (lf 16846119067)) (lf 16980549861)) (node (node (lf 981886983952621714) (lf 131954482839580) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557187765) (lf 9150449838557864919070) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101313244) (lf 8191246156226359771144) (lf 15101313244) (lf 15101313244)) (lf 141304224719037)) (node (node (lf 57727649128457) (lf 109964250579008) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 1144046258425413678) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 8117414153830718210074) (lf 132506789404841) (lf 132506789404841)) (lf 141303956119745))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 132503030849705) (lf 837768496401563700) (lf 132503030849705) (lf 132503030849705)) (node (lf 5704933445) (lf 16577036300) (lf 5704933445) (lf 5704933445)) (node (lf 9372022478413690945710) (lf 990888681219424304) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12147957907) (lf 3359103) (lf 12147957907) (lf 12147957907)) (node (lf 8120639513) (lf 9150359765465805717532) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 135804584968260) (lf 139103053766813) (lf 139103053766813)) (lf 8658034793)) (node (node (lf 14832607389) (lf 878307491728326696) (lf 14832607389) (lf 14832607389)) (node (lf 139100905971869) (lf 9298275998224501112872) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328745918533) (lf 127552744914956) (lf 64328745918533) (lf 64328745918533)) (lf 115457138711704186634747998)) (node (node (lf 15637881001) (lf 136352865214584) (lf 15637881001) (lf 15637881001)) (node (lf 127008023060679) (lf 8265006138411358617658) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579047833768) (lf 120958090969136) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178765))) (node (node (node (lf 1188963496369373188) (lf 3440987) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8855301943827497320592) (lf 116561655496788) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568553853078) (lf 12617932860) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 958563) (lf 122052099571780) (lf 958563) (lf 958563))) (node (node (lf 2080563219) (lf 13423370384) (lf 2080563219) (lf 2080563219)) (node (lf 105016045559963) (lf 8412553052910864777244) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 76974940848136) (lf 53332690001951) (lf 53332690001951)) (lf 8255135803)) (node (node (lf 319523) (lf 1008913530458210348) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 9150449846254446313516) (lf 8523341871) (lf 8523341871)) (node (lf 61029808365639) (lf 891789696731480076) (lf 61029808365639) (lf 61029808365639)) (lf 2105473)) (node (node (lf 7315267629) (lf 1035951072684589152) (lf 7315267629) (lf 7315267629)) (node (lf 745539) (lf 1008916280579457088) (lf 745539) (lf 745539)) (node (lf 68726792478821) (lf 655428) (lf 68726792478821) (lf 68726792478821)) (lf 3490079))) (node (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 16443187381) (lf 1144050654458658936) (lf 16443187381) (lf 16443187381)) (node (lf 8255152219) (lf 14764925020) (lf 8255152219) (lf 8255152219)) (node (lf 9224480056518695862450) (lf 8781641079862801956934) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101165338640520) (lf 954870333587488792) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064438813) (lf 9298167905236374257692) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161194702) (lf 103363220307976) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889492541)) (node (node (lf 125356406571170) (lf 878304193998700596) (lf 125356406571170) (lf 125356406571170)) (node (lf 11806208975238779568176) (lf 9150593961442522431532) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9076870068535266164902) (lf 96767358402586) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141304359002337)) (node (node (lf 15906218125) (lf 138554572824700) (lf 15906218125) (lf 15906218125)) (node (lf 14832738445) (lf 131956429357152) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590605) (lf 15570108496) (lf 139104127590605) (lf 139104127590605)) (lf 3375413)))) (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (node (lf 35737416622121) (lf 1008898685172187176) (lf 35737416622121) (lf 35737416622121)) (node (lf 184724396580942) (lf 9372063005305799114848) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735783) (lf 8707709976285125509168) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9731940489) (lf 3408249) (lf 9731940489) (lf 9731940489)) (node (lf 2023575) (lf 8486258964412544385052) (lf 2023575) (lf 2023575)) (node (lf 68725987057755) (lf 990890336124108848) (lf 68725987057755) (lf 68725987057755)) (lf 16443547829)) (node (node (lf 51131384569883) (lf 878296495940796446) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399665309) (lf 1080962877890134056) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040483) (lf 8707863076682223829000) (lf 6913040483) (lf 6913040483)) (lf 139104664527069)) (node (node (lf 10920940896786378440712) (lf 1026927930309902400) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1859779) (lf 9297996781644673400884) (lf 1859779) (lf 1859779)) (node (lf 132506789388489) (lf 999883785980379162) (lf 132506789388489) (lf 132506789388489)) (lf 9482770506747171569856))) (node (node (node (lf 4764803079) (lf 3260747) (lf 4764803079) (lf 4764803079)) (node (lf 106114751766697) (lf 1135006071808557108) (lf 106114751766697) (lf 106114751766697)) (node (lf 16443482325) (lf 98415686582284) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363561) (lf 1044938474622844988) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147990681) (lf 3539327) (lf 12147990681) (lf 12147990681)) (node (lf 12953526441) (lf 900815593455075356) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 135805524607044) (lf 139103322218653) (lf 139103322218653)) (lf 141303956185273)) (node (node (lf 52228882915351) (lf 1008913530189774888) (lf 52228882915351) (lf 52228882915351)) (node (lf 9298023808194401632412) (lf 7084360466799689891884) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134604255219359170628) (lf 6936768482219049484300) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 141304358985967)) (node (node (lf 128104984289417) (lf 1008922877850550356) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486430125394151096454) (lf 9150449853951027707962) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255283307) (lf 130853695766576) (lf 8255283307) (lf 8255283307)) (lf 3293453))) (node (node (node (lf 84122371432583) (lf 3162463) (lf 84122371432583) (lf 84122371432583)) (node (lf 483379) (lf 138551888052348) (lf 483379) (lf 483379)) (node (lf 5839167513) (lf 974916) (lf 5839167513) (lf 5839167513)) (node (lf 2056437) (lf 999920069864292420) (lf 2056437) (lf 2056437))) (node (node (lf 14429659287) (lf 125357412974692) (lf 14429659287) (lf 14429659287)) (node (lf 1126004373065261234) (lf 9298023790048298139676) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364418591) (lf 8117197971152999383048) (lf 69825364418591) (lf 69825364418591)) (lf 16980598971)) (node (node (lf 12148088995) (lf 131954482970668) (lf 12148088995) (lf 12148088995)) (node (lf 12953575583) (lf 963880282963492908) (lf 12953575583) (lf 12953575583)) (node (lf 108203214755541699262988326) (lf 1071933684510654476) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 70927023808609)) (node (node (lf 33538393350157) (lf 1135030264486920288) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695949) (lf 1080987068756918336) (lf 1695949) (lf 1695949)) (node (lf 1639378441399517228) (lf 15838576708) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3457321))) (node (node (node (lf 1206988891270258692) (lf 3260781) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 2007221) (lf 963880281621315608) (lf 2007221) (lf 2007221)) (node (lf 6376087579) (lf 16577790056) (lf 6376087579) (lf 6376087579)) (node (lf 8121131093) (lf 1153042459476590672) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404368998033204142098) (lf 131954482806808) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738221977629) (lf 9150611967044938924060) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 120955406614536) (lf 1843297) (lf 1843297)) (lf 114852675792889672658419804)) (node (node (lf 6912548903) (lf 1035935128759353396) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744829) (lf 1117024660526923820) (lf 141300197744829) (lf 141300197744829)) (node (lf 57731273498665) (lf 10335420442) (lf 57731273498665) (lf 57731273498665)) (lf 141304358969537)) (node (node (lf 3288719399) (lf 1144052856904466556) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 1117018065336205412) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007368016167116) (lf 122060555403356) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 1369129474381430824) (lf 864785696119324716) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6107619411) (lf 12013600776) (lf 6107619411) (lf 6107619411)) (node (lf 140203773485287) (lf 1044931877553078320) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 96766755176584) (lf 3539321) (lf 96766755176584) (lf 96766755176584)) (node (lf 3825639465) (lf 6641602571436743295004) (lf 3825639465) (lf 3825639465)) (node (lf 53332555767837) (lf 103362079522876) (lf 53332555767837) (lf 53332555767837)) (lf 1040503)) (node (node (lf 10537361549) (lf 109964250300446) (lf 10537361549) (lf 10537361549)) (node (lf 106115557138605) (lf 9150449844055423057960) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 9445426597056309575692) (lf 15504007331) (lf 15504007331)) (lf 9445872513900345131228)) (node (node (lf 15637749927) (lf 1135014321366990912) (lf 15637749927) (lf 15637749927)) (node (lf 11953940565910645915652) (lf 9298023803242437673012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108474212521) (lf 8191345245313766752282) (lf 128108474212521) (lf 128108474212521)) (lf 3252619))) (node (node (node (lf 13355786375) (lf 3211601) (lf 13355786375) (lf 13355786375)) (node (lf 132503030833297) (lf 131953878761530) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376054855) (lf 16577151002) (lf 6376054855) (lf 6376054855)) (node (lf 132507057856689) (lf 8707755018878469062716) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 98966516727954) (lf 107212853870620) (lf 98966516727954) (lf 98966516727954)) (node (lf 16711622825) (lf 7084360458003596869660) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344028) (lf 120958292295760) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1121531563521933496)) (node (node (lf 10671579287) (lf 1116999921246863400) (lf 10671579287) (lf 10671579287)) (node (lf 4362592315) (lf 9297969755648862617644) (lf 4362592315) (lf 4362592315)) (node (lf 15906676963) (lf 8117360102938608271372) (lf 15906676963) (lf 15906676963)) (lf 140204578824415)) (node (node (lf 1342104577880981538) (lf 1135023667417153620) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 13490503816) (lf 131954818629690) (lf 13490503816) (lf 13490503816)) (node (lf 909419) (lf 12617121852) (lf 909419) (lf 909419)) (lf 3277083))) (node (node (node (lf 92919001391241) (lf 3375461) (lf 92919001391241) (lf 92919001391241)) (node (lf 1466531) (lf 1035951069262037088) (lf 1466531) (lf 1466531)) (node (lf 8120967253) (lf 13288529990) (lf 8120967253) (lf 8120967253)) (node (lf 2056439) (lf 1153042459476590660) (lf 2056439) (lf 2056439))) (node (node (lf 14429708439) (lf 136352529252472) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 1117002669220626460) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 8781280757807751200776) (lf 140202833862871) (lf 140202833862871)) (lf 16846250171)) (node (node (lf 15369412771) (lf 878307492130979886) (lf 15369412771) (lf 15369412771)) (node (lf 17114325179) (lf 1117002670294368300) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777095) (lf 1152998479011381260) (lf 131407277777095) (lf 131407277777095)) (lf 70926889590849)) (node (node (lf 12685025453) (lf 1117018065000661092) (lf 12685025453) (lf 12685025453)) (node (lf 1695939) (lf 1117024661869101120) (lf 1695939) (lf 1695939)) (node (lf 139104127639781) (lf 120959567364166) (lf 139104127639781) (lf 139104127639781)) (lf 3244331))) (node (node (node (lf 94568470151309) (lf 3211631) (lf 94568470151309) (lf 94568470151309)) (node (lf 1564857) (lf 8265096191712208519192) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 16577822828) (lf 14967087323) (lf 14967087323)) (node (lf 8389566517) (lf 1153051255569743952) (lf 8389566517) (lf 8389566517))) (node (node (lf 87421711769747) (lf 878294296783290396) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311901) (lf 1117024659453181980) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838175) (lf 130851011411976) (lf 8657838175) (lf 8657838175)) (lf 141304224768237)) (node (node (lf 11745419427) (lf 878307492936286266) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695665) (lf 9372080991117006307372) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621353597059760168) (lf 129752707727386) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 141304224751857)) (node (node (lf 11142328850567662002214) (lf 774704907478728732) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449731143) (lf 136355549610104) (lf 7449731143) (lf 7449731143)) (node (lf 9298226494919463764140) (lf 140752253354076) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473719)))) (node (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 97318524526737) (lf 1135001673762045996) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 1153057303420731400) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 8191246178216592326704) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1728659) (lf 3391869) (lf 1728659) (lf 1728659)) (node (lf 4362543129) (lf 7822194192156302082076) (lf 4362543129) (lf 4362543129)) (node (lf 12839366271999406669852) (lf 135802974158916) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2089207)) (node (node (lf 121506572230797) (lf 1135014319085289502) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472877) (lf 131954818482216) (lf 139101174472877) (lf 139101174472877)) (node (lf 57731139264581) (lf 108861046964236) (lf 57731139264581) (lf 57731139264581)) (lf 9335178535360133824700)) (node (node (lf 12416589993) (lf 123158725681248) (lf 12416589993) (lf 12416589993)) (node (lf 12027664488512300269574) (lf 1080989266974900276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835670185) (lf 103365904662576) (lf 136904835670185) (lf 136904835670185)) (lf 3178761))) (node (node (node (lf 13355901063) (lf 3342673) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607889) (lf 131954281414720) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976533143) (lf 11811577904) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153054011731837104) (lf 1044943972181000260) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 116560313417880) (lf 107214061830190) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228358203) (lf 7084387479601361141788) (lf 4228358203) (lf 4228358203)) (node (lf 1826911) (lf 140754065293392) (lf 1826911) (lf 1826911)) (lf 8389615707)) (node (node (lf 14966579351) (lf 878300894926897196) (lf 14966579351) (lf 14966579351)) (node (lf 4228341807) (lf 9150422824656682041388) (lf 4228341807) (lf 4228341807)) (node (lf 16443613413) (lf 846753700323491852) (lf 16443613413) (lf 16443613413)) (lf 9445881521099734106302)) (node (node (lf 1342130966965370914) (lf 1117010368419266646) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 15570903176) (lf 1117024661466447930) (lf 15570903176) (lf 15570903176)) (node (lf 16846266603) (lf 129754989428796) (lf 16846266603) (lf 16846266603)) (lf 3490077))) (node (node (node (lf 756688309946753158) (lf 3359079) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1387172460663054386) (lf 136355549151352) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1549291054145634328) (lf 974928) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056371) (lf 1062977062656868420) (lf 2056371) (lf 2056371))) (node (node (lf 1677910025) (lf 878294296514854936) (lf 1677910025) (lf 1677910025)) (node (lf 68723839311931) (lf 8265105201110486532124) (lf 68723839311931) (lf 68723839311931)) (node (lf 122610245099679) (lf 8117261021547782684680) (lf 122610245099679) (lf 122610245099679)) (lf 70926889607277)) (node (node (lf 15369412781) (lf 131954482987054) (lf 15369412781) (lf 15369412781)) (node (lf 1581121) (lf 9371909854331165917228) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 8560289126291302236172) (lf 131407143297191) (lf 131407143297191)) (lf 14167680482238421270592)) (node (node (lf 130304812916909) (lf 1117019164512288870) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925315) (lf 9372062987713613070400) (lf 1925315) (lf 1925315)) (node (lf 132507057823917) (lf 130855172161606) (lf 132507057823917) (lf 132507057823917)) (lf 3440943))) (node (node (node (lf 10671497351) (lf 3359091) (lf 10671497351) (lf 10671497351)) (node (lf 1564851) (lf 1080987066072563736) (lf 1564851) (lf 1564851)) (node (lf 14967070931) (lf 16577839214) (lf 14967070931) (lf 14967070931)) (node (lf 16980582645) (lf 9445732885811436437596) (lf 16980582645) (lf 16980582645))) (node (node (lf 837756402579759250) (lf 954870333855924252) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570745373) (lf 8264916051025648255006) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010313297) (lf 8117414143935113560072) (lf 70925010313297) (lf 70925010313297)) (lf 139105067180221)) (node (node (lf 8486285992611741450374) (lf 131954483085370) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151792) (lf 9150422825756193669166) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 128108608659657) (lf 8117360110635189665818) (lf 128108608659657) (lf 128108608659657)) (lf 141304224686273)) (node (node (lf 131404458762415) (lf 109961632940060) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695943) (lf 9298167936022699835476) (lf 1695943) (lf 1695943)) (node (lf 13503584176538450182222) (lf 140752387571806) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3391803))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 548869) (lf 548869)) (node (lf 1450033) (lf 131951865495580) (lf 1450033) (lf 1450033)) (node (lf 184724396580942) (lf 1135039062526099552) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192090855) (lf 140753327095916) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 113261375783046) (lf 3539315) (lf 113261375783046) (lf 113261375783046)) (node (lf 2023615) (lf 6346436651858344083484) (lf 2023615) (lf 2023615)) (node (lf 9224371956933029675162) (lf 135801497747504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980549845)) (node (node (lf 1286173) (lf 1116999920441557020) (lf 1286173) (lf 1286173)) (node (lf 106115557187757) (lf 9371810767442782191646) (lf 106115557187757) (lf 106115557187757)) (node (lf 140752589668572) (lf 8707754990291166740488) (lf 140752589668572) (lf 140752589668572)) (lf 141304224653533)) (node (node (lf 10920724719606218145800) (lf 954870336271843392) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 581699) (lf 7084387492795500675124) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 891797393312874522) (lf 136904835915977) (lf 136904835915977)) (lf 141303419248833))) (node (node (node (lf 1105927) (lf 3162443) (lf 1105927) (lf 1105927)) (node (lf 106114751783057) (lf 864790094165835828) (lf 106114751783057) (lf 106114751783057)) (node (lf 51132995625029) (lf 806241099718197260) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107241) (lf 8781650074967428808752) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295441555) (lf 3383707) (lf 14295441555) (lf 14295441555)) (node (lf 12953526453) (lf 9297933718055750565916) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218709) (lf 127555362160708) (lf 139103322218709) (lf 139103322218709)) (lf 113643749955258445950943288)) (node (node (lf 121508719730829) (lf 109964250382376) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905906333) (lf 9372080988917983051816) (lf 139100905906333) (lf 139100905906333)) (node (lf 107598678076773038304280644) (lf 129751768203276) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 115457138711704186634747966)) (node (node (lf 15637749897) (lf 138551888470140) (lf 15637749897) (lf 15637749897)) (node (lf 127007083520135) (lf 8412580091001303466042) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150666052578913616040) (lf 122057602613296) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195149))) (node (node (node (lf 1188972292462395396) (lf 3490139) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8855301943827497287824) (lf 123158725263456) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9076798001593970114710) (lf 16577429564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007715) (lf 127550328799300) (lf 1007715) (lf 1007715))) (node (node (lf 5838725143) (lf 116561319952468) (lf 5838725143) (lf 5838725143)) (node (lf 138001528627387) (lf 9150422815860589019164) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825498701855) (lf 6936606350433440595976) (lf 69825498701855) (lf 69825498701855)) (lf 17114833147)) (node (node (lf 1368227) (lf 1026927928967725100) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 9298023798844391161900) (lf 8523341855) (lf 8523341855)) (node (lf 61029808136231) (lf 76971183210508) (lf 61029808136231) (lf 61029808136231)) (lf 70927023841401)) (node (node (lf 4094009357) (lf 131956428505155) (lf 4094009357) (lf 4094009357)) (node (lf 876611) (lf 1035937878343729216) (lf 876611) (lf 876611)) (node (lf 68726792429613) (lf 14764703812) (lf 68726792429613) (lf 68726792429613)) (lf 3375401))) (node (node (node (lf 147336437276676) (lf 3178861) (lf 147336437276676) (lf 147336437276676)) (node (lf 1548469) (lf 1144052853481914492) (lf 1548469) (lf 1548469)) (node (lf 6241869851) (lf 16577691740) (lf 6241869851) (lf 6241869851)) (node (lf 2007157) (lf 9445804931310846591046) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 963877532842246168) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860077) (lf 9371954881531346681884) (lf 68723570860077) (lf 68723570860077)) (node (lf 8265145767599913156766) (lf 9127362568) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889361469)) (node (node (lf 125356406571176) (lf 878307492533633076) (lf 125356406571176) (lf 125356406571176)) (node (lf 96718788228421268288241712) (lf 9298167914032467279916) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870067985174806694) (lf 103364428267546) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141304359002305)) (node (node (lf 130304812884109) (lf 139654084452478) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480269) (lf 1117015866312949856) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590573) (lf 15838576720) (lf 139104127590573) (lf 139104127590573)) (lf 3391797)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 35737416605737) (lf 131952670801960) (lf 35737416605737) (lf 35737416605737)) (node (lf 22549364817) (lf 9372081019704308629600) (lf 22549364817) (lf 22549364817)) (node (lf 132507192058031) (lf 891809487940780080) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456909) (lf 3424633) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361316282518) (lf 1080956280014962716) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605909) (lf 1044933531652653104) (lf 68725718605909) (lf 68725718605909)) (lf 16443416757)) (node (node (lf 51131384569869) (lf 878297595452440606) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021045) (lf 9297969753449839362088) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 9445795890026731372552) (lf 15504023779) (lf 15504023779)) (lf 139104664527037)) (node (node (lf 10920940896786848227336) (lf 1035935129564659776) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1459221260487139394) (lf 8265006135112823734324) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132506789388457) (lf 1044919782925172762) (lf 132506789388457) (lf 132506789388457)) (lf 9482770506746634698944))) (node (node (node (lf 1122439) (lf 3293515) (lf 1122439) (lf 1122439)) (node (lf 132503030833321) (lf 864793392700719162) (lf 132503030833321) (lf 132503030833321)) (node (lf 134155184283858) (lf 1071955127001006092) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507192074417) (lf 1062952873400762428) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295474329) (lf 3211649) (lf 14295474329) (lf 14295474329)) (node (lf 12953526425) (lf 8412499009715336232988) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 130853897093188) (lf 139103053717661) (lf 139103053717661)) (lf 1153058410315284712)) (node (node (lf 1288063580369010710) (lf 1026927928699289640) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 9298010295745849426076) (lf 8264952087519248678956) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134604257418583777348) (lf 792710504794947596) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 141304358985951)) (node (node (lf 128105521160329) (lf 1035944475614822484) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466157489704943750) (lf 9298023806540972556346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893035) (lf 140749300564016) (lf 893035) (lf 893035)) (lf 3326221))) (node (node (node (lf 92918464454791) (lf 3277151) (lf 92918464454791) (lf 92918464454791)) (node (lf 417827) (lf 1008922874427998292) (lf 417827) (lf 417827)) (node (lf 8120967255) (lf 2023492) (lf 8120967255) (lf 8120967255)) (node (lf 2007267) (lf 1044956066809086020) (lf 2007267) (lf 2007267))) (node (node (lf 10671546515) (lf 126456924602470) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 1008916278163537948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664186958) (lf 8190984947447971807240) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 17114816747)) (node (node (lf 15369314467) (lf 1116999921515298860) (lf 15369314467) (lf 15369314467)) (node (lf 17114341567) (lf 1008916279237279788) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563297027211302) (lf 8707754992490189996044) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 70927023808577)) (node (node (lf 59927477755949) (lf 1144037463741677664) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679555) (lf 9150593972437638709312) (lf 1679555) (lf 1679555)) (node (lf 13429788191944845590572) (lf 15972810820) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522857))) (node (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (node (lf 466983) (lf 1008916277895102488) (lf 466983) (lf 466983)) (node (lf 6107586587) (lf 15838576691) (lf 6107586587) (lf 6107586587)) (node (lf 8121131061) (lf 1044957166320730192) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404369013426501156891) (lf 1116999920173121560) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311925) (lf 9298185919634883772444) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338141) (lf 122054918258696) (lf 6510338141) (lf 6510338141)) (lf 114852675792889672658419772)) (node (node (lf 6912598055) (lf 131954483036212) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171377) (lf 1144046258291195948) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500754985) (lf 120956614574106) (lf 66527500754985) (lf 66527500754985)) (lf 141304358904033)) (node (node (lf 4228259887) (lf 109961364504600) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 131956832010342) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007368016167084) (lf 127558113624156) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 1369129474381414440) (lf 109962706681900) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430150867) (lf 16577003528) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994799) (lf 1062946276330995760) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 6862963500321660567580) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057693) (lf 135802303053884) (lf 68725987057693) (lf 68725987057693)) (lf 974951)) (node (node (lf 12684861595) (lf 963877533244899358) (lf 12684861595) (lf 12684861595)) (node (lf 106115557138589) (lf 9371810772940340330536) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 96766418878476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9445872513900345131196)) (node (node (lf 97318121824393) (lf 1144021520621748288) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 9371810779537410097204) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 8781641055673546145818) (lf 136905372803273) (lf 136905372803273)) (lf 3318163))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (node (lf 106114751733905) (lf 1135009370343440442) (lf 106114751733905) (lf 106114751733905)) (node (lf 52232641470535) (lf 98416626008090) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419347121) (lf 8781641074365243818044) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 116558702772370) (lf 107212988088350) (lf 116558702772370) (lf 116558702772370)) (node (lf 16711622809) (lf 8264952078723155656732) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811278492) (lf 135804450734160) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1153058410315186360)) (node (node (lf 122606218076311) (lf 1135014319756378152) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592303) (lf 7084387488397454164012) (lf 4362592303) (lf 4362592303)) (node (lf 134706081112293) (lf 8560081960708442816524) (lf 134706081112293) (lf 134706081112293)) (lf 140204578824383)) (node (node (lf 1342130966160048162) (lf 1008923977362178134) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 127556839325832) (lf 1080987068354265146) (lf 127556839325832) (lf 127556839325832)) (node (lf 1007723) (lf 120958896275516) (lf 1007723) (lf 1007723)) (lf 3293467))) (node (node (node (lf 110511187435657) (lf 3391845) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466515) (lf 131956428898400) (lf 1466515) (lf 1466515)) (node (lf 6510256153) (lf 16577511494) (lf 6510256153) (lf 6510256153)) (node (lf 2023635) (lf 1044957166320730180) (lf 2023635) (lf 2023635))) (node (node (lf 14429642887) (lf 138551552508028) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 1135017067730141212) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025162911) (lf 9445363544462503018504) (lf 123710025162911) (lf 123710025162911)) (lf 16846119099)) (node (node (lf 12148121769) (lf 109964250431534) (lf 12148121769) (lf 12148121769)) (node (lf 12819226783) (lf 1135017068803883052) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777063) (lf 8560280119092047478796) (lf 131407277777063) (lf 131407277777063)) (lf 70926889394241)) (node (node (lf 11879686285) (lf 1135032463510175844) (lf 11879686285) (lf 11879686285)) (node (lf 1794255) (lf 1135039060378615872) (lf 1794255) (lf 1794255)) (node (lf 139104127639725) (lf 122059079008326) (lf 139104127639725) (lf 139104127639725)) (lf 3260715))) (node (node (node (lf 112160656195725) (lf 3285391) (lf 112160656195725) (lf 112160656195725)) (node (lf 1515687) (lf 9150539907251877609496) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 15972810803) (lf 14832853203) (lf 14832853203)) (node (lf 7852564565) (lf 1153052355081388112) (lf 7852564565) (lf 7852564565))) (node (node (lf 102815008792731) (lf 878300893853155356) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661785629) (lf 9298275991627431346204) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329681) (lf 140746616209416) (lf 70925010329681) (lf 70925010329681)) (lf 141304224768221)) (node (node (lf 15503515811) (lf 109964250529850) (lf 15503515811) (lf 15503515811)) (node (lf 869299194305118384) (lf 6862999539014284247086) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1621361843598311464) (lf 130852219371546) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 141304224751841)) (node (node (lf 11879702695) (lf 810733704497758236) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 8265105231896812109908) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007367613317292) (lf 127558247841886) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3506487)))) (node (node (node (node (lf 106663500726406) (lf 3211591) (lf 106663500726406) (lf 106663500726406)) (node (lf 132503030849709) (lf 109962840899630) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 9395658764) (lf 14698569875) (lf 14698569875)) (node (lf 8855513644349823500462) (lf 8560181059691454447664) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 8264916049926136627228) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861148) (lf 12013142084) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2023655)) (node (node (lf 121508719730843) (lf 1144021518340046878) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472861) (lf 1117002670025932840) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162520133) (lf 9395896332) (lf 59930162520133) (lf 59930162520133)) (lf 9445872510601273245884)) (node (node (lf 11879653513) (lf 125357748936804) (lf 11879653513) (lf 11879653513)) (node (lf 12027736546106338197510) (lf 1117024661063794740) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9150666052579048063144) (lf 11811717168) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211529))) (node (node (node (lf 13356032135) (lf 3178841) (lf 13356032135) (lf 13356032135)) (node (lf 7084346957107568115856) (lf 1116998270368809024) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1108007568553951430) (lf 12013928496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153054011731804336) (lf 1062958370958917700) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1237015) (lf 107214464483380) (lf 1237015) (lf 1237015)) (node (lf 4094124059) (lf 900822190524940316) (lf 4094124059) (lf 4094124059)) (node (lf 69825498701915) (lf 1112519964609069148) (lf 69825498701915) (lf 69825498701915)) (lf 8389615675)) (node (node (lf 14966841503) (lf 878304193461829676) (lf 14966841503) (lf 14966841503)) (node (lf 4228341791) (lf 9297996777246626889772) (lf 4228341791) (lf 4228341791)) (node (lf 1099008067021611234) (lf 8117414146134136815628) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 9445881521099733975230)) (node (node (lf 1417261) (lf 1135024766928781398) (lf 1417261) (lf 1417261)) (node (lf 647235) (lf 1135039059975962682) (lf 647235) (lf 647235)) (node (lf 16040943843) (lf 130854501072956) (lf 16040943843) (lf 16040943843)) (lf 3359007))) (node (node (node (lf 900803498022609030) (lf 3408231) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12685090997) (lf 138554572406908) (lf 12685090997) (lf 12685090997)) (node (lf 1794139) (lf 2023504) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 1071984262045827140) (lf 1859795) (lf 1859795))) (node (node (lf 3825410057) (lf 878296495538143256) (lf 3825410057) (lf 3825410057)) (node (lf 33539064504365) (lf 9371909845535072895004) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612319) (lf 8191047997842755108872) (lf 140202699612319) (lf 140202699612319)) (lf 68727732019293)) (node (node (lf 98967590600866) (lf 1116999921649516590) (lf 98967590600866) (lf 98967590600866)) (node (lf 35738356260913) (lf 8412724198492798189612) (lf 35738356260913) (lf 35738356260913)) (node (lf 9076870068535266394310) (lf 8781650055176219508748) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 14167680481138641207360)) (node (node (lf 130304007577741) (lf 1135033563021803622) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925339) (lf 1008923977697722454) (lf 1925339) (lf 1925339)) (node (lf 139104396091597) (lf 140750776959046) (lf 139104396091597) (lf 139104396091597)) (lf 3211569))) (node (node (node (lf 11745353873) (lf 3391859) (lf 11745353873) (lf 11745353873)) (node (lf 1466535) (lf 9150593950447406153752) (lf 1466535) (lf 1466535)) (node (lf 16846151899) (lf 17181335680) (lf 16846151899) (lf 16846151899)) (node (lf 16712114405) (lf 8781713150650979549278) (lf 16712114405) (lf 16712114405))) (node (node (lf 981871590655615122) (lf 963877533110681628) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 95509714830349899919687724) (lf 9371720695450234617886) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8657838161) (lf 990866690986770440) (lf 8657838161) (lf 8657838161)) (lf 139105067049149)) (node (node (lf 1384489) (lf 1116999922454822970) (lf 1384489) (lf 1384489)) (node (lf 1153027620231119024) (lf 1080969475362652206) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608659625) (lf 8191147086930162090010) (lf 128108608659625) (lf 128108608659625)) (lf 141304224555201)) (node (node (lf 16040468655) (lf 954848892573876252) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1080987070233313366) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538450182190) (lf 129757942218856) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p33010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20d47dd4fbd80423e627ddc4ff081d3ee604d8fb7890203fa7dac7af100a20f42074fb38786376c6d981cf0b993ec601080689f5f085c3f0883a9f330f0c7cc4fad87a20f347d5c6a10d3a13927d4c13f06b2022a7d3c3d3079a15547d2c62f0c3d3e8e0d180628fdb13fc3f68dd09f3b1aac3324f0b8042011a73ecddb1f2e3472734c13b1ad5395678580b68fdb1fb41f68dc28f6b21dc3da4e4d89f237ca3f6ce5507e213b41e883cd1c9a39a427440c581de03c406287ed026539367ce8e4d1caa39f41e0812b027637346b48db10212074c03587a51f43225c3d88f9f857e03ba7cecf8d07ca346a7c6c4f91b8d1c1627c8d208df31be438286649cfb13b472a8e4d07a20f3473e873109d2139409e813f1f361a8401d806509da0f4c1e683e918961c2c7c683ad0c4a0ef403f8201051e0dc43c682b5056e01727c6cc4b0d4200ec1e6855d074a0a3c7c683710f1a1e3c15a82b70c62018c04a4f9b87a60f3431685550c353d4e433886f112e21443d887ad1ea53e667c880689f2f1bac0e9810f0b9a3a8c0354f95879e3e4e12b8255003d3e4675185cc9f1f061458e4f8d810e183c5244f8b89f237b2768c021030a3b42736c6db0b9939561f78dc89c9b0fbc1f18e4d1caa39b427683d307a20f3473e86290e622924274807f0c4139561f184f909fe3952736c3e307de39b472647e190a21f82736c3ed07a60f347368e7d0c521cc430d83a51b8539f61f88dce9ce31cc43c44e4d89f23932736c3f109da0f441e684e51cd31cc46e744fb89f639a427984f91cf939a627d8e6d09de39c227dc4f509fe13ec7344f89835e038c0314f8782da3a1a7c2c85110dd3e0e15980e49f030f641ef84e69eff184430483e09efb03442204f138d3a0d54789473f8d3a1cfa7bdc09b003d3de615a81b08597094c1654f778d0202ea7bac0691ee71ebc402883d081120c641883ca9ee3099c1954f6f870a009420383911edb204c41a4f6b804a3da60348f67880e3d963d7880510791fee15580b485970d4c16546b38d361aca3ddc7fb114e1eec0884edf8d363b7a3d0c8890f411ade34d82b10b2e1ada7b1c69b0d6d3d8644c88689d671a6c7594f5f856e3aca7acc5991eb13d761a7877106fd0b0e12680e705853d6e12682c2914b229c4524f598d360ad43584f57850a0dfa7aacf4700d13d4e033800301d9204e44c88129ea33bac1c94f4f870a3d260128f4900cd3b7e2ce8ede9e9b105c2214f4b870a01a47a4c3911e8f1ebc402881a901b203440788a28fd322443f44f45914e1fea32cc58f0cb116162c28f3c9e870c3c77e4f418216336279fc68901753cf60b985629e7714c43324f118d360ad47884f398d36164c3584f378d363c4279ac3590c3d3b8e156834f04720de23f6c2711dc61f0a3ccc7990fd9096e125825a9e671a74363873a8f9b21ec3e64f3184a61b4c1694f2f8bc21c6a447c891111d3cb634287189e571b1c38b4f298f9a21ec4494f278bce058a792c7e711193c8e11a86408cb31a142ec853f0cb21c52790c2bf1ae13c7e34487189e3b1a2436387189e371e644064f198a1e14fa430c87b10c13c5e34d867f1e2a09dc358487d8d361a0c15586b08f371e6c43e86489e2b143c2b147e7913e1f9a789c6d30e7d1fbe3cd87ef04e11f2e44887ca90bb229c42e4f118cfa1ac2787c65d051d3c3636386649e170c5c05c4e9984a63a62784c2530d3a1b4c3324f0784ce058a74cc6d31d313c1642e88a70f8d3c0e0e585af0b993c06363873c9dff051c0be471f88f603fa38dc71f0c9a1c6a77ec2530d9a0b4277dc6a1019a105c2204bd597aa2bd41768b9e9df31a6c33f8a76962f094c1654b158d363be253cc69b14f10e0634f81770a2a15821bec38104ea0df2589cb1716261d3458a4ef9856a1a0435a4ef7813603fa77ac68b0a7d3bce3b9834f0e7d3bc615981b090cb02bc03b4575903215d43cbc79710c93bbe0f283e700f13bb67648ecb1dd721ac774c88910293b9e14183789dcb0f94091807690830ac435b47dd9026226442041f583ea09c43ee8ee391221fca1d6c38907593b8634d8edf856a1ada26dc6a10c120f8420d84db0da21104142873e9dbb193432d842e9db7075c03c4ed9856629fe06680e494f705cc2b24a77856a1ad253aca7514ee29ec2248a7e9daf0adc35b4a79856e1ad253aca7314f2112c53a4a73889e11545394ed58cfe1aba769c0d509c20d6c220865b0e7d3b4603482110f4e22643ef4ecf810a021c030805f01aa0d5c1598e9a9d9b225c3e84ecb870a148401183928f2b01a43d48795102a0e4a764c5210b953b1e153837a9d8b1eac761c87710953b063cb87d89d7f16e41f04ebd90a2206275dc47d0cc91f4e44c87d29d7312041f04eb7805a011a75ac5b503e206da759c67d0d653ac6157837e9d5f227c43f481d912e2072756c5af0b953aae13887e5114e1fba754c19f00c13a9e3e888970f493a7e1ad86c71d3d3a9644b87b09d4721bc42887ac9d43124c33986f09d3f1a7426c87650e7d3a76051801e9d371a7c0b9828e9d330d541694e9786aa1b4c1674e958806022a749c14f003d3a4615780e49d1f1a7430c8e8d82f6159a745c1730ac106ae0668440833306ac0cc828e98071a5c34c8c0296fb0cd419b8b7c9d1300f41d74e878a1a152a742c14b003d29ae149829d14d5) (ReplayFast.packedGroup 6 0x19947e5838d07c139a637286eb1be90efe1e183bf1d7922be2c681628fc720143f1487f84c6057a436c4170cc921ae147886983462056071805c9007155c356828e8fb3054405a47d19fb217323e2c62d051e1ab43c547b1830a3ada021c7d907da010c6da475d90fe19221b0c14302c1010e3ec83f307da378c3ec83ed0086379a180cfd501e10bfe08a809b017503ce2a0859e818b00540b04043839e03cc3ec83ed07860f046f086eb0b9a219c434886d112e226443b87b10f3e200c4258043025604ec6b6810d1f3d010e3ec83ed07ea37a40798de105fe081c1f583c1018a127c02184ed06020aec15f8d6d0902040427481050e62004c1be871b010a01bc5a340c5820e04347dc8d6c80871f641f683f51bd20d8c6f5873101e6378417f83eb0782128424f842309da13a424083ed1ada0d7c1b083eb1f8633ac0168c5918ba0fcc1e082bf0606031407882590302025c001804301710bfe3ec83ed01e60bfa30ac7871545110e42987c485ff0f0c6f38de11f2e347a079c6151cd2142473487d90c2a21ac27683ed07d60f0c1e08de71bd6073c37283630b9a219c434886d112e226443b87b10fa21f7c45788030eba1c8440a830105fe110c095813b1ada03cc7eac00d0375110e12c810718be11d4275821303d6022c0098037088602ea40ac47505760afc6b6813b102939a63ec861507e60fb42808de290df00140dd486ba036140443746158fb23f7430a4815823a040230ac3f307da378c1f686151bcd1d6e36d8e688c2b073c23a8fe3040e0df41fa83ed07d60f0c6f58de90dca0d8c2e6886910d621b444c888910ee1f7c45788151006185409d8d6d07da0f941f583bf042607ac7ed8e35020e33ac25984231faa371230ac47507ca3f0c2748ceb0e421d6c351847509d2085c109817f030a07ac6f2808b002e0f847bf861517ae167c3428ffc9fc7406c437c3ed0786379c6f58d1f039e1b942e6886f10a21eb4035810702123f8c6b64fdd8fb20fb46f387d91fba0fcc1f68de307ea0fb41f58c5f1bd23f2409e8fbe9fbb1f6480d87d9039e0f0c7ee85cd201e0fb41f58fc9025604ec68f8d6d02123faa807c3f507da37a27eed00f0db61f647ee901b87da0fcc6f150198a32172a807c7d90db60fcc1f68de307da347c1fa83ed040e0fac6f4900f0c5a0fb46e281cf0786009403487ad10a221bc7648de4a01f1cc48075017804a14843ca5015909220d2809c13b1f71404643488991069403e3c7878905620ddc09f820309d20f7c310500d804a402e7da80688fb31f646d9404b87860efc764852110ce21ac44b88890fa220540db800507250126025800100914026087900788523d3a7a8cec90a423d42801c0c91d213af6764852110de3af41c7500182e20812166c25305991f663ec8dd29fbb0f9423a8e689f830adc1474e35805e023404347d99c6a1f646ed86eb1ba91f661f787d91bad39f60468ee49ccf00bc04680608fb30fc43ec8e350db639f409e8fc107ca0fac7338fdd1bbd3f867e583e09fbb11d42808731096213947a6c6a11e993f4658b86d89f9717042df86649cfb1f6471a86db1cfa3f063728dda9cfb0fac73e8fc91bbd39f61f88e6788ea0f9473385011cd3048c25b47d98fb20f0c73e8dd48faf3f4415f87d70f6a03ba3ecc7d92005353e15383768fb3374c6ed8e350dca1f646a783f108ea0fac7e58d1d1bbe37747348fc10a021cc43d28fdd09c91f668018dd31fc2376c71a86e507a6353c3ec4fd382fe058a7a9c263051d1f661f88fcb1a3a3774734812b00d63d4c3d6900110a21f647e9500583d604ac04550039ba60fbc6eb500187d60f0c6e18ddf1d921cc46ec862d0c413ffe0e285cc9ffb11d47e48f2b09d13fee0c280469ff3006c1f04ff781b602da7fac73909d13fce39886209fe31b341664fef871a1992021c0db00853fb615783769fd70f04433886f112e21443d887ad01da000c0364fd187863f427f4cecd10cd3f9e071828e9fcb07a450d4e359c6a374a7f1c13b0e3d3f867f0813b1ad6042468e4fe19a3a041c08781091baa1c7c6b54fdf90ee200a6a7c1cf039a353a7edc2bf06011ebe40287ae9fab008c1c84fc1821201aa71ace351b653efe398847507ca048c28084b30886139271ac3ef1c6a375a7d9c62d0e5a188271ace351faa377c7df8fb29f431f7c1094f5387823e844334e359c6a3f0409583eb07823ecc6748e6910ce00bc44b87d11fa6021c0468d1d02123d4a7eacfd51fb5212644c88489fb73f0409583c11f6639a46ea8867021a3e827eacfc11fb63f547d983e50e620fac23a850109ca219c7eec8970f621a8423a813d02560f0473482bf01de041c25984438856110a7edce351bb63ef468e4fd587e237727e0cfc11b653f1e35084429f8338d47e083eb1f9601947ea8fc69fb321b4761849e9fab0fc471a8fc107de0fac6ef8ddb1f66375c6ee873110ce21a44358897113222243e88835102a3f542748fd789da103a7eac3eb07de375c1f88ddd0e620f7c2408d6b1fa618843168dd91d96370a7e9c3c303d63f4615f81b89f9f022c7e6c02f01293f2623a87311f913f2e1f783f107d60f0c6ef8dd71bba39f43988dd508ea3f2628084e89c6b07040e28e349f8f34747e18ce89f8b13f42074fc3805e0234042471f81361c7a7e0c3c31bb617347dfc8691132)) (q (ReplayFast.packedGroup 6 0x46404d81028dab0f8408186d50599445e21c8420a22b055400f511388060212888c03700720a3a820c3f5208140de09c9036a21f026c87f8ef69e0b05b47828884a21b3b3c2754f49870e3d22885c01502c543ce1c490f2a21303841475107807e0a3a882c3530599440e2d585caa2030f8c386842d097143fe25c810321fb0d4c42250fb8552039287cd0eb00cd43de0e5889694e70fec53950f587ce079403d50f38b72415a86cc68321b13d262148f48a1e302d434780b6a1df1b3416750ed80d243ae7a38392a1d316f4873c5bb0cc9439621a839ca1c740d433285bd07c1433620186270b7214e486650e18a320e4a86fc5b510514316862900ea1bb3c5430f4ff7872201142118ff6a1b705fc0234fc98b720fec3138fc8a1b30aac35950d780320582861d0c31d5d43362a890cca03f3ec480f8f0aa1ab4074869c1c300d143462418664a18b1e7c80e90c4a19f217c42b8528a19b0f8c2f6901b8e1a1bec81a901b0cc9432e0d08242a1930d4442250c7a186403a862c1c31f6142862dc81d92141430e80f8fb0a183100c7e150bf8346017285ec7010cc942ee1f190b98e0e17b285bc7a500d942d622683a08e870d5436987429e7714dc79d50b38a1e1582858c529215f216441750ad8ec21c62855c3cd07b217c2854c8610fe9429e0f58210a14b40d41f050a3882e1102850c62b0be1427e3da83caa13b16e431385f0a13706140239059072141fe230907ea1330e741c89097903a204284ac81d073d424e31a90918a7217c2847c6870e31423640e879ca117008c7749068a113069c02e50878e621392842c6d7059d420e06780d3003d42062118390a0ff13bc24e4eb987fe3ae283ec6e30b9941ee82c8392a0f30f3403b50778fee219a83ad06f036d41ce824805ca0e3075c03a506f8fb620c22a8c1490aa141b63ae885ea0d70094834c4290721419e0a3801ea0cb119c07750639e36192282fcea508ce417c07650619d4a119c078905f801e1fda820c543073d405e15d81ba9feb00840334ff1804a0e427e4c5550c3d3efe0e88fb09f6707fc0444f8787f60eaa2a8c5330aa2145a7bec40301112ca60f88b289ebf0ff401d808a9d9f1b4c1aa82cc9d0f006405a4a738aaa0eb20cbc19703520a3a458c3fd00760212453c3ff1f7d227e0178ece89b7184426d489d87da410244cc3ed0811225e1c29016912307447de48898b823eca443c3ff1fe9221634b8f869107116c539487b8d2e3a1a2a6c6970a99152634b85488a9f1a5c2a7454b8d2e152a1c8c38507210e561c28394871f0e141c74393870a0e4a353c6930d4d1ca634a87288e4b1a54392472b8d2a1caa393c6950e4d0e6e1c3839a87430e1c1d0439f870e0e7a429c56b17e90976125825c873b0e1c1ce484584a63fc2407c3ff1f911f3e40787ce900b224442247f391221fca3edc8050fb51ee640287b890532264414447390a611ca3dec8530f79216643d88588ebb227c3ae4881913e227242bc89f10ad1ff644f87fc8f7f229c3df485190a222c2421c8891085208644488208fef225c3fb4873912e21ca426c897109919264438648908f2214324484591021922417c8830c9111ce4238472905b211423943cb905a0f2a415c82b079520a641483ca904f20bc1e547f7904e0f2a138c7f704e11fd63fa82708fe71fcc1384f3d8d363d7a35bc7830d6d3ce634f8f3c8b0b1a7c2c24f17883a3df2780c69d1e010ad615a8f388af715ec78b4f158d3e3c52771c7711dc53bce34e8ef29da71a747694ed78d363b5a76ac69b1da9210634d884094ef1a6c53b4a7b8d3e29ea1d7c389075d3a261c48e888e771a7439d4a6b853e29aa169c25305a50b4612982d08e871a743a1473d8d3a1cf2210c38b08411ad634d86b48d631a6c35846af8d361aba3a0c69d0e81158e34f85629d1b1a7c74645678d3e159a2afc69f0abd3a2e34f8e8a8ac31a7c2b045658d3e15921d5c3890755145e1c6851683571a840d5443f8d4210fa223c6a1088d11063508440888b1a84222503b880640ea77cc5931df1300e3498c0290ef108c259484f90ee213a82ec55d02f9416e13180b4a0b3204c3cf505787f60f8281ac479206941560cf805ca0a70f341eb84b2a0a307dc77f504f83ee0a3a43cc85110f1413639186028f4f22643d3904aa09300c4824504b839601a2824c033051d411e2d586029e0b3c140c450459dd6172a821c44d0089410601090408f4720143d150419ee6019a757c02d1e151fc613886491d5e1fc23ebc3c10fad40fe0d2828ea07b07a40b3503b807208040435039855e02d281bc135051d40d623b8664a06700340784795804a1e52818cfcb0c3506be0d7828ea05f347c0848d6ca05b3b043db47f984e2203c3fc47b391321eca815cde1021a35b2814c019017116962d385a50a1e159a813c3b50b4140960d38166a04734646db810b1acd40860c28048a03f1e7c80ec8990f4d406e1c583e0a01f00843d84e339c561b8c7194e9784a63a5a7fec98b132e1d344c9484b909621dc40b4feb88ea12ca7f1c01301092c9e368873e964b1bac2e64b21964a2c843a68b269fbb09d41024fdb805e0172167c25306a60b3a7eccfd9021e04346894fd99a4204246b7493b92422504106893a8fa30f0c1e086eb0fa13f565218a3b0e9a28fa7dcc253059d3e5e0f489409d7b) (ReplayFast.packedGroup 6 0x1c4438186850e1a1a2491284ad0956128c343923517913e0e157837a9d1303347e34bd5850a09d40724bc99b7a37346f38cf3004648e41da83bd0a120e241fc8e891f0615042c183a50aaa38141f88fd7106a20ec409887907220f842d485fd0e4213ac8018bd508961d3c5e44f8387f20e2406d859f1fae20dc3d0920d004e0ebc26b808b07c208ac305863c9d1316247c18ed91d1148e606d84ed247248dc0bf80490f4220dc207523981b63f5c41b87a1241a009c0168ddb07120ff41d583ad07c206ac30384d70c7a08ac04552378b4e2c746ff523580aa48ac05d4ff99ff2040a8cdd19b008948ce6088f2504b948c61cf918d081148be118837ca20b040c88280fea45b02e4915c01902c548a616c8a26a44f05fc02452258e1a1c0c70352238e261c4429f5221824a02f290fc4a70d0e1c5290ec4d906b61d0290dc3e5024e01ea90cc693054a03043f940a7814e007a1ddc05b0b360eea595c44111052a6617882f705ca2e1a54acb2b242e2a5416b8a98a42f2cac16d82e1165948560ec91bea42713cc20352118aaa00ec22083ae96572a5c59582ed166d2cfe9088b47166a0b5c59f5211a4222cdc1718b2ca4230b741778b2aa41f3db4203520d80460112905c02500d1482638584b4a40f14841c9516b8c5246fa87cc53120692f9e01290f897c3034400f4bdf87be0f5c538c69f0d3a1892537c0cf003d29b65368bdf14de113c5384bdf88a611445f34a6d97be29b422d8be0a29713cc84dc3ef08193d2e7b68408982319bc8a54c018f32228a5fdc56f15e12fe60128f4a97771a7c34e861a973b008c84d4a7598222eec1718b9c910729d44418bf908a211345fd4bf997f2115c600488388b2220c2298bf697eb02f405b825122d52c7658e8beb0ae22fd2902c5ab07e21fda269c12b0862134a8c9d1930815480e0e885cc9d8b3b1424e5201906a10228ffc3ef23fb47e48fdc83523e947e623083ef105112ee3d4901d1dd220d41c88407084613b425ac4b507a212ea8fbc357040947d627c840681a7034c064805e859f1b341674f919f2201b2250c6eb094147ce15f88310fb606e2425c39110961272130c0e304c202d28f8c5af037547be016839ca3db13e4214840723d73db41c851e9804a019a83cd0791c69479e2018086a3cb4054205513b87ce44ea8f1c4031c6947860b6856d0319477e0af81610b1621f253bc7410e7609d432686b28bef167453b45ef8bde0f4c2fb4ef38d8e1354779410189020402365c01f1f2605d414746c98d921b2c1f051dd856e0392393c3450e4d476e2b5887aa3b300540b251d783e206e28eac3b1006a29ca3cac3850f29474e1a48fb8a3a319cc24c86f0a39f0c5c1bd51cd80760ff404351cb8d761c9a8e4c2ef04b5471e6e386e31b993c063b183590c263c028e2c74b17db0cec1b44be98c9a194426a8441050a1cfa58fc60d0e812c6e19c8368859f03dc1674b1997d22c7c58d856b16312fa65f685710ade2fa25f6cbf10ada2fb28e1cecb1dda3ba41e191c1906e10228dfc5b90be546f6363873e9e0b1ea480e8ee91e0a0e4a8ddc47507fe0f828dcc62b0806187a8dbc3f1081146d601691b3a08246c68c68898a35f075c03d51ad89fa10128d5c405091b12342e451a9896612ec22f86db0fee219c2e64f8187b23e04272835b0e7906de0a2816f036d3c16016879f103e0114023839f05423c128d3c7cd0fd545068a08ef6a31711d48c551a587be17c28d1c3df096546862809086a33f048c03d519d822a3bda8cdc83d080d421e1ff9086a02f1f4c80e85af039620a4034845f000a405c081486f8fa640742d781cb105201ac03480e910dd466634d859ea1cf17dc2f886c921cd465680e9195232f20d42035195805a1e943d4881d0f420114228839ca3271fdc41951919066101241ec7a3107945f68be839ea31f1c1c258518d904220da86ec5b90c5607fc201903b21ba17c28c5c40109cd46268088898a30f3e148c2c83b0811460e010918191323d94034517f88ce20a28bec56d1d6d3e8e0718fa2a2f7140425b4fe187123f828bcc559051d45de0468076a2eb041c87a4f51870a3d428b9c09320e141a60119068a2e316e43105169837e45a28b7c3d701023bda8b6c1a303263a148b5c099051d45a673684b8a13f427c0785167811e41c28a7c5af10621ee43ed914ea2670714899516587ea437a8b1d04f22c304f4042515f8a1e19928a7d14f01d94576410882a9fef008c7fb515b8b5e20a28accfc306ae38d28abc401027e3f0a7f0c3fb1fc145562d781c5036d454e2d781b6a1fb040c87e80fea2a3069c0b1489f87fa00d41d6889f0755453e00681b6a29b0f9408e8076a2970a643535149851208128a3c4b709661a1c3648664a28b023c76d51438da60d5439e514186a6040a89fc40102763f0a89ec8810ddd44ee049913983be01e27d9c08f1f6544de224839ca26b00bc048904f032e038c7ed47dd81aa11120d7c3910fba11720cdc19b035d416e071905aa26716bc7645131829a02e2897c46d225b0fdc3fb511b805e024488d9054a257026c00f8147051e04e40fd8082a09f02148278086a253050c75a51278402080c1475125885643a2891c00b1d694156017809120a94486045911f827a447609f828ea237021404380e301c2413e1ab904e9d5300bc0488ea8a233))) (q (q (ReplayFast.packedGroup 6 0x10047d4519f87ca467a977c7771e794bb60668f4c8aa316fc2a84f178d423c5a15ac67f05694bae1ec85f2a5d3099c0b352e7849a093c972c5b50375299e27684b694cb146496d4a4394ca290c3aa8a66a5c74b84204527187c649c2970cf6d072542a63d685b521514b7e27b840aa5bb070c5fc52d38e264b4a96dc3931eda46da846c0cd0876423296cc68d0a7d3cd679a861a8e3f046438f52d7805a483296ac3ed166d4b4e23d811f09714b460f38078a59f14e40b052cd856e1aca965c02521a54b2601291eca58f101c8ad8834a0ff10a483f52c5814a007a845d08b0f514b0e2118bf89ea743947a952c1a1b2169a95fc4690f36226c37852bd83a2225a7f7c38b1fdd4aee8a48140a1ff0f94091809b08f643fc8ce52b9804647b295bc1e50be94ad608a901294a327c42298a50a5671a0435752b187e21e9e20487a710694abe76881eb23994ab61c3846107e61fda955c61f0c3a0d6c2e092a989b21cfa953c02d20454a9640e9022a3cb12741f791e4a54740748fd52a18136041294fc4612259188e0178091231d0c4e18990c88c3b188c1ec861c9e4b4a347928c10a53b0f9c03d509f857e16d484f40fd813603f2872c389007e419a811c3f321c93f667ec9022a53719ac2b8929985461a9a94bc26702c94a562cc8162a5271a042fb52918cea096a406c29f0cd20b7435f8369101a1bba947c5991dc14a36337825aa5171de41588eb2a51312b42855287833e0582942c7e904b54a0e35f8f5aa5030d643a0527f8e9649f635d8728a4f70d44169527986a21882819d0d91dc2058a0dacecd1d4a06e40da83c920650e5628c8423072948563159214a4ef14645f342ab8d060aaa7efc34d06f50aae15586b48f570c8c25c430382120afc03683031fbe1eaa93ac8a50f8d49ce1a88b16a4e31c4c2f9482b9dd220aa937c38907163a22936c8cb003d49ae3b08eb2a4d30d5c02f806101a6038c0b8828ea4cf1a0453c502d88ce0afc078902d23ad4996159828ea4c70c6c1be526183c2486a55bcab700d5497e41a8898a4bb097c0d1815ea4b713b42744e2f84220a6c1094d4b9c5e07346a55259823a01ea92bc05f0b36017292ac89921ab435441a52538ab23bfa928c021249f01a480e8835236d1c463888664a49b11f4272524b84be06940af52498aba0a3a923c11500ed49163328fcb071a46ea921c1e100f149061ee8624a47f04e404d86d4a47b078403d51d78b6a475a3dbc02d0f6e22627d2c03b10763e9443c83c90bf948ee01a8060a46b07fc04791cca0c30afc2da9060a44b405424f51e783b604840478074a3a70f7400f51a583fe47328c7c1ff23cd45f625380baa20f352c0e38e2ea11b43c421780b69d6f00541c083ac9c2f00d41d6483d8a1e157a3dbc83d008d0f1e0168eb7211a41021e2c1c11c2d003e1e2800f078e03c415f87b721533b040dd40f1857e0434078509d84ce057a84dc117202542160c9814702bd3fe604c80e101713ee629e85350cc915ce351887d0aee15cc0bf851902cd3e961fe883b106621e442684d1099e04ac218808b075e07ac2a086049f3313c484d4f4b88121fb42074ec587e20fbc72c4bcb87a246925d8c6eb0b563e425d6c16d0a9b14342a64ba9880607fc7d24ba7804620d44198837102620743d0917d07252e861f8840a973312141648ff8972f16bc77645b38b5616cc8584b939e96481a3dac53907ce079484e43cb8b5e072415f83cb104e1ed476080f1001a47c25c5c1c50b5e102c80885ca96f7008c1c84b3d8a1a14842d6906d10f52cee0db887a8ba70f8c1ef85d309712cde016839e966707440344b2f83a23e62583c0d508812c1629c85ee96073b140364b018e1217ba56cc4750a02463a567c03d220d2ade7b288988ca30b043f8440d8192139a170c4ff081904b63869225025a13fc6f3412d8e1a0b8409644f5a0520592170c2e11b99128e02b8094866701bc0f442e1820e048c69391e9203a20d42078de6825b128c91286890e1a1a1c3818711017a2adc259847508f636f4344864d09ea04b41708333171e48bc8e98b2f05ca2e22199c36305e236ac5cc8235165d0b8632682ed05c20bdc1998ba51f722f14142827500ae0392199d22f23a62cea096c6890cfa193409683330ca22e4c1b182f1173e36ac11a8b328ca348bc8e98b3305ca2e2a199c2ed05c20bdc199922f23a62cf2199cbad210a3c4c5828bdd098e37e2096c6890d0a193432887590e9a2b3c12582e105ee0a6456c837d025a2ec48428b0703562f2c2628df8825b1a4c8de8f131e660ccc1ac835b17562e9c5bd8b030bf218345d48df91aea05bc8ed812d21512b6656c8b011e262eac11a8b3696032f6411a8b4895b33e0c8e9823d069e2f02567cacf06fa3e0c11e834f17412b3e5cb91bd1e260d6c5c38b0101ce35d227acacf09ea37e2567c6870cfa19445718ad90356112c56e4ab78e1a373438886870e1a1a2491284a30cfa02f41f283d101b619343338acf012a081c6de923519e6379c69391e917ce1ea43d08049241a00ac27f8ae3156e0a642b88189234e097291acd27021235d477b809b246948e61668102a46b040c09c82cc959f02ec04d8dbd00ae379c6938d7509fe042456744a38d121a1c25684a30179415e7b380669faf0e2482b4bc98a1a1fc2255c03b07fa0eaa251c6510cfa) (ReplayFast.packedGroup 6 0x22645c9883300024252696c5af0a420fb4613802f070a3a5444c88351ec2204c4148ec90b920e3c0e486db091e108c6968d352706099c092834d06a60caa9c9c0e1013203628c3c04b1a4a461c68e51858b56150c30088792309461e1f6918722654e36264839c9fd314842d781c51fd200148225385a36e15042bac83b0ab321e4924449da06e1c7a04bc5ab2089012e2ac80971b56025c1fe8e3503d60e249b2926907623f0c8ac808d070a3b9424e857510d609dc0c9814721ca41cc9ba80a300ea06fc6d48d651b4a3674025938188ce04341e5449d87124d949c6409787fa38d47e1838926ca45640469381093a44fc772938510d6064c0a390e526ea025c6ba8df11c0a40b46de449da7020ff47e1838926ca38d48ac808d005e0e147728df91be20fbc279914b0852118441a8829109216d424e8e05020e40ec03a886922da4e469788140a7030ff471a81eb07124d9493483b11f86456404685751dca21ac13b8193028e439483980a502c614649c8938110314e461c78393000a3fa49c7c4291bdd3fa68998fe922a915d61fe8e351f860e249b28575271b026c87288688aeb023477283fd22b23f0c1c4936524d20ec401783850282035406792f1075e007c0bf916d029a150403a8ff9020e0484211938d0a4215d41c7538d9bde37dc6b98dbb08c20fbc1e5517981aa05022acc5591a2d3e261d88f8922f20eb29c2d38907124d9445891cd207621aa9c1c5af1d9206fc0e48d2d04ce04947fc80bd210a3f9a9b3c4231ea515662ac8d2686a30d44102486b805e04f403f886a90d300bc03f8869206d49262da93668ab3156440c883b249247549c152499a4a1484903838f000a49249c1d1b71a5149263c6938908460e249b283fd005e16bc0e2913310ce3b348aa81bb03d647347af813b2492015c2148d211a260afc9108d188f1b10241f78d228ab30e249b2802f1f0a3b049c293830762069c031938d07fa0eac06683ad0ab20e242d781c51d5a173428c86db0f1a0a3c09f8f5f03d645540a1801f014a058a3c6c275056e0abc10285a71ebe18f426b84e10f194e36017938307624e14760838907fa0eac78b801f0286071475a8d2890ff068c43f538b8032057a910c267244149261d583ad1f4610f49245389827e4e1e1018f5ea6ff0e2409d809b26fe3d7a9c2d1d527053d4e08c871f013602ec09a81391ea54e0e7c291331a494d661fe9358a7033e147564fe3880204ec7f18104a6ff007c0f5937d8286455293acf17003d3ab60e28eaca1ff16ac43c87e11f0a07140f891030b9a180c3008211042638bc93f927523c11eae0f8860285ff0bfc08a83e508f6467c3d590fea6f707841338121065d4de613383288aaf40dc2ab9378a33b026c1e783d1003e46740a39036a4b30f9492c5379a06e01fc77f5377a40a20ca9bac1e1213940fe0ca903ea4b716ac41a88751742180c390925aa6e711ec25c53718aae3bfa9b7c09b022e02d29b6c1e126014dae09184b4a54312049505369a28e0f828fbc8b123ee47329b3c1f10c0149a6017808d1f8649a471a504d8b72413291fc47b247d446623d9118a6cb00bc7c9424583f602241a68244a6c7094412a8164a6c306741318166a1b7009c86d80c4a11b00bc846535f821e37829aed2a10251458601b9160a6b70f441ef85f2a6b31a7c350803b075d174e1f185ef0ba617d29abcdbf021e37ca9aac417085d4d4e1f882e09e8f01b47a38390a153009408482bf215201b266fc46708c2337a9a8c3f107de39ea9a7c3ed07de34129a6c1dd26971c4c2f7534999ee13f4676534787e20fb46ee531b87c61c4c98d9340a68b37cc2788dfa832f065c04891cd03f607dc45883fd071200bc9788fdb1f26038c89a92f903531a7c1d74197835206b404891cd03f607dc45883fd0712188c0178f9325f20ebc34f8381032d4d0e01783b300c14d060ee9270a1c70f8c87152eb879a4baa99fc3f523dd2e9e1f6802d174d4cf631b840103fe16e47f9533b813643f299cc3ef266f11b43fb522784ce13d40b380db244d4cd60b391d9266708ec1128086a25b11842da912ca66318d45825041805a4102997c19d26014cb6200802f0122458a995c25104a60cba994c25704a6040a993c0cf019202d2992c0251ee94c8e2148bf8a643100409d8085043a022a98ec09b022e4c7298fc09b263b099c05d50d1890a434298dc3df096d4c6687592caa62f04ec38f530fa03a4c3a7b6c3911eda103a98ac3ef23d94c4e1e8931187be17d2987c8351f3148fe38f8119247d4c361f892c8a6171b343448f430e3e1c62984c14702c14c1e1de83aca60b00740af53038802022a980c25f02cd4bfe1e683d90be94bf697c83aea5f7142425b52f98d42035414752f7851e051c84e52f58e1246f2979c3cd07b2424a8ccc69f233141362aa91b890e721cc4194a6f87ee41320cbc02f14de065a978c0e11fb54b8601292e11131485e1c98f6d1f314236048808681a303448464303838e0c0a830c10d20c12ec60e98bb0a05b0704816480d8eaa203254cca99242d46b61f891ac9e4b0a6479240f188ce03c2007c011001d2e5e0e28b96a39f0a9c8e751b983fe46e2849c1d921254b461f392d0a51b0a64946527f867649fa5d6c56d175941e60469078a3bb03348ee4fb388063eca442c56d1109411682283929f53)) (q (ReplayFast.packedGroup 6 0x18b473848898b5e100c9308ce5039e0f941c2883510663d8489985cd19e21b6c3728cf71dca048c7648cef2672336438f9119027201fc44482cc9d9311d48bd4e67825603ba717c555075d32060e786eb17fb16ac2e64bf788be288259ec7350db128861f28123097121ae00c80ba90d307c40e0821290cb07840908267107f02ec40ac01902c91f7e01380868f1b1434867854a8337309468b819b1a52012c6628d27070a307c61183f1236e20cc41a8f610fa620ec3f0887910262dec01183930cee147c159c5ab038a07c48eb87f70b9a084c71786030d7e0b7420990632389066e693804b012a17e4201903b183e33146118c21056607ac10185af038a2e5c9d08d250a32205468e803b116215541d780d525f240fc0cd87df106a084c207878d1f760d7427c8d2b1a4218b43569394902b147c2928023070a22641f687b7106a20cc7b08813105220742e68b7b08261af459b865d8eba217c44242b38046308c60f84030bf20e148e680871a3a005444c83ed0f6e20d4419817f03023d84409881d16f60e4c59b91ef0cee146428f88850822058442f8b3d037e1d742e686bd1051066e3e9937d1a59028e092826707220e4c2118519244202ec159922a8097012c62f804b0146310c63a819b05160a1c1468205011a00bc83c8e350106100408a81408337023432b86550c96478c0f581c51fd24e846368519034e46643168ee50e2a3204633850b085e13fc371842917f9028e612804b8096368c02580a3107e20540cd808d005e069c8448e67076221a48a48fdd1dca374c6f084290cba111495285051bc60f3421a84ef10ca2fda434c815034e399c1d8802f011a42240cd8e350106100406484451bd2378c6e9843503e2288240ac19b1bd237940f88fe88337066c40a808d005e21a40709088902b478c0f58fe91bc9066e8f181eb18b63fa46f290c1027a100c8ac808d207600bc147819b102920fe0258d1e84c3449c74a93712239034e19081628147379c025c02f070a012c130808d107e034c6d0939d01b649a405181a710d6369c279914b086a20dc421845d1dca10a46d2486b9b5a0234200913f22ae458471a8d651dca3b244358da4a733119c9025269805e02349ce8c3f0806478c860903b22b249a402d9184a71b114c4dd5345885e02e2069c08d005e0e149ce80d3268e4e6432e8fdd03d6023401791491dca4a941e683d500ee01e474e81bf028616bc9a252a5811a00bc8ac92a5040a045413f919d00ed452614291488cbb07ac046802f0802455c8b09001271a0814842827f037e197428c93a0a7334d1c046802f070a41e471a8107079a0f542008079248606fc77281151d3a050c2d79399268b455483a8ec10fa620ec43a8405268a3e2c25f8602a73307c46fd8d771b7e37cc23083ca81a700bc046939d218203244349399034e00bc046939d23c607ac81d80d30a3207149d0c5af1d5a411443380051d9a45529cfc163003a0f8430b860b0b3d4e668f181eb08060ecc9cc9268a73b017c84483b2a7370d3418d8376a13f11b484f53999fd231aa434c08d0806478c860903b10d24a929cbc46720e94e5639885010f213b26046802f271a08142d78ec89fbb09dc7ee4e1d85de3c92435c467240a219a32ec4011c6a3f0c046916122ae00bc9ca886a81a7100471a8fc3011a45848ab802f10d64e3470e40a387661974733808d005e034c1e683d500ee01e40518e8481a7399c0c9808d22b23f0c71a80d310d2050232ece67011a3b9432e419b811a10048ab916103354e569c6817502c53ca6794818ca71b038c05680a500ee0f3c365519784a2387612a8162991f0fb41f78e1c991b07849c84c8384ae094405c465d805e4e548cb86530cba19847c98c8f191a320c29f871d0a421bac4eb52a5a2b205047e15197811a00bc9ca8f95248520fe130808d009600bc9c68ddb232e37e4279883f01b6422241fc4351dca37c421481af08ba0004952883ea32f0fb4638808d005e0e14200913f22ae458471a8d75033601747728df109f2119c071828f040238148b2919690d302340178869022a3e5403b5395811a10048ab916120bd4e369c6863b011a0ecc5245391824201d29c6c403076602340179269118a3e4a9c1c25104aa194c330853f02c5461e0708099016d09861308d26a1ff0a0c0a0505f8346064c14750198a3234b2764c147210a058c0df901884c3098468b4d37885a1992613c35d0659155e08b810284c33b241f68c2704c210240f58833103a20d441d83ed0ad201041c290fe84c3309c0d38ec904c234a444c88351ec21f4c0e28ead1a6e3ad2130c1a707da00bc2018e9526e2021c204883510663d843e981a70b5e071475685cd0a321b6c69685af1842069c0178019028647c415d82611a3207a415f81671a26098c2ab426182563084133905f04c20cac993834d051d417e0838117024a344c82f8d20a30b01fc4358869272143fe43c87e10fa63d842d79155230a20a400590ff271a180a8c2c5af038a3ab48aa82111c5e002c0a2818d073e1f1c42e8b3aa12b03241474ec98096347269bc519028634b60b1816104ce07a2613d1871a6e012c69883ed1a5a07ac61391851a75309e69b8d31040616bc29083ed184e0e1444c88351ec2204c41485c9071e123c21193831a6934b669b8ec91a5a34ea764c54307da) (q (ReplayFast.packedGroup 6 0x5fc06d8c3c988707841338b6b26ea059c3458149085e14fc620c439075615f41d745bf876a18f401d85bf0aed30f609082671d0e4dd25fbc5ab07ea1fda5e0c5ab07ea20a25b5c267024202f405d80db003201240bf937495e30e4c1c88519226529fe3c3837c90cb10d44cd475b80e6347a051c0a324411c961a7874088d3011402380db02fe48b2051c0a301c90b8601183930a32100c8b080450092009c0bf826184c2098c051903c8337011c022817f01b648b41318261002a34b2039c04b033601cc170846907e236b2234c0730e4a0b84671838508d2369c6d685ab0eb647f46d2475b88120e1441a88331ec2204c99b8b7b1aca108c1f2811d08f645a403d446988d236b46d28409070a20cc9cc886488d3338c23a8dad0b5648047b0881316f6108c73642e18e4a01cc3ad82e108d2369c2d784f307de30fc9ac8023070a47b42038da5106a20cc409933716f64d9c6b248a788461c0e0918a7e88d3323c6d08da70bf2484c2d78c3d1882008c1c2883510661f4c409915b23f22074765839308d211ac6d28b370a4a147c417926110c236740e48b3a8d571bdc381924485c31d6c01184030e4a01cc170803b0aee1aac1df8da48d5716bc9308d9d039216fc7768da88b7f0f941c491bb0b7e00ec7c99359087211d47f0843d2712100c81f853b04c209943558167273e47347af806f09ae451a170c75b0e4a01cc6d083ed05c2369457891fa85c336841f68c4318de0b846d7880f027a229a578c38522b6119c432d2b51ac91d6e0398ce28e4b01cc6d5457787560ebc2aa83bc8a93054400f448f8aba0eba1dfc42909f23db2159c3ef172504b6637889880e704b41df9063056646dc207848f1c9a10241f7840f091e00ec1c48f931f164e2427683c326b20ff401181c5172e411428c807316f620647c285cd0db615242aa83af087a40fc1308fbb09f237d431687310d5a1e222a4c4f91bdd01ce9c4803b07123e4c9ac83fd08464e3c2aa83af087a40fc1308263245a058c0b391dd003202ec0378073010e021426e939e891f103c276840907de0f0c8db83e524c2123c6fd8dbf08ea073c2a48b7b10323e143ad85cc8a930f942118576891f103c20483ef091e20647c28b97007610241f783e5081e13b41c48f9326b23ffc36d8549024610b425b8475206a15446fb45498db64daa247c4ed07fa00ec5bd8423091e15541d783e5024645ec259448f96f6108c76583e51bee048c7f542b3877e04b48318835107620cc40987e110f22fdc2a482b307e241a46f942b38a92008c40983930a3e14945bd83850fa63d847ff915b091e318463282b31be5152601188130726147c292851916f63d842a483ef00460e4c28c84231d9600ec1c48f9326b20ff47ff938f0aaa0ebc43290691bda36dc9c4843d1cd240fc316911c8a93204c5bd85f90846204c76587d31ec20ff401d8397070a07147ff915b08be104c24786bd18c231946f7875d0aaa22a442f83af0a9221946db8e690dca18b452d8b6b00e201bc7eb8a7f15e2170425e937f0e620ba4168872517812fde1df883510262dec211812d1ec2418c5fb8c7307860fc41f790871bf531ce1df8c7302592fde41a881316f6108c7b083fd007616bc5fb83ef219e15541d781231cda45ee23a8a7ea19f204c5bd84231d963d846fb908788ea39b2831d06311321024207804324c213e46ea5063a0c6008c41a8813072614645bd84231ec20e146378dd510ca16bc7ff8043091e20a2637c83510262dec41b87a1106620741f68c6ea0c749848314c73906a204c5bd842317ef0e145fb4c6fa3de113496b488981360502096c3bf025a37c4434cb31106a153e409906886bf0fb48f6412d877e0d7c09691b70a9e38122bbc1230965153e1c483e518e231d4204840f07de13b46fc8475237616fc7dd8e07210e10e40919146825b0e5c9308dbd004620d441d88130fc221e45bd83930cee04b41f881f1249207041088bad0a1a0614867412d804620d4409839316f6108c41b87a110761e5c3f0839724c236f46378c731c0a0704096854f1bfd04b61fe803b07ca31c463a8555075e3b940918a7f08ea10e4510812d1fc1153e01181850a3a01240238217042200a40158337053a1fe4431854f08b215da1afd2611b7a376c0218899005a31bc6398023106a20ec4198837174e204c3f0881d0f422dec1c991ef166e4b5c02386770a1a030c1508181111214a442a87ef06be21a253fcf17017602dc1548a7e9cdb467c51081bf1cd944ce2118864a0c720d44098b7b08460e14831511d84c241b6356859ea0c7010c5fbcf610b5e3ffc41486db17ed3ffe2d78ffe9fd306fc8cf4ec9884648b2444c3ed005a2cdc02381810f190efe60b83be882b105483643bf99e60efc676888919ea3b248db4fdda56a3362764c5ab070a20d4419939916db336408a901323f233ba444cced19e622247c2883b166313e42074889838a16bc8998ead0b9a41f467885190dd633dc672862d03c2099c4328b5302ce2cc49498f2516d921de2788cee877f33cc9308ce5039e0efc67a83f10b56102441a883b1ec21f4c3f085cd23ae0b7443443bf99e6498467281cf07ca22240918409081e3b241f784ed19e233bc1df847510ed3b262018c150812103c1f7804309da33bc1c4803b0aaa46ec1d7843909fe3f2c67b86a90e06) (ReplayFast.packedGroup 6 0x36ae1d8923a991f0094214810f1e8d2ec60878bb088d314ec34481668743009464741b5857e04240da90b681e7108c0128ddf005a3abc022817f089a11a41d090d901e532ce01d83aa9913009425884b70846041c7a347c58d2a1a5c2fe45b384ce4dba130c11908f6443a051c11926e5012e9ac8cb2801300246d5804b03963224020804b00ca025401280690f5a3b0413091cd03d6028c8a9426180961f14644802500d21ea47748bf90852493c8e180410012386c2d984ff1cce098270fc02507263fc428c8ec89c37012c80687c49913012c0e58ea684c300240258c8b1912387c70d8e2104c2388a753c04b004a1f1492788970012338c6d48e671b5a47546d04e678f8a012c597c02523011f160048da28147009403487a90f42028a2ffc06d0a3243aa0cdc0251f622fe43d287a9103a1e8473340a38016050c7854009809600245978065012a00941c28ceb1bce316c62f81d11666225c3ca8bf90f4a1ea46f285190a4a147c2118429084a20743d08ee91bc2028c6da85ff1bd2100c0cd8dd30076473445885770406035481f87c48337100c62f8c5b254e00b46f19161033517fe59987a90f421e9440e87ad10f21f847c2842303a2317462c8c5f18b616ac90186e1105e1d7443088a91cce374c7a991cd1ada07ac897821104262eb493f85fe9ccf4cfc01690429a5b0f341eb840120a63fac25c4b2f80962cbc0e8879500962cbc0e880090a3214846f281a717f21f16025802500ca108c2148de10f8a36d462f8c5b00ca34b40f48143028e059c131849d1ada40bc15f806d1d4e47c2597c0091bcd028e13380a3024a026405d47c584ce04944358d2c85c3070c7b540eda03a20d48a54009809600947338b33203a20d43d487a10f4a3a940e88f9f00ca46047ba8bf9236e103c1e083eb07de2cbc21184ed09261b6c22b82e118fa31e46fd8df31bba11d425a803b1ea6041c6bb80091162462c2748095087a3ea47c44009807631e463e812b027a04fc0768f890012483467a42e18096399c0e88bf9004a2ccc80e8835081e115c27f8f75165e1b6c24984ed08460fbc1f591810f523ba43d087ad0fc23e7c032911d0076475404a85771162473406a81eb06ae084c1ae82e11f16050408c84b485c322c48e6835701aa40ec9ac84e109ba0b8463187c51be90b868ea935900ca12c47cd8cf718fe0b8288ecc531bae377c62b82611ba943561f784f31ed5098601283930a320194407813d027e40fc696801504c13e7e0258e67004a2ccc3d48ee9240e407441a87a51d4a07447ba8bf9236e103c1e083ef165e108c24986db081e13b427f8e011bde37dc70184b5101e041c08c8125025635cc7cf8dba9ccf012c0e18e669fd71c2c2844e6780963fac012806917f2407441a91b71c0a399c211935900760e247c98d7508523d4c6f84e6780962fe40128069203a20d486a804b21be0094034901d106a1e947528e6717f1437e0848dbc9ccf102420783c107de10a427f8df11b7a37e470382bf1cce203a86ac423081e13b421484ff1be2381c09292089fd7012c0e1802500d2407441a88991bb5222604c888886170d2418588449e1701943ca8feb1e150f1e0c283c68ab315643d650cf871a052400f4aeb8ae22baa7cec3f11f3942961f89324a10f150496a4c8f87da3c122d9c025191e338c7828da08b6316c42d95081a1aa46da83ac2a7051d39fe1f78e7ea0df14643ca5063a39a05ec8fb5059813a10ba81ec2bf23ad406600690749fd705fc80c4fe18c2618642cf4f9d8b5618027b6cedd05a53bae1f891ec9cdb20dc8d54e4d84c602f2639cfc709d531961f8919098c3437c41a4c43870a4b1a5cbd14b231a408a578d011080928862a189da90eb20a443a48738dc63ffa3eacc6f08111d6e147903f1f3a167a381c6eb021a127a2e7d1b70b7f21cc30144a1906e452a24dc467079503761a5837880e70d2c102404b809601cc06e875a86db4a143ff42ff8576446206ec0dd1b4507b61c98eeb0b9d037667580dd1bce378c62f8c5b03da37842309069085213bc40b881b1d861e8c83f849b020e1b6c37586e31b6a37ac0f0923d26f6099c5788b6b0662009c76e836d06e2467416941ed9bc6008c1f292611dca048c0f68d6d05fe45bc211923f07220e244088dd3103a4a9a0f6cde71bc649846da81cf0b5e0e1423682bf03da37a41fb906f23ad07b66f38de324c236d40e782bf08da2e5c6f2812307ca317c62d8023080612842df879f103e011481180db1ba60e2401d85771e2e1c0c20b90f103d916fe20183851026456c1c88043084600ec38185768943008c0058027005a47c46e987d50aee3ba4840870283db100c2a88fcb214906ae1b18dea81bf105c0d580b481bb33ac6f392b51ada100401180dd1bc241a42148467102e206c76187a301be36d481584a081bf048413381e118c2009c0168b6b1ba6310c0bf804901b602d400c809d02ca1a2c21740dd99d6379c95a8d6d18ba316462f8c5b00460f9423a919f24c206fc6da85af172e0afc6f285bf084610ac21683911032204440d8f851d8220743d181b90376475c0f681ef001637a402280471fc2037c06e8dd300861fe4756839f10c622122dfd2b51ada49846da812307ca0afc23a8401144212cc77e85011bd60df41b18ba30b7e2eaa578c02315e24164630c047008a))))) (q (q (q (ReplayFast.packedGroup 6 0x20fe1c983910a32108c41f51a9a1ae3fda8cac3090209462e1c983910ba7146421185d282f31b2c0bc828ea0a30f8c2f7935b20a212da89bcdc109ee36e289ac3c107860c02897d1870176095c14750ab87c6446438f8353215543de09b828ea1574d3416688450b7a17b283ac3ed232927be525845913dd41be0ee8b00a0d70f7c25c50678a324282828c10724ed3e466f8810b1ae93d0642285ee9c470ec41d54df78a723b225e0c6f50cc92ec638983e30be9211e32b842e905b3d0467647c58c6a42aa2ffc635269503ce38985d2814f03cc0538f04893b4774808935288e74364359867f02c5029e05381cb01e616841c28623005e41540cb80e31b6a316c62f8dd31bd2446c99683f5191e0f546f18de123d612746b64425869e1882053c1cb01e606b42d08025070a188c0489055032e4bc406d80e3268e37dc71180a718fa31e488d932d191e0f346fd8df309e610d48f581af0bfe35da053c0f3012206b49788df71c46072c01280970a32465c01280970a3e14945d885ab01e6188c0cb934720aa038c01785a1070a11cc202914b09da2f0421283911032204440d8f851d8248143d78bfd08be01b436d82e91912211c97283cf0286029a212d05501c600945d88bc109da16ac3118197268e0e142118425108e01b47c887ad0f4a1b8443c8ec1103a48143e292e71059211e1c281070212211a5e0cc67265a3e2a423c4b52352414c1e8911b267630d2239c025012e147c2928bb10b5603cc3118197268e0e1441a883b106640747b087d310262f0443c881d00da2ff41c884130f8a042417486e125ce4b94423800b204611ca711c623032e4d1c82a80e3005e0244012838518a6315c6ee904f265a0f546eb8bb123d637546b5849d8136419c24e4df781e6415407180db032e00bc04886230b4200941c28c45188e36fc6d9904f265a16ac71183cd1b7236dc279914b086a20cc0d7912f084609846b3482da26e201400590a9105917fe211826083f307e46fb45a18b8603cc2d081cb033e17fa2d0c0f3035a1682696c1251a593e9e996840104f209d489a45ff83aa00940cd8ec9020e17fa785c1171ded3c160cf8ed38122065c9a14e1f84a209540af4e01880204ec0424df783fa0a3a401c037069a200a63dc393072214642118c7a8b43072c2d04c7b83aa099c092883e833306641214803a332200a5d4ceb30d661a0425c48979bae404c6b5480382c60e86128907481e743dc1d080f31bc90e8607983a10396225c67843a181e6072c40183a08f2b31dc88f43a1804a01a43d487a10f4a3a943d68ec1040e429444b83a117f2108c3ca85191bb23d7c0958ba903aa36ec09f8d73027643546fb4ba997523d7a63bc03b032215748284ba9825631b46359361244e36ec09f8d730136203e8729036900703cc0e58897214a07fc700419b84ce3b2484e801902923bd405d40f3833603cc67542a18a3246720cdc1a101e615a410380250542374c01681cb033617e4317880300d21ea478287a107e601146f180db004a01a43d48ee9076a387c835880f1bc1200e2b485f9039616846da812b040e009403487ad0f4a3c147608ea507e604fc6f1813b1ad9066e07982a11ba6072c0cd8de8854303cc1c483fd0076072c1508de903fe18bc2aa8fa71d2a15dc5d4861d17f203541ef8ed30e620d6c211842902823c5c6f08119263e1b52150c025039601a43d48ee90f5a3e143d287950a322fe42d5803b0712317c1508deb18ee378c40188b11ebe41a410e81fb1bc2435c9b085010d9610f48c54c77870a108c62d8c5f253e44bc6f08f531ad9200e0958025039601a43d28ea50f5a3b043ca8519027635b4764813f1b690a865fe86e51e1503ce07982a103962cbc67445a1a0de3b22213c51925c10a8601d83fd01e60a840ff862f0aaa3a542bb861d0396138486a8cee854346ac67a40f3854200940e58069040e15a492783a11bba068431780f2807300e49b8413f821231da079cc5718a600949278ddd00d2407441a87a91dd21e843d2881d0f2a14645fc90d520d23eec1da80f31bae37542d085a7101e04fc09e8802854300ec9ac83fd03961e5428c856903420a849298f5f084e18bc2aa85770c3a167c06a835b09c23b4c0a084410d5a198c81b44278ad206841508f5f0f2a14641608025249e36fc09580690f4a3a943d68ec117f2108c2138c771aee04ec86a8dfa98ef0afc8f8800d01d5109e6df8c7926b204249ab8f531aed0b060d08ec88543009403487a90f421eb476087950a3e149428c8bf9249e081c0f581ff18ee31ec2d791530372002c0a282bb008e483415081890f8e3b246df82c1036a1e6c6bb8427223237ca887cea5221e022a8fdc77721b11e9e1f680250f4d3f563908fd50e9e1d4452c51f9a25e20ca124c1a10c7209228f5c46d02120f2a5d3cba7113147763728bfca3570094958519d83aa4cba7cecf9d232321e48bdc83b236d45be3718bfca2d321f40b1513383aa090288ecacf087a0eba887c12b01d543b69bb91b6a16f15047ce504384ce4036743909c9fd743640b14fa984c62b3a7aac3ed0809387e0128f550726387c28c92c09f3f13fc8064f9b8a3243b27c4c69b0d3a1e42785cdb51d9307549744ea7a1ca0a3a733c2ef142112365d0848d240929261de8a489c470fb49644e21a1a2041270dd1eb0811) (ReplayFast.packedGroup 6 0x153e0488cf10a860e5c2fc809103b203bc9108b50894302440f68cc50942024467380910b4237dc67944a1812207b46628ce719ca128467983970bf2409c9108c8f19d9128604881ed198a029c67342c1a3122ff20f6c3f5072e024489081ed076e0b0401091b51b96029c6ff84a123da37ba250d1b51b96460c1fa8387037e16d40e38a671b750b061fa83970bf2349468d8543208206b441188211a4e21e43cb883703b203bc5d08bef0b6a18dc2fe8d2b0ae61d345f841eda24207b416084a10a9e29ec6fb8dcc94f737dc01083f523da37c22a7cd271a36348431a80230a9e348491d84672136344a2a7c5b507ea0e1c8b287f7106a20448d68393202e34aa250c1ed072e17e45da854f037e02440d092030c6a14e4250454fa242346c1608d2103da349c04885390342153c53d4bb583da44848c18d2701220e5c87c4a7b872e207c41a92d5235a15047698d2a894305840a48a7a858307b489085f901220b042509183037e00840928397204e099c02291ab1b9912866108c251852349a160c1ed224202441cb85f909420b0481392028943460c1cb85f90583409c69341eda242024425082c103d914ce9cc881085830b040e585ab07ea0e1c68d8d21004606847648519072620644088ee91f0a39b45fb41ed976a16ac1cb92511a32346c69086eb004633045fe81ed1a56219c28c81a1103a421c76944a1a242128416081cb058206fc0928c21184a346c01181a104ce3abc63d8ec908563ba429986ff106e4d4c19883731a550b062d592511a36008c8228519058112862508bb583963b2a250d12124a234642d58387072e02442508d13057e0ed4696849d1a5618e42808bb51dfa3b3c58b83490f1d128692893170942348a890c387072e17e40488d1f1b8a00840538de703b244846f283b701de150c8208b51103e071c40991651b6a20fc63d81171bc2119c6b651219b8a347c0538de7224237dc6f080211b6a4d7c0e3920ca243371468f80a71bce0e5c2fc8091204d446e08a9166a1f306842fc863503b214e4998936102c211a40a481470ace167c76986b2a01340246da50e1902620fa84bc53721f1409e1f186350342076484985390b76058453dc1470ace409a077ca7b107a03ba82ac09b02513abe0ea81a104ce3aba806c3d709713abe05d8019213901160108267005a3abc022817f01b64032533c023024a0f8c389918b10223ba43fb883708be299c2034df7834237da1ecc21908024d840b080c521ae051c1ec9120a02f14648375011902243827d3cdef19da06b46e34ed38c72409a765c1c91a313aa620091629b1b18dc65f4bf399e2150c1fa83970bf2146441e839317de206477486370bb221e441b8cf717e617f43a48ba0978f07643898bb1269a4bfc2dd93350abe21f45f88bf316321d5411c8bc6998346b4808916e894312849534cbf8e0e17ba64dc08b04460212617c08f1dc930a6389812503ba0f8c31a85ff26824d6c97585310a6e0f7425c842b21c52d660478a1787ce44e232bc13b2541188e8ae92a6835b3b2c84b9040832f0a8c0c44091812206b43118dce812302440d68c4e812306b40cf81970122387c0eb8c288123065c048911b079a3b6c50b41978cae06b40cb8dc28caf067c75480910cae465c9b28c2f0b1a234a32bc657033e06b46e6911b25e63b4a32bc3870cae2d62150c2a11b612d665ac83f1035a46dc41a901d1f4e072c437806b1b1a041c618c09b202d195e5ac81cb229620cc40e90230002195a617ce1f03b24e0a5acc1ad1b89285e0d68d1a8caf0fd47ba44a1904212820d7c0cd088906b601780910c4606bc0d68a17185e415432586550cae30c46608ee5191a075c38e842f197e326c21486eb03922d62617cc2f1f2a3b6a82aca1720aa038c070802f035e0244311904f079a3b6c6944a17a0aa038c070802f033e024450b8ee522e63b6c0eb8115015a0f347ca81671f864564827851902823eb42768c5f07e2101441a8813071e10a46334a17835e30846128a16a11b40448814a17a0aa038c0d7932d142e347c1c281af035a349c782c5ab1a5b348c68991f92295285e88d83d520aa038c070802f012244aa365c1db27210f660fd86ca843310048b041ad9e0a08640df8091035a18d4696824284330f648468091032e285c76983b30431285e84681ad142d0f661ec83cd21263c1291dcd2308c2348284fc4f11a45357e1f883ef1abd06be0cb909f035e07ec0fb8ea9014e02441d981ad25e23f6c0718c7118ea0a3a84fcd2d035d174e012901d1026019c1c98391020e174a7efc125263534b60cf8a1783b2387c82a81fb03ee024476992f101c614e431a9199051d08fe23a83e30a0248ea0d7cea90122473450b81af037e02440178083239a3aa4121823f20aa0ecc157858d0c723b247ef41afa48a415406d8091005e021c8e680a70c4610041e683eb004a0e146f38e051bb637e42798435035e108c2148df11a5a09846de90df1aea427c00690a8a48b00bc048808707b20f348e68ea921260eca50bc1ad0765086610c8a16a4771c1c644471189ae110237fc6ff0e213c3e32a8f0ea44f44dc6da5221838e339241fc267107d03be1c0816081d703ac077800d079206ea86fd0df1ae94836845806ca413004c05a5207833a06441475203838e36f28eec9f30ada28128d5c79f1026)) (q (ReplayFast.packedGroup 6 0x4cc25a6c0d51699316e11f8c5aa1bb0fec9084fa587ee3e92865c3df228d42be01183c6a10f1b3c1f05061813645043314e0d8396070c706504f83863dd2822c66120830234777454f8a62153a813c1e5233d145e0a4855b0a2d409604780088333463c01b81ff0c5e09140cc5017a31e00ec86e501190261e848d44ff787da466a7f1c1e50be12d5622083aa969b135c8514b4b96962d542258b4c9fbb436405a4fd388524b72069c0d302c13f3630983590e793e9e14a8a988c97192c329905e844b08948004efd8e922f3a769c7470e9a2f4230bc221055a03720f6c61702f607b2164c48505913b36046914c9d9713c423091e4907320e47cc4eb7a6b612da080d35d02013ad60f3921a9d4700bc7004e6d827613a270ec47d08fe0f7c1ff87310c5245ac2f8861b0e02457a6ffc38907662312696cf611ffd33c6384916a9967042c7fa4c9f87e247d264dc11b24792b661f18ad8991f00bc981451582ee14542b14c7f8f06162c3584c7b856219fc3c286b2957b1d5470e4a9984b6469c0c64297852e0972423c58b1da9197634b850d0cb9198e04d905b0c96194c76e90490cc602c4070828f20be051c0b1801f0d163fba331c09b1dba43c42d9842f083248e2325c64b108d194e3318653085d2a5654a8a99157a2acc16c8ab4957b0bac16f8abc81970324065808494831d1c52045178b76145a518c1b3146131e60438357010910ce21990ae8fb70f8c383916a80cf042c03347b98d021aca180c7b90fb60c0263ac23f193d31c68d892d498d7219c0028ecd23e121be80e904b000e21ba634c3d5010d319e01d83fd075930fe13f8273184230fc29c81b098c746dc41a8f750fa6314e0028eb4988f07640d0853902cd30fe12a8251187d31160128519263130fe0f2816498531acc2cf4c2184aa09440f2815e982f16e41f191ba97c70954128853922a119860488008847f1984103823f17c530562018e951f9a022225dc02517ce01a408384ba97e303e409443c18782212a11fcbf10cc230840e1823f17e2308462590d517f231a4211842918c62fde1f181250e2611d425c4a2783c614e4812423f98962fc46108661188a0734513836318fe2fe486a842918d208fc6314a2784aa095c5fb801f17e230846228a2704a6043c0848c63223230ca513cbf11842198462281cd00d61ea43d08027040e09f4139837704aa09440178095182a289c50a8021008e179c7e94bf797e230843308c45039a081c13e827306ee095412982511282230c4b38975012a0b8c4ca89850bce01640b14bf197e21984103827304a60944017808d1f2a3e4c03b807907aa230445f8fc32736230c16b8eef0012490c6494bf18cc2081c13f827304aa09445fb816502be06c429c8bf097ef081c0f28be297e7081c0044bf18cc2081c5f1c00918952e4e0c287b6944f094c1288825944e28bc1718a40903f00847ba4661987e207c4128661184120960488c151896008c047918f18f20fc48f68ee518c5198662580a718e2198413f8f931f2a0e241ee8c5301de31e48dc90930ac5207e61f8091182a312c12b80270076314c0778c7903fe100c5c98c21014e31c42dc862b0c3e150496a881f104a407440987a31fea041c7fb4b93987e00ec62980ef18f207fc1f68091182a312c011808f142e31c45c98c6b0c5e075c8654bc787c643ca5dac1ff080616e4315861e96a300ec1c48f92959b0e2401a8f9294f712047f14a67959a0b8c55e45a1823e1682411c9f913ee0b5c4fd482181ca02d23cbc1e72539168623d93288ae700940e3806d21521e940068ea501e1155e1f190e70e1a17ba2a7c53721c514ce7519102893700ec1fe83890935128601d83fd07120ef424dccb31d6e49d2245c02125610f6601d83fd26b206440ce83d88593026c164855687b3447c64d4265916208ac7af41ed8a2615820d6c35b1ebd050e132853b02cd03be048838703da023c77286cb142e03bc6758ced19ca33cc0e486eb17fa219c89693991fba33ba077c1ed011e285c77283f5070e0e5c04884a102860edc0778dff1b9a37c482085b5103e20844098829106e2dec245840481df02440478ee51f4e1b2c1fa8387072e17e48b381d7020e045407783d90a8606b45a881c91b610f666dd849b1ae5050e0f6808f142e050c6e6802303da023c50b8dcd18ea3b946f886cb1b7a0fd41cb85f922ce3b6c0eb8115079a0f441e98d750a9e41848084143894216ac0f6808f142e1b2c77283f5070e0e5c2fc91671db6075c0d08e1f020e04541e683cf07a20f4c1ec81430ae6153c28c81c91b62359c01185330725153e0d08e1f01224d840b390d7018a0584827826d0166433c0438085028e0a1474692f9162e3b4c210871b0a9d15ce0e48c468a9f3aa433287410db1050e1c383f503da023c77286cb094216ac0eb81a11c3e459c08381151db60f3c1ec83cd072e17e466081430a32440c43393991ad2008c82241438342024486b80c502c2433c043814303d63a3476993971af10f666e38c671b6e35bc01181c907964114236851907b237b2250c1ed011e285c3658ee507ea0e1c6f08db51bce459c0838115093635b20f6c09103da0e5c6758cc519ce029c67984a1076e153c0ee802519e2150c60a8c170bf2099c0778bef0b6a18dc5f98cf71d9246748ec8bc704763aa49a4850717c5) (ReplayFast.packedGroup 6 0xa1c05886c2835f12f40d78a808d872bec026805313f918564298beb015a01d49028bef23160f5c54385190c2a2aac3618a9314fe17bc44d8aa30b8e383469c4a9381622b0455584b515aa226c2498d3515ae35f244dcac903662a9a361c3d7240a01d45f580ad23162fbc543861503822a1c05883d700ea2fac056918b17de481430a8ac115422ac422a8a9f14fe2a8a30ac519016236745578ac5154e2a745548a9715262a9435f87471b821b0c44d8ea10c292b166ce8ac70bde2b141be4ac79b3a07146de4ac58c662b7a557cd9d0a320aa43418aa1038a36f42f787830d652a86551878306f92a1e5f580ad00ea48145f7918b07ae2b1c6ce8a870d062a8463f8af715452a1e6ce80b1150e2a865628aaf03662a82543c15b150e2bde0e28dbd0a722b7e0e18d40950f2a9c54e8aa9152e2a4c5528a870ce61d1c361888b25312b1e056807507ae2b7c0aa80b107ae01d4056920d050e2fbc15480e515f6014c55f4ab1958e2bdc1738aa48c2b185454f4aab95562ac41738a9297d702b45f5500d854605ac0c64e1385462d6a5f5c2a9240a41e40724ae588aa282256acac323ca2b92569cad315a92ca65018a090ae227ca429c0ad10a52c662788da295df15a42b18b1895a32bbc568485387ae48341a680fc80eb48341a683d7020e03f403a45a790a62faa03ac07523160df43bf8787020e48145f780b11652384c1e985a700f5384e058918b17de481403a837d0f0e1dfc5948785020e48348068e1302ba433c7be83e517aa01dc77b8055246d433e1f385ec9c27467c70983e70be54036058918b17de481403a837d0f0e1dfc59485c30b4e467c70945a78162462c5f7920500ea0df43c3877f1652483480682a902ba02c41eb918b17de01d41be87870efe1e14906828702a2055c2d3918915f54036058810707ca12e45ea83db00ee01348d84b29820e3f6456d900d0c422ca485d815d07c617ca806c3cd201901d6083920d069a48145f7918b07ae02c41be80fd00ea3f6425a913d20a61c1c3be8621165307a486f90cf039246ac6bb8b291ac946ae0e481091a2e2ca469450cf9b3a07145948dbe9efb37c46de810d1ae93a462798f8a95f709b40528251258a433c1ed83dd24de3df203ac107016201d41eb920d069a03f48c58afa9c2700242594afb820e12d425990f5001112ce6d891b51b8d01d608380b100ea3b948cf84b302a24b140268e9080eb041c87a918b0d120f5c906834d01fa48145f7871d0cb601d40ab8afa80eb2fbc902920d069a0f5c08380fd23160df43bc877d00ea1a2487a871d0cb646ac57dc07b241e3d7c00484471b62372457d91b50382384a8dac10d1ad146ae8c5837d0efa1de41eb920d069a041c07e815d1dee169a03ac107055201dc03a83cf02ba055c0a891b50b4f2c742d391aaa41f0f341e884e8a41b0aa48c58376a40b462c154834b06ed444e8898204a407071c0da51f98452021a8f2c2e7153d123e01f83fb091d46e60848d6889670f3c1ed84b2a1bf437c69351b5a3124b128d8c151258946b60778ce8a0d734a40778d1c95b70f4c8354ac1953a2b041738ada85fb0bf451b82e514390bf617e82e9142539468178db49c6739447198dbc9ca31b9c3728e50a35736ec6b9810d1bdd46a66b98d251b762b5e15f81c7152d2afe56b8abf05ce2a6a8d1d0e50ac1466e2ae85b907f62fbc3104bfb95ea2fec547518b855202440724ad3951215bc569518980a60392801c4b90a153df621086d90cc92fbe34e834f0741159605290cf258a0e242b143a7874e3df42b2485390a62fba77bc0571d212a1654289e29a7b072469e4af3814e36f2577ca890ae22b52548caf30ada2a4256fcaef158a0b9c5504a858ae224ca541c499092e26b21ebc349015a0f5c15483770122400a36ac44b11910f5e1a483d71dee2c5a1ebc3d707b61b52540ca8115062b742668ae69507131c2628ade95032a0c54084c3150945ce22488c89a97352c0e781d11a791b0e36188a503e21c9a8b7c613040945962e083e09f6b3ed47fa508da11a46da36ac3d10da9458e0f28160a1d7008c8758fb08d5f1abc76a867d0bd945860468078a2bf100c017903b00be018463c80cb24c91446288801ea2bb1b3c39d40f3824a03ca1e0c429078247b2632c3e308ea1c1c56c84b7084631928a8c385225914c631985309d7f100c75f513d87a6468a5e8c4ad063e1c6a5e0c66f182244f444645318a6243a438085370bdd14c62f885f30a6e14c45e04b9b97360b5c5e847dd89ae1f728a6c2bf1ad1197e6de82bf1ae9193e32f864f085d451e064914189b20502222cf17003e0ea406b84448f2f04843cb46d5962e0b3404d84850da944e618088709fef048491e4c65820e3d3a5b4d20518c92cd60168ff6965b483c5bd420384063a5217bc11521e90bb61768b2d05fa0bdc5ca4b2d85da2d1c17d8b2c85db0bc417a82ed16692d762b88abc96b705ac104818895ff0afc6bc4afd85f20b9c5c34afb95f62d6c57e84cd16d12bee5ae8afb09862bfa5aec4c5098e2d725c6c2d905e60bac5c6512b812a4732706c1c71c193b4e3a78ed28073065401c45ff83ba17fa406c335101944861c39164913f2d4444f45178a6a145a63fc2b118fd440e04d9140852f19ec14b4143834a050a837c63720dd00c60189392a1f31a049aa50e783b2))) (q (q (ReplayFast.packedGroup 6 0x35d2246cd69091a1564689448d806e00242468d6b0e32336401180371aca14e40f287b51aee35b4425c7b7236e05fc41a81610fa644a238cc719208a35a238ccd131ad215662468d6b165e35b2246c48d034e36ac8ea8d77076235b41f8808d18ce344c2a091d51aee00dc6b28d69004a1564869448d891a00dc0048d68891b336461a8c331ada12346898fb1203a35a441a8bf9085246dc6b790cd1aed12363da8d771ada33640f28d69236e20d44098b7b085212322e4c519217500de01b809119b100de01b8d68891b467c6b741998b5e072459240898806066201bc7191aea00dc68985af011e35b40118385186a30cc0eb8edb079a0f946b78089072620644088ee91f0a20dc2468d7703fe091431885c90dc635e2044c0371a26023c76d83e51ade1c646ba8d6d0a3214846b980891aee210e1f892b88e3300dc5ac8d128aef146497144698f2e359a034c1df233d00de01b8d75014e35a201bcd691ada00842348069203a20d48db8d770f523ba438c83e3006e35ba234cd6d00ca06fc2348d77236e20d480e8ff50aee210c6ba81c71ace1c4c2e98d68908735b4234848b1aed11a66b684690396071c6ba8d67100716e431593408e33419c1c94037806e35b22bbcd690aee35946898d6f006e024441645779a2635bc10381b488d300dc6b7445d8386314c86941b5804a06d47e98ae4836b13e421481911fe2206c3d780250782041c8698802832300940858467109500de22e8191006e0194020809510860fbc0da90070aee041c08588031b4d06d622e83ef1b92064401b884309f201940208095036a367a0c8c45d07e20fbc01084f91bf606441e08dce8323041c08590131aed00de01b88430c5616e422e83ed07de0fac24481ff209a18846eb933d0e6a076487381a11bee11a438c4037908616e422e83eb0c562eec02084f9091208fc0ec83bd03fe091c3108b4f170206cc5d98ecf0da60d54169803704820dcc84d873e806f07fc0c8819d240e40dc01b8e949087210c22e83ef09f212240e581c71bf236f484d8f911f69210e01084f92015117601091ed09f2101c41a901d1fea043c6d8802123da13e47b48407106a40747fa8cb3113635a4083883710861e840df80410b66099c022931d01b6108c22e8049086205fc0b385391b862bb61de84aa95d31bf4332489b89f200847b491ed113515de01084f915d20efc0dac0210082100457683f107da373c6e1803b239a22c4700857703d6070c6b484d7143206d40f18db095db00842038f69106a073480e8db11966426c6b44ae9804213e47e98dc907de070c7b44ae59b4e4c546cf4803a0263592123c5b90a0a142c1ff86291fe502260ff8039080618bc0d0918f0112091c00a8802848b021c01b8243048a481a570c24b06723aac5684adf8ec246f256bc2b10d612b5615887850f710136026809495a70d5c84a4ad18cea4722563c68125992b1607b82ca81af035c5f04ac1a2ba3ccc2f94abf8382475a558c1e7024e1c4c75b4aaf816e02e41338128955b12a42174aab894e10ba554c1a102cd2a9e13f827303624e0a552c27f04e606c470f4aa380760ff49834aa187fa00ec2558583075d2a5e54b8bfc953f2c4c590874b0eaa1d5c6064a9d8bc21d1c4ca4a9b8a1a217c42b852c952f3e148bd4a938eaa3702548c86f24012a361f78f74946f06c48cb4a2d945a0b5c51b4a8b89c20d6c06a873f0cb6111a544c34301821fba543c4fd1b8928066d38b191b4923ee0e281cb1a5d226e0e58dcc874f05543468251222a474c1d388538db23fba361cadb24e11ace1a5822706fd18561a5822906fd159626c85068ac31b4475d43d78cc20252041c34d0696020a1d3c3db003d0e8e0c99308809b0134045405184ce0142161c79701290aa61e783dd0be906be97f920f262213a2028d18b055201441418376814b115446a4075867e0b0a029c4c7068e49f2028c1af0ad20aac0d78beb015a029403a918b00a20e8c1e78053222a0e9a029d20d00ea02945f580ad035e462c0288569069a48141eb856500a62b421ebc2a907ae01d405280ad035e15848c58051240a05748c48a89157e2ab454d82091b3901462b48ef100a2016c0a685a591f6007a1d1c1af17d602b403a918b07460e9e56884a31651014e0298095074d15962b28a9115d915962b28a8b0ad62a322b2c56f0ae22ba21d1cbeb0ac2462c0d78569241a0d34143920517de0f5c2b2861500a616941d183b68c2b05540588afa8b4f0f5492045a5812a02222b2c68d02ba462c2b081af0ad202b403a8ad31e3242cc8b5837c8ac3462c03a80ad035e169490286890ac218542b4814d1de2014402d85650b4d18569028075015a06bc34485a50ac22c7477b8a068ac315a40ad8bfb1e2a143c2b0919b1e3116968c5877d06f906be15486150d1206bc3bc86b2835f462c30a885317d602b403a920d069a0a1c9028bef0d8628043be889b0b4a3d7c0d745a5855203940588057009a01545708c8f182a3d7c04585a520a63e2c737489b8162226a041c02f01052a0629c859e9403462c1be489b940211544ff48538efe0df2361c075015a462c57186c30e8a0df2361c075015a18548c586c310a636ba361c89b0d86070455246c381621b0c429922e91373704429c77d15e91b0e57289fe8c2b0f5c5f7920d00ea185487d8151015a) (ReplayFast.packedGroup 6 0x1e8c46f8ff303b6307431a8daf012a070c45d4c1d8f460f747f98c1b879e424240dc7a31f163fcc0ed83dd079e358c84888df03b63e2c6b187a31fe6007431a8095118a166c2c681608f47237c0ed87a319ae358487d8ba71aa91e8e0128d111b5e1e8c7018c1b1036190260dd0fb1aea46046f5481b91be316c0128f8b21f63fcc62282a91dee2c945c98cbc8f47380c46f8d111b5e009487d8ff307ba0f3c68785f10be614641c9881b0f5e1e8c90587b11aea307460d8b249a1f237c6888daf1f1643ec8628d0e9a23344486989a29a23434c7c590fb1a223a0431580ef1d0534461c488df1f1643ec1c68e750c56157c4d085431cee2e9c6884e759cea2e9c68750d38712237c1dc4f8b9ba23e2c05381db1a5636bc0e88ff311be076c869510187ba0f3c84950fb8712377a869c095117503ae15f80ea91bf237c0488dae91bf37447c58ff30036070c4a188bb17f2015c21188df0172116486c894e97330ab45cc50cf934a42ce227899aa12b238c22d89a4a0f30e2c1c488d508b6113c4598e8911910c461ed8310a0cf15bc46a505987b60f5493784eaa0a710fc48b500b8d12058a7f9cdeb037e0e247c58ddf165e37427dac01707aa087c11a80869f1734ac0edc1db1bd533de10789a30b2a24ca0edccf71b5e2d6467b81db1b5d0b9e17382d905ba2542173c94105ce265249ec93d12820b7c4b3493d85b20b5c49e4f7f9efe24fc17c89809eff0b7c17189508c8702b445f41db879e005c1ea808f010a021c03c80770436190c0ed88c31182370416e88d702461c6a67bc2071ba200247c58207079e0f543cb8dc106fa3dfc67b808d22c23f0c03b88c30bc22b1446b82dd11813dfe1c48ddf07da374420488370f42008c5d3802d008e380c0bf8f7e9f370f3c03c831b00ed3e2e4d183891f36234c0468f8b076d3e6e10380091ba13e2e1ee83cf0a723f8a7bfc01d0a72458a7b9c1c3165d3d9e010925497d70f741e781dd17d53d6e2c688c49eaf10d44dd4f2f87120ed44624f1987120eca77fc99b24de238a77bcc1d1702343a75ec9ad13663ade1c5838908b6113c4728e8913553a56342853e814b02949364e87889a23ba737c8f912ea0ba44ca4e6d880211fc8b24e2384f23d5a564c0351c45299e53382d705de2b22709c47b178d0c4600d80ff06220412706c0a1220936ae05e9059016935f629c8d2484af008c90b40a184ae02847dc4d7996923c5430d4d778ef22b5a522c47d1f7127be4f78a449aeb37040e68dae8a230e342884d7383b214fa418c385106135c6363867d0ec21c5a6b7c2ad04723d726b6c7470d7647426b5c5711c2535a618c877d054e08a406e471d8d9a1c726b3c67f0a7d35966d284f91b4535060e28d169a7325843aa895e90ff21fc00c905a9a2712042008e6c99b303241ad84d902823c4c88c850698ff033406484ea95a70abc1a58ad3051e03342754c1581820ce43f74b99869608841bf47fd8cea096c8d38b5a8e23035438847c1895a1dec797464386222b12097c0e7025e1f0c3e087e90ffa096c3218074845b0ab41168376953319fc63f48af88ea12da308cf7300d518263dd928289c72b3c1d7413181ce04c20f3d111011504ce25e813280fb3aac94840718ee208f466c807d03ce0d3c659831b00e218f430886131d624824045407d869e08f43b8837f04ee01c404a807d0e4a0814647407d8c263052038c4e3069e08f43b8837f055a09e47588cd906360c1c659807d0c121cfc26f8a9900e2178c32088af01292a6669a8f7e915f018c2c68e8717f51b3e33c8a988c13184430486d10e6a1b3c0a044e3869e08f43b88eb119b20c6c659873d1a6a138a367c1031732006403885e3012a1904457806289c71b3c368823d0ee21c942718d129a6b006c05a4d1387c2178c31e4cd98ee248ba65fcfef0a762fea659c2a7062a0de2632c58d07652d2630d817b0c412d1628a8563071a007a0bbc28f240e3bfc0bb815e909f16e4313861a8c8b10ac2168ebc8a5f18cc65f452b8a5619142974839968a2d22268c4f108c20fbc0ff840310721344095808b004e0e7c8c68f989073213c41c4c358b720f8c2018bbb1fde30ce81a8ebe95b711a456d4c0f8ba6497a606c4790971301e28c906e97fb0fbc96f4bd3980a301c3aa8bcc96eb3d9c5994b73a06a4da25b8c1bf0ba52d1e6068c0f0eaa2f4a2eac5d50bca0f825a2cb71168e1d1c5a24b718e9e1d2c5b84b4996ea2d243aa8b728d871c4c3614bfb854e0ab40b14beb964a17ca5f0c02325c52ece1db89a297032c940f182a896f7078c94b4b4f8d0e10ba594c6f50e023fba592c6fd0e1e3fba590c28304ea06c258cc0250e2649c42f681bf1f352c1e26e8b06888705bc2fd887a82630cfc7ad813108862002589c16b041a062257dc6bf00e92be61038af78012373238cc09d0e312b9e21c83ae95cb4d6462b4719824a099c21580ba8ab3123457c875115c512363a7875915cd11a61ef910122490eb62808c64806f0eb401b8d65038607140e08d1308d235d21dfcc7902810eb61df8d6c807f00fc2ae83ac877f12346b980371aca156468983bf1aea4af46b443bf8ab2344c38c8d6b071235a40128f7507de0fc46b88d77182e0efc6b7489b812a4aba38cc5591a262cbc6b445599ad215648228cd88ab335a42468d7300460efc8e18d6f204e)) (q (ReplayFast.packedGroup 6 0xde654c821b03b60f741ed83cf0716149c15688dd11ea0de4143827d069e0d2436c8f3b0bda166c2cc8e8091eb2a6429388dd03c623d2491c3dd079e0f54313861f0afe17b247ac3dd079e17cc2c782a891bb149c1568a9904360074869837906320c7446e85d902c923761ee8c1a8a4f007429389330bc217640b048a180ba0ed2293ca990436076c49b89330c4e149c49a87470ea624e4496834f0e8213544958f5d055e114c46e45279532086c4998937074e170c1ee83cf0b02162c15889310bea24bc28686710a4e216445088f521a60de247ac2b105aa0c6c18388f512461afc37984990f7224a28bdc2b51ae545962258986a2c71d4c4c5515d8eaa1d5c4e5512991de1d5447051118c2618fa882c52710b61e6412d51018896262287dc1c31071434e00b83d51fe70d2c2d34a99874e372a30bc37f0c2a169e1a6808a874f15a41d3861715323fcc2f085d90b4e0e3400e838913ba3ce40b045a78c2e3fcc2ec85e118b60e9c2b4821b07ba0f3c1c6801d07aa434c2b885a70d3a1b1c80d8b251e3e05926b4c60d0abd169e2ec85e118b6076c880874f21f644146b485a70c7d35a600e8d6902c944161c683890d3e158c5928ee784ee3b9a880c38d0712278479c8938a1f70e341c4898f1e722492869c5d918b6076c1c6838913a21a7c2af85630c1a2c9413b828313b20de43a7898c9fe70e242b4838d074e185c54c8ff321a6157c30681db07663a02869c38913ba15c44e88c6513413fce54c8617074e15a410d81db1fe627746c589df12621d1c1568f5d13c13fce1c683890abe0e341c48f390c1a24d449b874712712a662b4838d07122a642b182771ec53bde49b874b12712a662b48617003a2a642f085d91e22058254cc569074e076c4ef8a9913c21d2c420898e95330e9c4ef86170ad20f741e78ef7131e2a642fa8071119d3bde0ed838b07121d5c4e28ed7256623ac4d7844d13723a0e26a843e8c2f15a41d3838d0712276c2b182771d06185a70ccef713c50e9e1d3856907ba0f3c3578e189dc715b44994e19874e185e4f186a503b50e9e2b481db003a316c1d38e191fe60aa40b28f110d12185c4a38ee30ad61d3c4ec8beb8d3a1b1c7f74947932615ac4c64617874e3fcc70c856905523c444a3801d02ca150410d83190c2e2fac7184ff39c320e9c2a085690436076c2f081e31dc615ac4eb87550c7e185c4c64ee39c320e9c2b48ff30f463ed446a4ad185262b4230bc6171dc6169a4a3c94f0ad6251a862c3dd07aa35bc15686150c493fce9478e19874e15a41c48e190ada0ecc4cf4e198ad20e241d98926874f177470c8d731fe615a410d83a70c7d424602b80b89c5715bc4d243a78a7a17742a08e191ae639d42ec81db071a0e2c1d385a71e1238ac7038d750ade419e0d9897e9c574c1410d82a71eb9124e2498900874f38642ee93050a8235cc73a85d90436076c3098e2b054e037418283a69c57381c2b789e91c5627aa1d3c569002e006c1c483a7190e070c6158e81011a0eda70cc5d903b60ad470c90670ad23ed46b78d609c3314f470c82b50bb217742a0838d071642442d38f09117622f4460c1b3118142460ed861311b2235c3a388d4a0cf15a40ed8e811f6b0e2402c83b69d0326944d38747135138662b4821b0c7d35f61c48c9d0a8632c26bacd3912a92fae0e08a21871238642a18e0e8437440410d8a210bb235d46be821b144217642ee838922020e34740855f17d6076c6b98fb51c0e424471682e720ce43144a0875512a143161c6838b21a626044ca82eb0e9e25cc86289eca1a70e341c582f905e61d1c4b38975132e43163468f08a0cf419c4a750919cea38c42b790669c0f381c49b506793d20bcc4c94ff3a0ce22e27dac01707aa08f48fc4e31871238a42a18e309afb0e24880838d1d02157c6be4d73803a477a510c21b071244041c68e810abe2fac6b98a211afb0e241d989a09ae700747168d731afa39de11a81609afb285c6a48389038e02447da83b7128535ce00b83d5266528861ee83cf144207642fa4a21a202086c2f0801d07124a1c0b083b71e221e8e4cf856b1349086e62d83dd079e086c0ec85f084370f741e781db22023a0410d85f314422fac1c58fb91cee1e8a510c389071a157c64e8ca9144232c23d1d10103b6086c6b983dd079e17cc37d87a29ae7007443e82b502bd1e8e0ed91011d02086c4a683dd079e17cc3668389071a157c5f589e313b6279c4be874f132206cc4ae834b0442089c982893300f2473c2b78d7d0f46241210dc38d1ae6179c33f821b1a1d3e2e4f189db1def15bc4994e8387ba0f3c79b86b10cfe17b2740d1010c560e241d989a29cef0f741e7838d07aa406c3638f2c97d70f741ea8beb1cee32c43158bba9cef0e240778c9c9b17362c4ef4e75929e25242b7892097d707741ee83cf22022fac62d8b250bea00746ba909c9c571d2c4c94e07924a1d5449a4d8b93ba1d544c74d7583b60e240cf82b50472358e1db8d61930a26943aa89a697d731d45f54d5593ce278c3a789909a2308c44694a87950e371a687c9e513c61d544c8421b802e0f5410d8231010d335e4e489e50ea6278a622c6c7183b279c3a789e291bf279c3a589e4903716444d147a387b6006c08387a321fa38ac0858d828f470f6c00d8107021e042487e8d8a83b737447c58e071036) (q (ReplayFast.packedGroup 6 0x8240c58b25071225345fd809317652fee88381cb1a792c961be8209802e0f54104831b062e2fec98282ad16492fee11b93049533253446ec9d30b8e2792104cdcb0316006c10488dd047a08dc4aa8a8510fa3ddc56b4a85950a274a4aac38d003a14fc134815e91bb08246e5801707aa23744aa8a99164b0dfc35985a695330e341c48277055a158c7c549558316190246ec87d05623cdc10dc32f06920dfa104c18b0462006c18e83151e46279405a81db1dae3ac44f1834f0e8e279a0cac8fb1b99062e10d819502fe08240c5834b1d6225541bf82a71a6a0c6c98243a7854e02d20c5c01707aa021c104821b11ba062c0ca817f07ba0e3400e801707aa0e24045834d06fe09dc15385630c3e1894038815e8317237454c818b074e397c10d81f10c7e257254cc3a711ba329c654820904360f741e7834b040a3b9c59281e30c7e17ca46ec8dd15312e0681c837e95572aac5c089cf0e8e27325c0c74d0ea627b2555c9e913d61d244e548dd92aa08240ca817f062a23724aac20904360df242dc59711891abe29c85ec8a5723b422c89b084bb216c3cc825c859f165c4c242098a56078c295818b059e06540bf83a70436076c4a0820912aa264462d86af19522c944ca8d7313261d1c88889968d5f05fc46e452b832a05fc29586af11bb007496746af859e062c2958941074e0704716452b859e1abc0f28195074e086c2e1815d131a14ac42d87cf1702255446188dd13264034020809491bb0f7446e83cf0d5e05742f6887d0b022aaa5c0c3a70b860b3c357815d131a14ac42a885d07ba23741e785ed032a086c491898f110a17e431f8aab859e1abc0ae898d032a0e9c2e1852b131e216c3e7817f071243644c985a30546478402083b492470e341c4860f1d1923761678aaa8d5f06540bf801d1e4e06540bf81db07ba0f3c00e816311ba17743578d0e84df36d415f8d88831f039c6c1418b84362e0464282a9032a05fc00e801707aa078c0b1818b17f63cf4659418b84362e041e78c8507ba4adc69782a903c6382c1d38e110712383c16781950b8626544c6852b10b61f3c4918ecf12ea0ba444e818f04de062a491c1db1702321415482cf032a05fc00e892302c532165c082cf032a3214555910492474364491510582fe321e00e8160990b086c6428c87164a0df279ec0dd0b4d2e0610d83a70a7238521bcc9851896164468742cf874e086c0ed835d06f20b3c70a881b1701313e2c889a69037312c40d4b818712086c1678e0f06f20f741e782a9037e384495b8d2f230606540bf801d02c60b3c10d8379074e2e04705829b0b86063c3e490d910ae313c29589d6989f076c3aa82dd18363b3c4bf4b81990e32145c04c4b8b1a162c6b042cf83b60d8c1678db1189e14e4625432d802e16342ee8063065202b41964c4b98962e0277bcef713da1d444e64ef78eae1d2c4e7481b9036343a167c1db032a08341bc835d04360b3c77b8d752222343a79dd15d13d21d644e64ef79dae21f49598c1d803602e2167c1db032a083c1bc801b059e306c43e92b312773b5c05c4379874e086c0ed83791952329c70a8b2506c638b21bcc1950436076c1bc8a9904a21a2449d8c1d1fde1b1c3668ef7041e382c16c897f0e9e260a77bc2cf129e17844f142cf8e9e0b3c4a94c1d990e0d8c64b493b84a20d740bf83d506462c9434f828705161a74643884f041e081449d4a99832a05fc46e4939889626da46ec01d0a72058a0cac8dd032a0de633e869b07ba0f3c1c6838b07aa006c75990d91e7a09cc80d9344832b0de446e819515320e9c2e181db07ba0f3c1c6838b0712307449c8f011d1e0d642f8859f237a0c4c0ab8ef70eb2272426a89bb08962a744d84ef793aa27744bf89710a1a0a4c16b8679220924e60ed8a9906f2307477b8939126a166c4d249398e9e24e42cd89a89def0f741e785f1059e278a60ec37911ba076c2ec8c1d11ba2a641c5869d0d8e31d479d437986f22a644928991195f166c4c24aab8bc2264254ec687155523761bc8a9903b6237454e4c1b93d61d2c4f44a9d86f22a640ed8e071266165c493419586f22a640ed801707aa06544928a9d126e3bdc3ab8933125a189c90e808a953b065449981db06f2065454e801d0bc2477a54ec925002e0f5470389350eb21d3c496893912c73a7c04549239326265c54e8990859f1d543a789ed0bc2279a0cac3791532076c0ca892312aa258c1678d7492c7076c60d89630d3a316c5924c1b8e9e25742cc895e924706541bc8a990436076c1ee83d51246462460d869b0b322c943108c8503e232ba60dc38d0712306c4c8899718b6189c2c28b25131e17ec65851898d3a31d45924c1ba3121d3c4f18c5b0bc22c9460d894ea313279c62d85e1164a254c60dc20b190d248e1bc8a9903b6005c1ea8923059e022c494897913d21d643a789cd243a27b24bcc1db22ba1d543a5921d13d524a60ed899513261d1c3a98997243a262a32acd0f0b363582167c3dd079e16642c985ec832b2a6410d81950a7224a41ee83cf003a079403d92b702ca0b3c9854195953206940ca81a70a720de410d81db003a005c1ea88dd1252079461f8165233e2a1c78f86550116447c283894512b206cc4bc492b9b620d8c6cf4929834e005c1ea88f5812a021a46ec53907ba0f3c2f6859b0b323582293c75511a9) (ReplayFast.packedGroup 6 0x1c52257c5a703b6236c257809303160e3400e80d3103719fc40d853e8b4f236c2d387149203076c25683250d123cac32c48f793921ebe3ac89e28cf30d8c70a46598cb2273c3a789ca8cb31d643a889ea8b8b279c3a889c8895f1a6c12e838d07161bfc1398eb286f3270c3ac89d4859f267c0cac3890b2e0eca093c8db003a049c0ca8379059e0c94193816486f3236c00e8127032a034c16a8093131a062c6e6837912ce19e425789930b4f258c7704379864a0c844ca85c7128106560498127131a097446d818b03b60e0c1c48195132a19c41678dcd0dca1b742e385c51c52324464a894106f2264c3a9898b0952261c2578157124a15c471685a7131e160c4c245a78a1a14b442a8db50f360fb42099192895f26341c6801d0712259c0b1928d0b0a1fac4c788590ad614342964379832a0b3c093825d07b60f3c00e837909621a0486c8f5902c50de6049812704ba236c00d84a906f221f449d4379803a2e047f542cf8126049c0ed8d0f059e43643d742cf803a40ca0cac12704ba236c04984ad095e262c4c38991012600740ca845513263c448b4419581260b3c22a8992824f097446d80930316076c1c68127032a12b43428717131614fc36389970e9a26442c58992832b024c0c581db06f226546e686e5071a38b429f867f0d4a264a093c8db0126062c0ed8127064e075447b83790c81049e46d825d023e024c0c581db071a2504093819504d20de429f4195932a076c00e832902be0ad44c987471d32265a093c127071a488c19285a70329097646d80930316007412e8901132a1c6c192832702be059432c8990970316744c2490183b6062c71986db012600745c08d0f120232bc1bc80d29203076c0c586db0126343c6e686e313261d1c4cb8e4f164a263c2b78e07120219025c0c1db031638cc1c688f712c6359c0ed818b11ee38cc00e928f01a5258e00e858b0b32034a47bc09313211ebe0ed801d06f226142ce816284bb076c0c591c704b91c5676f89a28b270e2c1c48e8284bb236c0c581db003a164c12e871b064a0c9c3d781650d0a196462287148f5f097446d818b0e360c9c00e832502bd09762c988db0126062c0ed8d0f1b9a256412e88f7037e007449581e101a614642e888710f5e01ac68d425d93d20a7c687838d0712055c0ac858512e6275c6c5866f0ad6143412e852c92b3076c4f4874f13da062c0498d0f1b9a254417387cb1a72082c4808195039206cc705898102363a62480c3890342067c6b147cb86b2184c11242e792a2076c4f4874f13da0a7c0498d0f03160e3400e838b126e05840af820f0d1a14fc78485690af226046c5833505ce05b40c483658f96202c1b248f7846a235a2c9c59311ed23fe340842e91ef062c1c688f70cfe313c29f48f7803a43640b18edf134d164e46d818b003a1c6c33e8325064e05941c6853f0b264c1246dc8db120e23fc86c88f691ff006c12c80b511b6241c00e8ed7259a19fc94a890491b7236c04988f903b61d64285890091b7024c47c81db002e0f5425c88db120e1d643a7890112162414780896291b7024c47c84b90316076c1c6838b0d36236c48087511216316c37f8d7091b7024c47c84b925de236c25388fd07b60f3c1c58389175209e47e3844d11fd12e60ed83db079e006c48484b90eaa241c5638fdc860f11344dd412f93c6279c3a389e4812704bc049830712b234440d0801d21392566183812f012625644a68b8112ba169c153837b069206cc4be4b81825e0c1c11388d292b30c1c0978d1088e700741588472928b0074342900a9183487c05d462586323b1a2d3c1a1260910961ee83d5062b0d2c212430780360df41839263062a434c5c04307802e0f541838ff306fd0c1e1be8093003a492a097c09303b60f3c2d388c1176608f41be82d5025e01ec90d831f062e0c1c13b827505220ab431282050c26142c55546258a1615a40ed8a87128a24b44ac896b0ffa2732183c23d1c46076c1ed838b07aa0e247ae837f15560d346398506825f23045d9823d1c460df42d380930316076c1ed838b07aa0e24931831d00e22aac31e812f06fe0d346398508825f0c740388307062a0b541ee83d505220abc09786250b063a02097c07f18d232fc3a38981123a25cc4788909068203040974cbf80360f6c081890712fe254c48d4c6980360f6c08189831216247c4a9c0e7006d23060c5801b118231a430a82af054e254c93180b492a731a430a82a7055e062c2d388c106fa076c0ca894f197e25443a389530c2618f265fc01b1a7931a60c580930b4e23041be801707aa006c043808b069a0dfc75882a718d206544a78cbf12a234f618f80b4997f076c3a98747128a254c26c850898d309ec62d83dd07b60074183831d00e21b6465f48c1846608f41148239117622f45fd9305060a23022d3c5a7002e0ac430a8c688b4f0ac430a801707aa08f42d3837e97670f3c7cd807904660df2104c6870175024e0c582091b9a024c5d98f9b1a7a0c6c6b4831b062e08e49824d3d831608245d9801d1a7a08cc11c895502c134f60c582091b9a21040498bb31f36076c69e8d6991f622ea69ec315063a006c46a88d70e8e236469ac0b5055e3d72642c4d91e252ece104837d079e024c119807903162fec45d4b25871a0e246b4420991a6024e104922f0316024c11e86408127)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97419c80b125da25c411789bd05264a444bf80c70fca3c4c3df813284bb0bd4083801b017626cc135849912fe0cd407386088317041c00d818b158e436405d418b820e006c7ee41139b16062c34b810703b63cec257865506ba343c21182f50eaa024c1c6838b091210b4784897f049a0cd411780b111de0a7430480e7123625e45a68613137a35d4061816f04e21ef408981b317f108be17a8107003625c405a829325221f947a28afb1236063e1ad914683171a5c0ed84af1e760d746878755071610bc76e868f17d23f344b889bd1aea092c1499291066e05bc3f287ef018e246c0c3c35b255103a6226899a81a717144c8409381d2024c0698107003602ec56380b4824f27943ab89c881d34364049c0d30126062c0ed80e9030e08bc173826f024e343c4f48dcd031e149c4ea85c7129e3c8c46a418f9e7625fc16d801b020e0f6c08183890656063c71487dd09b226f421a8db8824f0b9c069818704de25fc117801b020e0f6c08181db024e3a7c48d80e7186e2fac12e868906c909be13782e703b61d5411780e901260e246878b251b160de42b589d718ca35821bcc0e91b950b9e11780d3020e061c07480930316076c1c68389132625d4349824d05ce343c4ca8e6f1b9a2c9433486dd0dc61d4c6c5898b0e2a244c494835b151613642fc861313121cfc6ba864d02de14fc4c689470a1a21ec71e8e5710be10dc3ae42e7812609bc4c9422f8126076c1738993132e1d1c4ca822f06f2024c173822f1326076c4cb8747132a08240698107003645f2117c1db01260b9c4c989970e8e08bc4ca42e783b6034c0c380e9095e0b9c3a7898305b6316c1cc86590d4a38b232cc38d07161bfc911869f195227642b589e0873308bc1bc42e783b612bc049820901a60b9c12e826706c90976069810700360972173c0d3020e062c00d825d0e35061e06981070126062c0ed801b030e08241cc82e7095d0e660ed8093030e082406981070316006c4c989970e8e2654173c6cd05ce2302104c6591ff9061e04981db071a0e2c784818704123cec4c991631329082606981070316006c1738208830f034c08386551d3103a606981070126076c0c38679132626543a38753132e262c32a8e9901a6041c049867903b6061c4ca89930ea6262c3a389970caa062c6878dcd0dc61b74372838912ea1c544898929151618344c4898f0e2e0e0c1c48d831c5236d40748399258d1c5e06981070126061c7b8471592ea039c3dd80748cf3034c08381db030e3cec25786551d321c540c380d3020e024c19586788e2b034c08381db030e3cec257865504d6099c33cc0d3020e076c0c38f3b095e19540498d0f031e4874317892a831f19e43aa897f031e246a33cc981031e2472135c38d07163a5c1358f088cab0f6c00d8103190a03fa257cc1b0eaa1d3c4f64187830e09be257822f83160b9c069809303b609443448beb0036041c1ed81030db608bc4cb89750e9a37341338107079e0e24320807b03ae09bc32a8d871af60fb45788ffe8cab0e0c1c480e9229a38a470583ed0b5e41dc7ff46419b6246e468d422f84a21a245f5874f045e260a257c0d3020e024c0ed801b071202ec05a868725da0de425384af0cb2169e34e86c718b63fba257c989089e262a1bcc0d306cb041c00d80bb061f1a1c1c5842e831f0b6c0c7418781a6041c04981db0036264c093818704bb129c05d80d30126264c0c5825d05cf1a24366830f0e2d09764bf822f85b6099c6d8418787162d3c0c5871b01a6041c1e78dcd030e0c8c03d894f1d5e23ea0c3c107003602ea093c1070036196434e86c718b63fbc3438f3e81a7024c0ed838d0716236c12e8127095e034c0c3822f095a196434e86c718b61bfc7f78945034224aa117c01d1a1e19546258162830f034c257812704ba236c049818b03b60e34117853f0c9a1a1468782e712e227a460d829315a22c947e687eb1b1634e43e681871c0e05644a781b312fe3b3c1aa811f05a5061e0b78389041a2c4c0c38e2b00820eda173c18b03b612bc049822f071a14fc3428d0f024e236c3aa89591e46235a117c0d3095e049c12e88db0126062c0ed801d02c605941b282e70eb20e341c48f39095a0c9c1bc89c9138a08bc2b586791c590d96069801d02ca058c257812704ba236c0ed8365095a0c9c4e587af045e24aa1b2c0d3003a058c25781650126062c0ed82e79a1e08bc32040d3895e049c12e88db0126062c0ed801d1202343c6e685a71c0e0d9417387550dca306c5928d8b0a4e034c4ea856d1c59149e1c692d885cf076c25780930316236c12e81271202169c68782e706421c5446b43658b4e076c09384af0316236c12e89010126343c00e83650d1a09a40b0871511ae076c46d8127095e024c0c5825d1202343c2d3836504d2007434681610e2a149a2d3c18b03b612bc46d825d024e24046e6815b02ae25643aa89d50b8e253a1b2c5690316076c257809311b6097409389011a1e37341c6838b1c0e0a6c2d3815d0af20b9c6c587550dca05b460d894f1e12083c4bf8189066a0d922d3cd0f003a005c0698161015a1c5484485a68e2b08d449545a787120ed46b044af831600742d384af1fd6162e1c6867f0b1614fa257c4af024e097446d818b03b61c542568d710b891c562d380930316076c1c6801d21b2206c0b145a7a51e) (ReplayFast.packedGroup 6 0x9c4060834900360df41bf8309207103060ed874712e21aec34a83db002e0f5400d897f068209c41be80c10636241c0818131126a0ab430b41319c460b8c33a8295052e257c0b5813106fe0d3448d82c386da01d2098c24b04ea0abc47792910fca2a2409887ee852f0a54171824b0696248c30a89dd055e05b447792910fca3d143f780750263030c48d89bd09ae0502060c1db0e8e25fc1388e2312e20b8c1a0867504961aec34a838b071204c44af834b124618544ee827705220ab415780c1040a24d447787e50bf205b4452872b0fde12f40618447137904c60ed874720ce253a060c29104b5014606e804d03b608ac3a389930e4204bc62d801d00a20c5c8e7837d04ba08cc11c868d02c10146153826f03b61d1c4bf890704e20dfc711834d00a2246c47780c1026109c611e88d484df0a9c1a4830506f504c635d838b07120ba409884bd099a10fc4de422b83b603743908aab009a26544f4822b04de26d4138829388b223c2138c3db07aa014463f850884df0374026899503b61c84097826f047a235a137c72118b601344ca822b0d1e0974153837e84bb0f741ed82870692214a115c0dd03b61c84097822b04ba166c740425d83b60374390825c845703740ed87210456097678c8e80845724dc06e89e912e619bc14c804d132a076c390812f071215a411589d71d02160c4ef83b50a1a01048f087c70f92217442b8443110a14a44b085f90b8608a431e422b81ba076c390812f0b1a3a02099c28304ee08f41bf40dd83b6044c06e822b026626c486c826f12e619ec4208c7b0ad209744d3426f83b603741158133136219cc089884118f615a44d1825d9dbe161c0ed89e50d2a1aec4b789d31266276c12582950a1a097493789bb08221e6c3f2885504b61b94294425d88463072115c9e50e92272206ec1130d6e269c11582cf02261adc0ed874901ba08be4ce8133133103760ed874902260ac434a838b0712267442085690b0216644d0892702da43644b4824b052a03744cd8fc724de1f7405f88e3122a0a5c1a38eaa81bb0a540b681db0e92267433886bb082203743cc87cf04b6062416a820714fd0376286869510c61924221824b049a255c4b4897704520c1406e4113809a26440ca8984809b076c02687210e9612bc46f8195134d01361ae81db009a27b41178d0f13d209744eb81130ad215ac5928d8a822701344f681db045e0d744f4829f04ba275c6b08d0f0712044c309826f1aea218c3e783b30b362c4c7034113809a27b40ed822f1e760d744f4829f04ba275c6b08593137e343c1c491431302114c22583b5076623c44da80410b06166c0588d8b1c0e044c4b9426f9a1e17e4309860d1aea362c0b7887a84bb076c1ae822f04ba3582135c5791649097611781db06ba343c1c48c64845f013411789a70b223c62117c04d045e2792099c01b158e1ee409987fa845f01341178597134d08be026887d134e3b7c0c3c01d02c5049e2cb92b2822715b40b682d70d9d01360ed8757022601340c3822f1dee049c7e6864d1eb20972117c18702260134117826b04de065449189a90b263f3432686b90da64b347ac89271332267c471899b12ee268414d816d0ce6030c34c8411049a0cd45e4426f84d6076c1c6838911be26c44e985931d1e19cc4d189bb13b63b7c34c84111dc6143486c896f04962b443f287eb0f36216436e852884d7076c33f92cd0456237c4d888ed0b260c1a0c3c113009a076c0c5826b045e09bc0c388df032a26a20c3c3dd07aa0e242c98c85243a061c35c829304e215ec115861e85270f5478c81950b0e4aaa138c5f91346249c4cc899f133625dc30686730822093432e89a084df3b7c4d481870c9a3d644d1426b83b61d5c137425d84d60972137c127251e09bc12ec25d138608ae115917a84df076c093826b8b2e267212ec519003a45a2117c38b0d0204cc25c842e845717742c54133871612a447f407d871a0e244d08585124d01360ed875506ba241c6878f3b095e01f448d822f009a25fc3698f1306aa3f3426a873d1aea26f430680c71b1605bc25787551d9e0c344b8829315c1013603e81db06ba1d5416e81332252076c12e82bb06ba12bc687838d0712013474783590456253c10f8093002e0f54800808500de002431f80950bba015c2d1422b83b612bc1ae8d0f01260f741e781bf0f96381c10788d5045600246ce863f0bea0cb4161404d86ba343c1ea804c84bb12bc1ae8d0f07aa184c026cd7511aa01340d9894e809b08d4037804c826709341ae81db0eaa3cec257822f00fa246c19c8d0f053a030409987f3044b089430686131b1605bc6ba422582d2076c687838d0712159c6c5816f02da35d47038359044908be0ed8d0f071a0e2434b86991b1626f4306856709aa0a0c3a0413383b61d5403e891b01820ce4257835d1a1e1f0c0c5861302664a020c5c01707aa022a03ec1db095e3cec1ae8d0f06b625e426c8b1f0c26362c6ba816f06b613640ed8755190a25fc16e824d12f2184c5be838915162c7c60189bd00fa33640ed87551d0e26ca03ec0af016623bc5358971018601f2089c1db0eaa0d7400d810705ea062c6878f3b095e195411780b521e202dc135897f066a097448d835b09b22c7c089425d8716039c3048489085d08be08381db03163cec257865505ea1d541c4818f1236)) (q (ReplayFast.packedGroup 6 0xd2c7588459116506560ca88c4827f076c03a874d11aa234c42d813e814b01d400e801700361dfc3bc80a4844322e411088d300ea08e43be88c50b3618fa110c8b900ea0e341c482210b0a1df4862422191720f741ea822106aa128c30d4221884a088415680750ece0dfa110c3dd071a0f541c482390442187c79c84a38b1223121b6c9e70bf6276a1acc1c71b390a2e145827f16510a964ea856f13a101d646b8075054a005c797805d00c20104469926f09460db43c0878306b2165c1558a790cce12bc8b9892d138625ac4c5816d0ada12a2257c2a5002e3cbc02e806111a60db42cb9267118d12a61778fa686db0db446a44a391a60a9400b8f2f00c2233c24cc38908e7160c1d94437871218cc1d9436d86da0a94797801d0036005c936805d24de113c464436d854a005c797805d24de01d403088d307121e1c63283b30ad20db4461807511ae0a8c15280171e5e017446988c9119a10dc5ae8643116910de17a87450cd21a9c44688810ede23646b68453118e22cc79280b1117d0eee5108e14874f24d42b5892e87330e2c347842e86f30f741e785ed02ba17ca1b6c2a51171065e0b6819686cb0c6c1ee83cf0be625521acc67f002e018402e859114f10d561ee801707aa006c1c48b49168a186a19fc0710e8a0e341c4896f13c63c942b48f39067d0d1e4a682f912dd0d0e06e89ba8683278c19fc9db0ad6274a19ec0091c910a9615288d2867305cc2c48562866f09e414481b084df3af4137845908ae272a137c8e904de23ba161c33711ce0b0c4724337866e0b0c22889ac866f26dc22b89aa865b1e0c3b88317861a0b3e18b82cf136e116c4de431791d223bc22788e6861b0f6c1c583d5071210fc7e380d509d10c1e1c5838901aa111a173c6750cd225c2167c45308a2272a161c44d089223a2152c2a51bfd0aa63d189a0854f17ec3934297803a005c00d8296854b166c4624297a0f249b2026c04d00e22652028c07100a227b2148c4c5138109c61ef8f8082230a04088425d869e0972137c4551d6d09ae0e0903c849708f4251422b8d3a1582112c3e7256d08060488ce483eb0bcc57e41338f0e04ca0c7c0250725014e3a4805283170c9c3e0416b8efe2f4201cc201007104fe33e8d768263106c583403f87f600fa038c6db00e104be23b92fa82270f4470e411184f24472073c1cb027d031e1e990ca818304242b940bf838e42a203ac8d700e301d40ed80bf00e2335c060823d018d030600e80c100ea076c05f807119ae2aac6b78f5d054e057a063c01d002e006c46a875324d9030603a81db017e01c4555834f19ae006c1199263196634d2038c0c700ea0304157861500e20e241dd8017003a0ecc2c1817d076a015c284838b1d12316c02888d90d3a0d3c26c8031051d0306063807500a2006c073811106fa030413783090169030602880750182039c063811102560f6c00d8983020a254c485818b0696044a073c017018204ac1ea8075018e01c409780e7011504be6b78017071205aa060c071018e01d400b8389018204c46b7812f02d708f4450412f8caa0df407392630612047c2b2812e82630304028891f02761422060c0c7017e01d402880c113d623cc48f834d0222388c0a084d708a62702089c07506fe0ab400e91cf24c6057a088c23d11b1030603880c700ea005c1c48d6f022604441a780c11c46039c9319141025f243448781b31221044e03a80c700e2006c08983a71eb9044e6b780170712044611e805d076e22dc317921c818f01c41c483b5018e23b4038805711a5031e063805113ce164c9c640dd88a623b2063c0bf13c501c64d180bf00ea076c0388d6f1d0101c605f8075018e0374493826b134a26841518e2b118a08f40388f5d06fa039c4a182a705aa255c3fe896881cf3d7413b834f22dd037605f8e8103b5031e02889a9017e01d41c68389018e09dc57780dd002e01d406382af00c6024c4628071012a0aa481240dd80ea0a9c1488233047a08a41b78ecf117222ec45e88bf1efe1ff205fc07500a20ac405f81951352031e7ae823d118902fe03a89a31dbe11ca03ac11303b601344c987531316142402681db13261d4c4c5807512ce0a641258051132e135426c89891226031c4ba86bf05c602fc22988e0818f031c02689930d26076c6878051132e0e341c586d31e12450c7e685f90c1a35d46c5834302de1fd443091db089626343458986817f0134028899703b6264c3a9898b09aa262426c80bf015e459205fc04d1226264c03a8967053219d416188f880eb0144026899703b60e341c590d913261d4c4c580dd01ce3c2405f84d900e902fe026838b071a01444cb80e71e1225d412690d9132619a40ed875313160374737869d04a23fbc35c86550d26343c0498111122624a41ad818f0bf2184c306814111c235d46c580bf054a0cf40b787f90a0e07d44518489040e1bcc2e1800882230e2c1c68051009a265c0738f0921b2264c0ed875313160374095807481cf013486c899303b61d4c4c580dd07b60f3c347900281bb013402889970166261c4c98593220101d6026891312ea1afc47c8e6f00ea039c3ff88010fd21ef40888499130e037447080b112ce0a6494840dd867e0934028804d132e076c6878225243103061a78f3080a301340ed872101ba2aac097822b0e8e264c02881db0e8e) (ReplayFast.packedGroup 6 0xa4c4da423381d201d4263823304dd09768a48446846702dc00d80b900a21e0c34d83dd07b609443418fef0db20c14119423780363952119c2b100ea007400d8c8301721a0c1bc852904ba0ddc11b823102c108a61c6838906823ce4542420987160e2425c8ebd04de272c2248e891379076e1c68e948317263c16d897a824f164407440d380b208dc0d840b780ea006c1c480e9046602dc114818b03b608240698597024e0edc43e9090831702dc11980e900ea136402b818b0e0e0a1a0c5c0e9046602dc187822906ce01d426c80590cfa14a48cb85670dee062a294c38d0b2214fa256c2530d9a159a187c0e907120c3c1da42a5854a15c42b689dc863b1a14294430f81d202dc03a80570eea0c3a114c229063e316c18e837d027e2ca4004431d87121594074422981d2006c11484cd063a1a6c05a83110dee436218ec0b701d21334187c233062d08a607480750712131405b8233050d062e02b8286816f03a400d84cd084a02dc03a830f23f608a403784ad064604a40c5877b02ae1a2412883db02ba2a1418e8b290e3a4d7409d8504863b4664636418b861e03a48fd8229084a133411980750036076c05b818b063a35522b0c56100e908a600d822901d2133421280b68ac3166c7da4529871a14a2114d2890eee1dec18780e9071208a433083b4845309441ee83cf165217c429c815b045231b2187c561095a03a4266801b061e02e22b9c07507120ecc1da80590b3d159e34d867d1fdd0c7618e922e8acb02441da44d5927a25d426a89648ac708f41be432780ea0c9c199456181d2149e00d84af899a02d2119c0e9071212bc119828104e63d34266926b0ca6129c16744d987120ed2266c075098f0e2426244af81d201d41c484af098b015c1da44af8d3a1b1c1888c1c89533c6407444a38cea2b4460086ee88af40ac6da44558a4e4c12221c787065909f613e825c86cf13143c881da852b0a54367429186ce273c148891e86cf0d9c48c84c3122d0d9e26384cd136d0c861bf804c86230e341c584d886170c84199429b80ea1b4c767927b00fe0c4211dc68517d505ae62d829a81d3268c62d816b01d2014c11d829b8ed2128c026423b81d208e611c899c80a726144ce89a900a608e64d29095133a0e2422a899925da42ca029c75103b6007400b801b0eea269c02982f505de16944b480ad11c602cc22b899880a71d440ed8775134e014c4568f1b1152220435d8ea11332471414d829d124e238c2cc926680a749fc02984bd09862454183899a82d703a40b5823904760d3c3b38eb118b612bc5f5423b82d603a44ce89a913461df40ed874d2516269211cc16b00ea089c118895712860c2c0d9897682d7269c038816b0ee2268a0b5c9a700e203a44ce830d219e1e0c4d140e9934603a4493807d06ce26940b587450f0e1dec3b78985134e26a435d823b0b1e08be0ca82a70472255a0b5c0e9124e0d9c4d28c5b03b601c44d3816b130a1d3c4d48beb0d0e08ba1b3c781251d065603887450cd20e341c588a9110206544cc868b085e3bd424485c30dd908e603a838b071208e493f423b853e01c43a286a300ea0e2c1c4899f0f4612a4445885d114a110c93f8957047312f421f807f1336133448a416b8ef60e341c4858500ea08ec1be850b218a1c4c31e40e981d2269411c820702d60d9c4d3877b03b615844c2837d0a161c4c00445618e9e08344d48f0112ad0d9e07489a5133e0e2c1c480710e8a1e1c3b7929b130a26a4445820d10ba22944ab927f124612f44d0843f10ca2eb20b5c16b134e01c43c38985041a083c4ab8943124626840ae856f157a25a211cc0e9134a0a8c00e8017003608e40b589a700e21e1c3b7898513520d9c2d2822f08e70e2c3458aac86cf0cec35d80710e8a19a41c682f506ce202c404888f11021a9c6b686ef0ad226642e18ef482d701d462d83cf0ef61a142ec81db17d626a43a78985047a05ac1eb923d06f908e607489a5133e08e42398425134d11ce151801d002e006c03887450f0e1dbc94d8985135222545ae833b1e3625a41b380b305ea169211cc0e9134a08be4cc81958896116477f40e989da0e2c1c48781045e01c44d392ef1d66238c13c8fc701d101d6469819500ea08e4462407588e601d211cc8d307120ecc00b83b524ae49bc11c45298bb2163429f4339871a0e2419c44d984a21a2433244d585d624fa14bc6c70cfa42b2143c30d061e0b0a052c31312f901d646980a503b601d43ba82968473235436a88c6814b029414388c30472232a262c8f713210a1e03a867d050e232a25cc26f1d7a49bc22a8938895f1a1c33e826e895319ac2b586a6850f029446180750ea2169c46c42398eb2235209fc27b050e0dda052c075014a1df446940a580ea316c052868717d6236409f82391195128e33e8bea88e701d4212c38b153908e603a838b153a029605288c684671a1c5f54229871a0e2c7c58a850d3e08843428f0c84430e341c483550abd029600e801700360294110926d00ea1b1c34e838d0716316c332867d20f1088603a80a51de62324469819508962352052c8d911a601d41c680a50d0a17647ad853e814b029409f88cb032a23541108389119a23142b88229117a08cc2218473119d08ce11488bd032a235411088cd00ea218c3e78d6b117608cc18e8a7e845302940ca88d50452))) (q (q (ReplayFast.packedGroup 6 0x1648618d0083130074783407d803a014c2b08f0680f7014c00e81bf00fa041403d8189045e23720c4c04d1b9901ee03e8195037e04142a0804d01260e341c581890466167c03d8cab195a1be46de81a1078901ee0e281bf003a4d8c0b281a100f607246ce423380fa06fc029801d045f15840b041958a82014c1a082a50ac20e9a0c4c1bf00a60134049838d003a0e2c1c48ca9194e397437c8e2d039e385494383b6820b013404983dd079e17d42f88c750c5218cc5948d7d195101f60df8053009a024c1ee83cf00fa062403e810502fe06fc029804d01260e2c18e86f51c32387c29c8ca91f71062621b85f280fb04140bf81bf003a062484e807c80f706fc0268093079e0e341c586f9064a32b403d81cb185506260df81db13c501f60df810502fe4c1470f81db00fa05b402680930e8a0a8c0c487cf112a1a9c3368669032a08ec4d880b1084a0c5a0cac1bf009a26d41cc919f17f506260df817f08aa076c0c48b5b040e33dc4ae89910696353a082c1bf020a06540edc0530ac2163422a419580a601d449985951f69041608281bf00a6013404983dd079e04f42f989330b2a329c6548b2882d7013404987091926325c594413d80a6013421b8092820b06fc029804d012601f421b80d38ad2013404983dd079e0e341c583d51c3217cc342870902b6034c5dd835516521d9c78484d51925034e02680930e120a2c2b4805300ea35f47188b2904a609cc06984d480fb15a40df805300ea115402c83bc80a7268c0268093027a01f43c1805280fb268c1c6838902d616140828569055201f42ec81da80fb05ac4d1817f020a15a41c683890b0a0aa44d2813d135201f402680930e8a269c35d82390f0e08bc4c2416b82d604142b489a3009a024c3a28389124e269471585711342267c4918b25107a255c4d485f90c520d140ed89a70d7606548e5416b93460134049878302d6014e3c08052846311845b4413d9346013404987690ede08e2082c04d0712370c6e58105027a37241838864827b041402689a3012637143198dcd0c5a373c1c1813d09da14042078dc710664e6409d8036827b041402689a301260e241ed838b07aa04f47e384e5133a1da48674105809a268c04986331b9a18b46e785ab0712370c1fa8dc50c72367c1ed801707aa022c0f582311ec2041411984e90e42173a119c04d0712370c1fa8c4d1892268c049874507b60f5427687810ede1e1c280840f09d641646e3883308622614640881d073624544d288e3053e2c6c2a38c15100d04161c189a3009a024c3168dcf1b8a18cc6e685ab0712370c1fa823110520f5400b808b03d6041411985bf081d08c61ea801713460134049862d1b9e37143198dcd011607ac1c48dc307ea0f6c41a925b081613b41184233809a37241c583890992132c8294231809a37241ea80171346024c3168dcf1b8a18cc6e685ab011607ac1c48dc307ea0e0c118840f123220d441d882910f2132c8234231809a37241ea80171346024c31c862d1b9e18cc6e685ab011607ac1c58389020a08c412e8290846301341c48dc31b9e0fd41c1872110ea180a082c04d1b920f6c00d84bf08da130448f80370e860412028c0511321049e1b6895c81d31bdc7f740dd81ba278a05bc72f1f8e0a047f7404d816e0f3c1ee8127009a17b4074866109b1087610e8350832f0fb47aa918d073d0146106895c809b0e2407483b3016e014402686390c660022093c4a9024e163407441278952065c09380b700a20134074879313c613342c98342832f12a405b8051009a049c3c540719266065c4ed4051846209bc03880e900a213341964231816e01440748233003608f425783cf07ba02dc119827d0d1617b4028823d003a059403a823106360cca13ec0b704660144137807104fa1e2434e83db079e0e2c1c4842f096e02bc62d8fef0e5e10fc167427d84de01c40288233016e0f741ed83cf07161a6c340876d04fa10bc25b81250232316c7e88fee84df02dc13789e913ca08cc15887830f7109be05b8051139a0e2c1c48287137e3a24137428780a202dc22789cc84df116c478423d87b60f3c099c0b3096e0e62028c233016e0e2c1c48ad501d2133411e8399026627a44788453137e164c21f850100a104ce1198ad501d202dc1c4807507660ed402080590266278c11980e907160e2411e839900e2140421f80b700ea0ecc1da804100b204cc2668342847b02dc074838900ea0ecc1da804100b204cc4b780b704662b54074838900ea0ecc1da804100b204cc11e828704de08c41a3428793c601c43a28389076615a4792426f816e08cc56a80e9071201d41d983b500820164099823d00e21d14173856905f60be41378299246509be03a80b707ba0f3c483894f08e601bc2f683d6847b0e2403a83b3076a010402c89e5026715a403a823d0f0e04cc2c1858d1c460df4038805113be275c5f782d5126e05b414a897284670c2411980b7061e0a1c1378070861f13340744309846602dc03a801b0eda01c41908227046225844a8830f21b202ec18481b313010c863b682b1069e0c82143c28713d10c3e1a782b10eda0dea137c77304dd05c60b8861e860b0c144da8909092a2732182ca83092623f2149c07507ba0f3c11e82310be508de00d80b9046e353a119c233016e01443c280e9099a1e1c29589e2850f) (ReplayFast.packedGroup 6 0x1aa403d801d13762724228844911da02c44d8407b80361a6c026809307160e2421f80b7061901c600d805300ea0e2402c859d0771007600d8053003a16440b140438036014c02680930ef219f402185f7232e006c029804d01261ddc3b0830d0d3601d41c480e9098a0b0a021c01b0cfa12b434d8053009a024c29486f502d6179c18884d48037014c1ee83cf071201ec038801b008617b42be83b28087006c03d804d01260e341c486290c66157a00dc071003601ec029804d0126010c21b8792808701ec029804d012610dc0218053099a23ac4ee801b00e20134049878b0b26114c4dc4071803601ec021816b00e2263c03e825104a625b416b897a80fb010c038807d138a01ec02680930e020f6c1ea8b2917d61a847d589e11372130c652407d808601c44ee807b009a024c2128c75135e2ca4350844b137101c603d804d01261a7c63a8b28803701ec026809300361dfc383807d0d3e01c203ec04d0126006c3b3807b0e0e1dfc3be807500fa089c093823904662ca203ec04d0126006c03d87090e0e1dfc09f807184722ca200dc07b009a024c1ee83cf00fa1dc42f985ed01ba006c0ac8f8a803701f41e783dd00f6013404987710bda0de4069834f0d3a0a4c029838d002e006c1c483390abe2d14396827f1fde01c408280a481bb01f41e783dd00f6013404987710bda0de4069834f0ee61a74149805307b60e341c48ca701ba0ce42af872d1fde01c42588e4f060a04161b28fed046d037603d804d012601f43b88379069e0a4c021838d0716277c4b680dd05aa0b8c7f6897b1e1201c411b40dd8086277402680930e8a01ec03e877106f225b4608888d0fce0a644ef866904b5034e03d85c30086014c02680930e8a0e341c585690a6e15f478489dd13be25b44bd86bf05c62f0203ec053099a01ec026809300fa0de4319805080fb01ec026809307ba0f3c00d8c1d00a218cc2f6878908e602d203dc05300f61264026807b00ea010c1c4807d129208d40698e0f1c220fb4638840919f220cc40e839f000202348c08d2e81a7010c06989df00f6014c026807501260f6c1e7838901ba1e1c4e28105120612dc24b8e3b1c8631c467f80570659041602680930f0e01d403e894900a601bc125832c81bb010c4ee80d313be19a403a807b00fa252411a80530ac224c402680930e8a263c106895b01ba1dbc14d8613138a25ec31d82dd0d7e15a42c6929913a222345ae888112da1bc424b830b12050376021898f13be2774029856112620a8c02680930e8a0e244f0833b01ba0bd41b4880b18ca223c94d89d081bb01d44a4804d0712240c0378dc51b862adc68d40d380ea01ec021807d129208d44ee80530ac224c4151804d01261d1418e87630efa27444f0929b112a3c6c06983271205034e4c7833b009a024c3a28bed06d6062c106831312b501f60298561003a06fc0ed816080f7010c029807b0672276a03dc07b0086014c06e807d190d01ee03e804d01260e341c4822f08aa2a1403d80d319524c1454c855f04421cb418840d38086276a03ec05307120ecc03a804300fa0164069818701bb15f44ed40d38462057402983890ae60ed434f80d3009a0e246e140d387da014c03a80570086034c27684071066207406e839a81a709441ed83cf041203a4099407b809a08a472e40438086055c09e807b00a60134049874507ba0f3c1c480d30312253c4a881050be6056c334858d12420edc0b682a325320104794418981a6055c0268093031218a431b86330bba397c1dd8e47009a0f748db8835203a1f4c112845d1a91062609e837902af04f41288541009a024c02180d3165232a43198539020a055c2cf413d808606340c48541009a024c03a83dd07aa1c1c3808709027a08e45948beb177632c47c48195024d0626029801b084a06220cac227027d0636052810700f60134049807507120634037804301a606543198e471c7a2adc6a441958086034c0268dcb079e0f74357418d8086014c1ee83cf0be615849824043809a010c6e640d3832a01ec2a0805301a615842ee8e7481a7065406981591c310296293805280e30f741e786870d1617b2028c3890766014a021c0530712010c63285410086278c03d894d02ba056470c893302da25bc02680930e8a304444987cd1116229442e82990a323c94038818d040e010411d86db0ba221c43f1823d1322014416b80a4847b150402680930e8a0d743b3821313ce0db415386470a9508ee4b7807513ca0bec482806f0129062626680b880fb136402940438312014c1c483b5009a08ec6cf805300ea015c026823b00fa01ec11e825d04de010c54b8dc48087170c1c48075008602347cb804d05ea37143088d1a84df013403e8db084bb01342218092847b08f402680930c5a01346e7423d832a01346e5423b80a6158403a801d1ced08c60268dc4831315040c4422f80a63ed403a40e9809a024c1c5868701d210ba03ec19500fa08c411742398ca60822119c04d07ba0f545dd8cb0845f013404982d500f61d144f1894d064608ba118c04d01261c2c1ed838d07060e2c1ea8c5b0ef61be46548ca11f56328c3168ca5196213c4118422f9e4a25ba0c4c57300a501f603e8a9905aa065403d8541009a024c3a281890b3e055c19f89e91e4a25ca0c4ca9903c2014c0268075071238f46a4818902fe)) (q (ReplayFast.packedGroup 6 0x36c423380370236459a093c3e7228a0312082d1fd1b9103160628105022700246cf40e988ea4682062c029018a0414074802d07da044c0968dcd189a312444c85ab24c231c48d98835106636c42a28f61103a073c2e591ef058219c437084330a59044e0898ba7030a373444c9261172620d441d8db1000a3d843e987e1038a3ffc8f882dd042d044e1f68387025a37346268c49113231c441a88331ec21f4c40e81c50b5e3ffc756915b167647bc35e86710a1a1052082c0c5005204146cf90271a2e008401683ed11321edc8c0889d25c620d441b817f037e041c28c9010820b041401480e981d2226492a8c6f1a35041681380c58052031408981271a2e04146d2412787da0e1c57c889918e220d441d8833106e1a5c80e8f610fa61f8440e87a11f7e47bc60f8d210266001409e8d410b5e049c7ff8ead22aa06dc8ad821700921ba436f850d03de118c14e80c30fe104f61c385ab19024e6494f8d19006e426c6914133913220d480e8fbf1a42307c1f688330fa631c40208095070e1edc0938387273200dc6a0912d23ae348c15d8a7a822700a40628112824f456c2318f6122b63ffc75684650265044e08983ed024e4ae46cf412782260fb41c38127027a008c6e68899106a3d842d7819922b647f46d884671b92426c01b413d8bf20fb41c387b7113231c441a8f61102641a46248dcd22b63ffc756846508c604ce374865c824f044c1c38899106a20ec4198f610fa61f840998023024d04ce44c88351ec2044c3db817f18de3e346e68dcf166a320406d8c3d1b61049e6e68dcf0b564e6464081c503e206e47ff80371b62084c15d86db03c2046c61341138012371a082c02107da35948fa90751ed220dc7fa81bf0f42041c08780451b39031601480c50226041401480c5022600a4074835f24aa346a089cd211ece3692082cd17036a367a074c0210046346a06ed04f1a35031606280290f6a03740748003004643d444c8797022a20d46d880370f6603c2074c7b501ba03a41af8d9e81d32e4c1af8dca81bb371c5d38dee818b00a401680c501ba03a40118dcf2366372a074c35f1b9e367c1e38dca81bb371c6f98def215e3692062c029018a037400180231b9e367c87a8797022a36c4816803681bb079401480dd01d2373c6cf8539109503a6014835f0189037606283e706be373c6cf91b7106a07048908db108ce03a2062c3ed0faa371a04bc6e309fa3ef420540478dd617343e88af080573f141b18fae805301046e180230052347401580a71bb6076402383b7012e18ac2dc8b53038e36cc9a08dd523da13e4214900707de06440838896812f00ac04b8ddc81172dec045909c808f00ac6e180291a3a029c6ed81d90342439c62385390c6a1f1404b8ddd03fe45c4120834f0ece1892015c0291a3a370c62b8041047e368404a92cb203a20d48db8ddd020a376400481b5219a3752014c23f0052025c0478ddd1dde376c06e80c48053370c0118133005237643da9347024e3772014c0171b86008c62b823f02660f9c0f280291d7e00ac41a840907de375c60b81131baa3f146ef402b88be16e487a810703ca0f9c4248813072614642f882250c521b6c2528ddf1baa13f424f40299b4206146e18023070a315462893471bba10249718e1b106a20ec41b85230a3a1f4c3f087a12042011c0058029005607c42da81bd10520854362833508260a743f841338012370a093c5c3070a31546288da1236e20d441d92e31c3621e433b81f10b6a492441486030a1a104c36090b0820b070c7d8901d106a06147688409203e07ac1f587de81d3326c01b40d3906a3d840cc40c58b5e2b9404781d70112370c7768dd8812f03bc08280e9011e16d404b8dd91dde370c7768dda812f03bc6e1810501d2008c0eb808f01a603bc5ac8ddb012e146476d81a1079a03140434105820a03bc04780dc820b17e483580ef236e20d480e8ff5020e204c07481bf0042071c6d9883f1b8503a62fc925120d5034e06980ef0b6a2b940ff80b7268e07ec0fb8dc3070a008c06e8eef1db6376c1f280971ea237548fe85191bb233046eb8aa91bbe08641d0824881bb3bbc6ed81c9191a36ca069c1ff016e034c0eb906a81a706fc92840b7812246b467a40b18806189c2dc8c4703fe07640d0862104821b1c6fb87671e3d029600b8f7a812716d40f8887514dd022e0b9857f1e2901f638383e320a206fc64484bb07be172203dc41b083a43cc8d140758d1621b2038c74b0e9e298a029c3e325a60982028c017164e421c39f404d87da48c2019c03302f9010e01d91cd07fa07ac85b83ae803b2d845af856d1611006e17784a2802f006c029804d01260f741e7838b0712010c00e8781076616442f68051097a10fc00b8f571c7d005e028804d0126006c00e878107ba1dac1ea805307120ecc2c3861b09da0e0c00b84351c8238e44f384c916d10146026809300360074029838907661aa41c58051085e14046e4405180a20134049801b003a1e0402984cd11da11344d84051809a024c00d801d0f020f74029838907660f3c02185910bda373400bc04d0126006c00e878107ba1dac1ea8053071201d41d985870c361aa42c880430d360f6c1c58017153201443ee8fc705020a247f786d9043a022a028c01b003a0134049878113750076038801b00a6013404980510b2e) (q (ReplayFast.packedGroup 6 0x8de127823683bf11ac0ef429f83c60a7a125c3e30c52092a153c4670e050a2e2de828a854b16d43d542a3821236e214fc62916010a762818a568537074430842999a5a20d214ac60b030d0a4e7268bf485230e5c000428b88fe061a143d09b0cae120409d910c8503078c974427d8d3a026c7108ecf1e124c7420c8f0a84df0d6c8b842618276195c04d8c8f003e051c1a8425d8b6a45fa12dc2090cc109361ff84751f560f940de85c10246191489e424b8b7242e2124cfc31c6a456495d424584ee05e211ec3e5047711d420081868473175c56d422d810608b211bc24d037508d60f8915483bf16dc41441b587ce077c0478079202d04161ff8bbb1d76061a014c08d22bd0006000802919d20244000802919d204143308dc2820b00046d081051a3a070c0da8dd5046e08246eb83ef046908de08280011a3a070c9a38235a64a370a0dac105000234740da8dc2846718ac0ee86fd237d08c6310807f241d005e00b8548845f005c7364229802e1752110c01716e5087600b908282f3005c0bc40d7802e035a10dc0171d7d085600b84448413005c60b41fb802e153a0fbc017222907be00b936483cf005c87141db802e3e4a0e9c0170d9106f600b91ba836f005c8b64197802e3ae20cac01709b5064600b8e92830f005c1f04173802e3a7206ec0171d09007e00b801e818b042c01b40b78e621412000c0290002031406e80a7016d037600080c501ba1e9c6cf81c305aa0fb41c388991eea184441a80050fa63d847ff886f22b6454c8f8849103de182206ec3ed070e1e9c6d881d31132184441a8107186246e2062c0010b8604140148cc50cc2346a001c2bb057e446401b4001805200040c380010052000c05bc09119cd013624091951f6d000e0268001000602dc0cf84271d9102de01480b70c5616e49a08ced004a2ed40ff84030a82188439084d119de4cf484d9349006e3d547b2806680032bdc01481050006013406283ed00020f8c38981731b3e03746cf81c30c22041c0f1826722d621fc10d833082e7303c0df8b2e80030fb40b98d9f1b8e070c3088f750216000401b8b972136372209ec1e3160903761f68dcf01ba00048d9813d1b9503166718f7319cd013600181051a4e013400b8105184a00a4662823f03c603142dc819107c62ec429e8535186506460828029198a34841338a27113220cc40e88351026078c0628029020a331401790851a3630941f6823f076647b42148fa300020e3c5cb839d0a32348c2188167223e00c4101905e818b34a41f68409027a34942a180c4827b099c5134003820a00a40018ce71b9a36c40488d1b1b3e06446e7801703860fb409e8dc707c63afc23d91b90c2104f60e1810f00d6407441a813c8323367c68d818da36e20d40c4d01d0fa61172001c003031202440149221165d02de01480b68317108c02980368313009492a8d9d038e2cba0b9c02507da413c078c1731b49000e08280031a4d031669485751a2d000e0828029198a0244001404d805204140488cc48007005c0828d191a2e000c0268d290b720f8c612823f219a100c75f923f08ee11e401b82d11f720afc0628629217503160828d171a3234ac1be836307662e8a026c3ed081220d43e9802b84d62afc17f80368007041469081051a2e041468c83ed0382062469485b90806000c6928899106a20ec41988130fc220740158d2b0c520d7c000839f009a10a41c7404d8a8215b4853861e8057226441d8851106a204c37384fd06c600ac3af85710ade0e4c000804c8007100c2dc8d1907da189c8f691f509f2000400188351066065c3d9881d0a8203c4811861b006e0314691418987da102441a87d30382314c8f64187812233ca040c017247e020438f4173836a345a0b6c301106105ae1b185091799049e0f29258801f16d40f881c1205a119c0079018820b00a40828091011e049c01481050122023c05b8a1719e63ecc674816b0d9633920b5c5af07da0e1c9c08037027633bc9568867033105668ad9200820b0564772810502d6478c0f590c1025605640b692d1001237346e18d9f1b8e07142d7838707da47f46e48ea3006e119c8a787f72326219c24b85cc82db05ac0b690451b3d05b60b5816d208a370a0b6c10502d605641c383ed02da3a8c0b980091b9a371c6d88dc90b5e0664230907682e7005c86083e71d7e03e403b416d87da05ac0ac803702da3bbc8228dcd1b62071409f416da08a371a0b5c1590052339c777800882b30414014808d19c6339c00482f70f2e005c014808d19ca07041f38ebf006e0afc3da81e5076e2ce40abc6d705a104fe0079380824f3b946764105827e170c0048127268e00a46e18dcf19ce3b946e385ab070e055c01b8ea30209055e9c08c8d1b6104fe0938029027e3bbc8228dcc827f3bbc679412780520234093902519cd049e014808d19c633d46749347011a07942da8387081220d43e99121024e33b475a925919ca04b61358036824f119c5b64089883e3ee203cc403011e18bc044807907a62eea062cecf0cad01163b391bc805300a41f680c5024e346c44e9183020e06fc0e38db1008a1e848e04127825a00a208dd11f03cd02c605890e6818b046c61780c48237049c062811b005104f61f691f48267075c0ff808f0806091208dc3ed070e226441a8f61025a371c6e6819922b6) (ReplayFast.packedGroup 6 0x4e1a055c0ab1e9e395c7658e4e815735747658d568067036412880ab04c60fec2dc8bbb02e2006404c828f224e417c2ae803282e30364131825107f616e45dd8acf0a2e007c00b8355029a17bc18690ef1fb20aac1b291a882d30a3c1de803e815716e41fd824101b209441318151012a02aa0a8c33702e206c2055c0d904c609441fd85b91776145c2e185f902a2026404d80ab051e3f644ff81690aba280c502867723ba1e320a8c26304a22b3c00f8151061a0e2206cc0d90b720fec14140d987f616e45dd80d906d30cd40c981a3225e192c068c03501a10cd68cb81630032051c05a905b2211036606c83fb066a059c8858163037e21ac1de842306ea2c746a88bf91c8d03662dc83fb01b20a0e1c1827505060a141208369006a080a1ccc0a507110e5e4fb89f9141627ec53386bf09450e3e4118dc0871b2b74571845314d10e2e1fd83830e720d7a1c4cfd9140d0e0e1ad83570c410da60d88163003220820b8ce9b02e1043e08783691ab5043e08781091b310d463c98dc109ee2f4a07eca6715722ad455d880d1565036611f83fb0b722eec07e8335006a417c068c09901a2038499380d8866b090404a8a071fb2026c05a90e51de103f611f83fb0b722eec120910b02c600640a3886b1dba0c9419a80fd0cc6040c1de81311f0d0cd67ec8383066a0d421c1d327051e0cd682d8095066909be5f38d1e83fb18ac1fd81fd04de3d7a07fd0d101fd01d676e807506790de69aa80d886eb43e419e436d8bca0dae0e98f2c86d3043468a43678c5607f48b887331e390d965478aeb15e90d866dc8dc109ee0be21a3c815068d0d7e1fd861b074a13aa0fcc01300320264903815f04c60a3c0fc905c86ab43941a8c28f06972b3c06883ab00620ef21a3c0b523b2059c05d819f1df60cf61de83aa83eb0cf459f81f5172a0b7c5d74345a6aa3e1a1a1c09b061a383476e80ba833b06745678190868340a47fc8fe6867f3a44211833b86760fbc7658407106a204c1c78dc6867b0d745c68b3e8677348c5f38dc88673026c83080ba866b0ef44fe43339f5207da188d2f9159e3e1a186c09b04da098c868910321fa2b3c0fb85ee848318ac1fd809103fe3d7c8b8835b06660c4431583fb03fe45c47af8091061901160ff8f5f0c560fec8b88091061a0d6c0ec8141043a4c9c0aa814d0bde0114120433398ee0fec2dc862b1776316c0ff8f5f206e07640ce824106ea45c41ad8f83026a2fbc09d873f1dba0a4a196c70f0be90c9e3878664864b3b3c93c82cc86470ef47c34321a7124d641fd855d0c1e046a18ec11525390c6e86890f2862f284450982d714290c4e04a82fe861f0fec3158e1307c607fc826830f1ebe45c41ad831182820354576430f8c560fec0ff821b1ebe137c8b8430d89c22bb2185c4e1075d0c2621884ce860b348c3988d2a85ff0efc04242c18902483c767810084b7123c14741cd88b2293a0d3c1e3260102c60e98f1e80a31bf4243404188ce042c581402d805a316c315805100820f8c16040518b72424c1f180b0805b00b43da90270081013e7778c21187e013c0ed402d8522347c1878397034e0ecc185802d061a0f8c0328291005e086c12d847708f610fc0f78051037a39440d5837d0a123d3c5e184491789069e016830d0c4e2f8c0d390cc837b0f8c10d8479049618a429a853d186901461f1821b08f211dc03285b90e26078c12787db0be63ee40288304805b0a446d1829119d60c4417f8291037a00b46f28291201e431c3cf81bf039a174c3898db4805b00b41f182910b72170c2fc85690c4e2c646da81cd061106f618882ff07c60a442dc83131c8e403c3ce881d254e06f2189cca118ea43320dec1bd1c890c467e9830f85223712186c30d0615069e34f869b034e2a02186c2911b8a3f4c17f4309a416430c8758bf90f4a1ea40c08677103a1e843c690b525ad0bfe1488de0820b0f442f6408b845e0412020c39706120a4417f8e25176a14540ec808b0081019e033803685ff0c3418780418c560a446da85c300820e5c0ec809105fd0c3e2e1804105220c346da810f06123d24708430d86120c2c0ee8397176a1454045430b8522368a184c2911bc2170c02081c3052237142e193230081021e0f1826709e90146201861300a2021a182c27b0d3632f45ef861521f50c0641c820f17b63bf45ee4297814a04a20dac7652379010602082911bcd010602081b5052d06ae0d58db4852f16e42018291072e0c041f387971dde079410d808d154a0edc1828bbb0be246fc29e85351af2074c33282970832106c5a543059b6a18a42b18b41035706ac6d142938172415414943018522347a020c041036a0e5c14881ff0122354c0478fb322ce0edc6468a1f158a28c20dac29118b606d468f404185220cf414880410f2e36d40e08da2808306fc1488d331a8e35440e08db504ce0c04020802d060a2e7428c8423252e059c81481471de10c06148830119950146201861300a20d6c7e74307843608bc5224305804641ec3d843019a3e41146e242ff838e0edc5a9419b83aa066a17dc1c318c50b3e0ea82ce85f3156456542f5941a083c51d42e787c64b4a168c42d22490b2638c931d059234da167d09d024a099c43542c386c247c2160d0a1242a14f429a86fb18690aa6389812503c6099c197833106920b4a127c1e31761))))) (q (q (q (ReplayFast.packedGroup 6 0x6c28b80170a7a0fec2dc8bbb0bca083a07bc203058207d4106801b01ee04a2160c20326b6083400d83fb0b720b0408d80f781ee22c2160cdb5020e0fec2dc8bbb002e14f4120935d02520e0c07a90e50cae0414282842306a229e4149427d815207da101c01b07f616e45dd80170a7a146428b81bf0bd2080c107c31b0251006e120801b041e08a613185b907f60c541bb420f802e006c0ad827d04822a94160820d04523d0c10782cd859a0b5c17882e5145d0b5e50982db14290b364fc89f505b227ea114c0170036056c13e8241154a0b0410683fb0b72046c10782fd13f227ec16e8a0a841f083c6ce401b84fa090455283fb0b722eec00b85170036065c0af801500ea21aa0cbcb21055a054200dc01704fa090455283fb0b722eec00d85e502fa074c7dc417d813a02ec20c82288037005c13e8241041a006c0be82ed032e27ec17589f682fb36740be82b5041f28f450d820f141d006e120827d041a005c55282c107f616e42e187450236006a160c3fb0b722eec29e851721a20d0a13ec0170a2e14f41fd85b9177617a428c81bf04060c6c1068388803728f451a8a2b0036297a106c2410129080e11f8c75185a43ac60c41a987f6021463c82d6815f01c40574195806a0fec3068195075d02be6e080af032f28547338a1c832727ec50582f313e905f66e08a5f14ba1d5451e40ff9b3a370491382f501fd02c62f085df0162059a0b1cf171f0d053601f831082731e3c3c987331f8104166da8105061903661fd80d882373b3c93c8b1680371afc00d407f8b721414123873100fe0d7a081c3a914d901c65218071148228fa07fcb6716ca1d545a140f987f610e423e83af0c1a13aa057cdaf0382370202ac0251e8d00ce23f8b3c80630fec306830a802f083401a8017006204a409c82028063005c0198c5b041a18a402a82410a2e4e1c43e826d07f600d405e835302063f641ad9389003b142c1be84fb026e0be457f8ac2802f00cc62d820d07f600d405e862900aa21f4131826d04820df428b85b9015e04a405480ad014a43448728017029a3f5c14780630bbe142c81b827d09d200c427d83a501f2007407ecb471da6302c3a58bce803b36bc70181c1003903e66ce8dc1153e2d1c7698300815f0fec1068035017a00cc314805510fa098c1368c5b0482145c05780f901fe0d2c82f40f987f63f3c1a59126817b1a840d440af98b602bc7ec8263006a18a416b826318b602f40c98059062102f603f8263006a316c05e801901322224147832102f902f6285807f04c6316c1fd90e506224be408d805709f60e32057c263013643949ac828f0cc6461a02ac0af270e02bc02a813902510156057835306b6090410680330c520df409c8fd901f20154770850b141227ec246838e80ab18a409c8fd906a60d6c1be85c300b201549c484ab016a02f428390f9003205942f080fd026f0d846da40f986a60d6c13a80350c520fec2e1816702c6142c7b185e30bc2006487980b502620eac02b82c1072d02be2dc824126b2083401a80330c520df462d8369020e04a404d80a521ca0d0405780f9032e141c09b80dd20be0de476e8687059a4c4c9ae41378846059c76e84fb037e178416683a1061903e60198c5b041a16e4120935906d204a404d90e5006a02941a08423020e18a41be8ac517e23f5c2f181670346417c188813700b203e207fc37d01fe3f644fd8a0313e628242b88da91b760d8c70141038136434408142d798b60fec8e6903b0c1e4bf2160cfd51485065e28582c1032d03fe04d80fe841b0834019420b9476288c1058a18841b090404a91cd0c1e2a8a072c3751b6900ce07283fb0b7200cc01a8383040502ae1b18bcc8067039401a803307f616e45dd851701560944136826301520e7c4228129101e388207cc1b701f208340828db4841b083416f9228841b28941758a2e820b36746dc8ecb073503e618b830c8157039401a8033020e0fec2dc8bbb048204a404d80a5159a43941a08423015e041456280f9015643cc3408b150d6a01740b382b100fe06fc2f5813b048e0c341d08e91073a0b8c5df820d05ae2f5a106cb95161e08345bc42e385de0b8c16e8b9085df0e9c1778baa874f2e1c585820d16ed0e861d08b9b17710e861d082ef05c62e921d0cb8905ba2e3a082c129159a026c1fd85b91776145c76e8325020902ae019812901f243cc56280e5159a0fec2dc8bbb0136439401a80a50682108c08381350cae417c0b381bf0bd602ac1868a75074215c45918b0d05c62c421d0cb9f18260b8c5de439d9c2234cc9918e24861b36d46dc83ef1d96184469f40ab8156391c6a893231cd503961fd85b901b20392141c3bd13dd0416710935d0d0e0412072c241061a00cc1fd85b91776145c14180e504c602a4567839d02510e7e00b85ee873b09b471080171e810e6e0e18d3e8507090401980e5061a0fec2dc8bbb04c602a48728282861b09fc18643759b72370427b8a4686cb0d446da4355904a28b416e82ef14490d461a88db882e31e4c39690bc81cb090404a88b1048200cc094809b21ca025407c90f302e23bc47f680c902ce0ef407285eb056e2c745148a4b14722af4526430d84e628da141c3bd062105c61fd85b9177600cc094809b21ca0a4c07b8241012a00ec53d8135077a428c7c3403387f616e401980d98706) (ReplayFast.packedGroup 6 0x14f4045404f802e004c62d81fd07f616e43158bbb03c6145c02785ef233a1c3c37e8acf0cca10e4191404f802e004c62d81fd07f616e43158bbb03c6145c29e804f06de022403a80a90e6a19940508439033a138c30c824281532eec5a490f7241d01d63158017077a01d2044cc5b044e1e547af404f98b607f41e883fb0b7218ac5dd804f010e053c90380cf01ae139a009c0170f2e005c0548013016202240f18cf107f600ec71183128153022400b80130a2e0fec2dc862b0466428490a8c5b177614f418f831902fa1992044c089002e004c05880b3016e1bf40548486816f005c0f18013011202c4059826706521b5c01f82d28167004c87940b1802e078c28b85b921e64d642418485015a43447dc832c815b078c12a827304fe06c484e408987f616e43158bbb18b6004c850801704663ee404e808787f616e43158bbb18b607f40ce804e808b2ffc602845314f900fe1a99386807b1cb43998fb9159e007c04f841d04b5004e00b81e304ce00f40098c5b0c56176c2ef8281252e4d6419b8b21028e0a3c77882ad09ea00567b683288027005c13381e30a2e0fec2dc8bbb00261c3c37e85e505024d8c8ec86650646105c76c808680270ef400b81e30bde0fec2dc8bbb007a099c01f8075154a004c18a8197213a00541d5804520520abc066828e808b0fec00b81e30b7200f42f78075154a004c0cb909d002a0eac29e93548027005c01e81e30bde01d401f826707f60ca402283371ef23bc40448013013a2d52044c3fb0b72064428287931e26040c30d4045802e078c1f38045007a17bc03a809507f602cc84e80150756022406682fe811314f41f39355155d01d601f853d07f616e45dd83e703c607f462d81f9033a427400a83ab009e0dbc0a6828f019a0de4557404f83fe44ca022c017007a099c0f1804f065e0cc41a480450c56176c140929705a60cdc15681471e1d011600b804f007a0112027c01704ce078c1fd870f0bca4a5c1a3801900e901161fd85b9002e099c0f1932b0bde0cc429e8045032e02b201ec5b3263a0ef477d84aa802f005c82080890a7a005c1f390f303ca43d47778517007a013c01d9359060e0c6c0ab80b10c5217642b180b704fa141c0fa88471b6a370489b80fc816f184c0d68b2681630f9c9ac90f303ca0fec2dc85f303a63ee4054c41b15d900f6044853d002e0f9c28b83fb0b7218ac90a8c5b1776074c3328f2d013a00f413181f706ce2b3a01ec53d07ce0fec90a81d318b6145c2dc862b17761994879841b067a0fec2dc862b177607947778015007a057c90382230e6645c2044c01707ce07941fd85b9044a42842f881d30c5202c48478f1f02ca051c77884f480c729e401a8ef900b900761fd8035017a2b3400f808921e5006e1fd8035017a018c7c3814f01ae417a00bc01b002e007412080a907f600d42dc831506ee3fb485f4017803a090400b80a90451005e00e8241002e02a6314837c802f00741fd801b006a02f400b853d0a32090428b85b9062a3fb46d5810706fa0ddc094827304ee3e8c15880b921a201fc14985e50f121cc419f807184de371200ec0710036005c155803502aa02941288241016e02a42ed862907f600d405e8fd904360c1c0ca8157003902a6054801e816f005c00d803500e216e41fd8155014a046c07b85e506d6005c00d803500e216e41fd80bd04a20554052811b01ee1bd405b40f784c6057412883fb017a16e49ad81f7013a02647dc80330db23c5c39b825a80e301c400d80170a7a145c07b85db017204a207bc01b01ee4214038810707f600d405e80170a7a090428b85b90252029405c81ef01b20d042f2842326aa3b74143832503ea041207bc071003600d400b8153052d02de7dc809d003d01c600d80170a7a01c431485dd10fe1ac428b853d07f600d405e85db18b60c6c2ee86291fb2086c183819502ae141c54a813680e3005c00d80d107f600d405e853d00e202dc76a8dab01c6142c07b836d210a16e48df935b1f2a0ce4147811b0706221c54a836481ef054c1cc40b7816e421443f80f704a608fc54a8db481ef03441fd8035017a16e407b40b787f600d405e853d02a617a46d580571c2e12ac0f78307042901c600d80170a7a145c0388dab14f202bc2f280b9071102be3c980b70f1501c600b801b01a20fec01a80bd0a7a145c2dc8071210a21fc05785e50172046c54a8db5047e03de06c828e81730fec01a80bd159a0c6a057c3fb017a46fc7ca828f0e661ad43c540718a7a0fec2f38dab14f2015c3c9878b048e186470b401b8482006c314837d00e102b69c5807480e34d6400b801b00e2176c62d853d0a2e083a038d359041a005c00d85d90bb617743148c5b0a7a090428b831b00e202748798fb90da202bc43e80ac815f4e2c15a80ae80e3145c00b853d0036176c62d831b041a17642ee8629048201d443e80b9059a064c7678071021d02e62ec86291b8201c40ad85db0bba316c29e851721e608ac28180fe815b3f640c98a0b13f62a4c504407581760ef405a803f1de2057c00a83448037006c10185b907f609040568aa5032e02cc18a8bbb002e0ccc00d82030b720fec12080ad154a065c05983151fda2eec00b851700e902ce054938a80eb057c05c801500e902b6106801b01ee098c05680b3002e14f435a828281ef03dc1018241154a)) (q (ReplayFast.packedGroup 6 0x437478b827901ba30a2009c013041200540f783fb002a00d405e80131c260f8c28b85b920363f5c23c8477206a3ee412585f50bda005c17f82790351005e1368035002e10b49168ed70d21005e06e805902c50056009820918b6004c0de80130036005c1fd85b906fa078c938801504f6185453840158b72005c1be8015049d005e1f183fb0b7218ac0ec880321422eec18a87db0a7a005c1bd401b98b6004c0de801307c6145c1fd85b926b2406c0098e13003a4d6400d85170b7200c41128095178e40d40ab8509077a03941368354806700ec0d44031a6b2005628b853d0029007600985170b72093c29e93590029006e1878012802f145c1398015a06a2f1a009c51707f616e400b81e3002600d405e8015053e4d8c00d850b003a021c140819f06fe0d3c1a68315006606bc07c8326803b0a7c28581e326c60fec01a80bd0a2e007439c80330062199421c924c8063078c134870f06520d4c0d7401d803a0a040d181e326c60e8c1fd8035017a0864147401d8502068c0f1936307460fec01a80bd00620164147843d1f0d006e00b8015053e004c0f1850709f6006c043801d0502067c5cc837f14460d2450c81b3146500762dc8017002a006c00e8087053e004c1fd86b30502067c026834d1f9d007687a831f0449006e00b8015053e13ec2838013007a006c14280450062296401f805b14a2110420b801c807f005c00a829f09f6141c009801b008a291c018c03500b23e1c018841b007e013c2ef90f2809f16e406c403183c64d8c1fd8035017a145c018803f83c600fa00dc03d002e005414f84fb0a0e004c0f1936307460fec01a80bd0b72170c2fc8045033e068c82f804d009e0ebc00d80511fae177c52b405183522f2a00dc5ef0036183c1058dae809f00d406680d500be0e948898a5514b2294c511816f0ad619ac3c6404d83c64d8c1fd8035017a417c0d1819f0a2e16e402c8e171f0e053421d804f0c1e3f3c1f38c9b044a01448794045802e0054140403d802e078c00a829f011100ce2dc86fd058e00ca00eca59039a27c200dc5ef0c1a03f200ac013002a006c0f7808a8037004c00a801703c633c400d801d033e068c01e837e803b006c00e803d869a4e1a00ec01703c6004c70f801519e214f400d8ad70a0e0fec01a80bd00ea388c1bf82af21e600747dc841b0832220a00ec65b1dba2caa00dc017002a004c00d814f003a078c0a7815b007a0ca200dc01703c6005467885070a2e004c1fd8035017a16e470f8ed509f6006c02286fd0bb23ee479a90f300f610641d5888300ae295a022c01703c6004c00a8cf11daa006c01fc03f26f1006e02281e31c3e0fec01a80bd0b72006c37e85d925ea3ee45a4828f013e086c0fb84191ff1011612f80a0803b1bf400e403da1e61b5c00e401b8a2e14f405c826703c60ca416986d721e5005629e83fb002600d405e85b907a2176c2f28f95002a00f4123850b0e622d2402286b5015e0c54569801b223e0d7a022c013007a005c1e885db0bca00d47ca850b0a7a09d41b880af00c60adc03f801a807b004c00a85e50bb614f400b83fb0b7200f435a8045062a01d4738837e808b00d47ca85e50bb60f441fd80bd03c616e4022804d02b60644194809d01323ee4163905e809b0fec01a80bd00c201741c592f7087a1032022c5db07a20fec2dc82310e6a3ee421c848f223e139a01ec0170026005425e80351f2a17942ed83e707a214641fd80bd03c616e413b82750346497412f938b007a0dc4157805d008a08c439a8fb905a610e419784e7020e4614026807101523e345f38304815309bc725407189fe09bc543404d8bb62d8c5db81b31705011609d804c807b0ca41988341022e3db200ac5050a7a011400986b50b720fec2ed8015062a00d47ca85e507ce0f4428c80bd00ea0dfc3c4803d0e5a00640a381551f720a3c21d84210846034408380a91d2201c2054c33b00e101d60488012808b176c00a853d0026005c0f1925d04be0ac41b882af0a0e13ec814935500890056282853d00ea005c00986b5006a3e542f285db07f602f40f185b90f2600540ad819106523c4c3108099224d005629e8075002e004c35a85db0bca1e4c01a8f9507f602f40f185b9002a099c070908506520a3c7899278802b005c0f185b901b2099c2d9909d002a40a203ac5050026005c2f281e304be0ca413a827704f200d47ca85db07f602f403a8013002e097c0d18ed50143038c15c40758f1e04e436985b305a5013e2dc8bbb0bde00c63878ae88027005c009829f0061004e0278013002e01d405040318a16004c00b81e30a2e16e401880a90bea316c38786fd015a4d6433240ad88fa3f5a054c0130062005c02780a1815a022e9ac8306810f0ab40d3403180ea005c02783e7015a004c7d683d103c6021c045803116420a02045c3fb04be4764983860f2255021e027801703c601d405680131f5a0f4428b83fb0b7217bc38786fd0cca10e42738383010e0544140408780260fec7d68017009e02b403a81e30bde1c3c28b86fd0cca10e4043403187f62b3c04584e700621392045c43d02d1022643e8ee102cd021e12f91d9067901d61f3804f012a176c524404f809e005c03a829f0a1501d6027801700ea0dcc285407583fa0fec2dc862b1776316c0f181f9010d013e00985b90c56316c28b804f2142) (ReplayFast.packedGroup 6 0x18bc2aa830b0c3901360268d1b19ce021c1f88db1038e207a043cdcf00262fec7d887ad1f0a004c6d88dcd0dd63c0a026cc5b1a36339c13381d5004201340438df71552373428c81cb0a66412a043c001007617e401091b7106a407403380a507022a8a026c0210002373c00981ff1b9a072c825901d106a025c6e883730c6244cc1ec804d1b9101ee13381e3263a045c03d86630c9e4344162870f065d01ee133833880bb00bc116807b00b902063a2862d000d01fe017826080ef100401783e7011a455c71a9177040a40047ed817502e501462408100803f1bac27c801e808f438441a401f808e1f441e492250809004627c8be4800f044c0048dcd010e001c93080090116014400f8db1039e00dc236914d0b5e0fbc8a5883502b21f4c00881ba803f001c00f808680e7100c01d85551ebe0ebc30e835b22f1007e08e83e5010201da003c0091a360144003808b012a0fbc0e88a1b00020ff401d88b100e60bfc06480cf0536041c3ec801e80e7014400480070116374404a808700024734458803b03a20a4404f8073047e0fbc03f809d23ed01fe09a912704be28ac2fc811f14360b5446884890e160dc452f832b147a2b4433a80fb0fca1e6406e885d1146283c37886bb0b5a11ac53088270c323e1452d88850b9501ce6a58fe4800f022c0438007047e0f94766801504920ff40004007811601440048087013613cc0398d1b07de102c41a87d31ec2407416a848903a22dd40358007020e099c03f800107fa2b242d7823710de2e2c7818c391b1e19c428d80a880e70a4404f802f00e502a61f781df257e456a04fd3591939026e04580510012021c6a5809b013d0286320806a813f0fbc6d880370c8211b40f4894b0795026e11f847b00024d6408c871f0136440c09a905b1d4d02760a380a481330fcc311408795ee00246e3808b010e0142049c3fb1c5d021e7cc883509e20fbc043408b80123712043c46122b614144e340838fae04fa03fcf1701be02ea03dc0831fd901d60698b3080e701140a480a480d310b4215822080c70ec4046889e80a300246e4404f83a2494200ac4032182458404691591d9a00540a0401d80ae014400e8745002637ec6d38063009e36e41be8363024e36e479081f1175649cc5bf406380a200746d3874509f6141c0318db906fa02aa031c79700af007402b8de280c307c40e181891f41015e028801d0026348c6fd8da71b92070c852405180a201a400e80571bc501660e380ea80af015c028801d0026348c6fd8dc9004a0fc42bb90aa80af014400e80131a4637ec6e4803707e213fc012807f0546415a028cb59003a004c6918dfb1bc637b49868dc8809f1d1403d401d803a1d140098de91b8a1c8c02780511b46015c0d5805880af0f8c009807b00c6347a028c01d1b8a013c1f191450e8a004c6f48723009e015c68f81d91b6a0f8c009805080af0f8c1c280131bd20fdc62f8c5b0e264d049a6807b0b5216f428c8d1f1f7204bc08f8037266e20440c7404f870a004c6f48de108c2013c03a8da2809f1d1428384fb002637a4391805718120d747998bd321ce013a00ec4f7000201cc0438061040e13dc3a280131b9e007403d837d02d636fa00ec0130a0e37cc1c28a5723fe02342d48cf5003a095a043c0610026021a044c469030d021e1f784f7000202241708d2900e70214207406180e601840439027011501ee284807a8117004c69d83ef09ee0a4420580851a61021e030806900e6004c0438d2880f70f8c558406180e61d14009850700c2004c049406189ee1d1403d872300c1007628c801c80f72d646944073802601cc045807b0127021c6d6407b89ee004c043807a810b0ff401d872307de13dc042407b87de3dac03f807a8117004c044cdcf010f1c8c1f784f7000200ec1fe840b010b20cc0388fa5109a07ac2a08f5f09a60eba03fc1dd004a102c82b8835020e204c9a683950d8501ee0e38dbe80e713dc3a280130a0e01cc3918c090e824a041ad8f5f000101ce0098dcf1b5a00941f784f70816415c41a810726ae204c0ee883e80b3081c0f88059250201ca031c1c303c6018a039cbd91dce081c0f88073170901d61fb809280e30ff401d84f707ee1c8c41d88331f4a21e4426854114de0ebc1e4830880c72b045b7405195820142030c05718120d747998a7717a5017e3a2829c80b7102c41a901d16e2482a02ccb850e4a2dfa02bcc090e4a2f32028c1c716dd013e3a0873b04ea1934358404d80422a32022c5a1059100fe1fc8110807b11f488b403586ae4612018d3591ea500b627c83c0803b0f9c7f14013802600b400dc0011ba5005e0d19049036d0056017808518f209e414680cb043a052c83940138026005462d83fb0aaa213c36386270b723cd45dd85390a2e005c0888731207e167c86c867d22162b9c33240178c4e0fec2dc85551e6a213c5dd85391f92145c8de81b515be1d9c7f08171034a40fc21d84e2802b004c31385b90a721ed409e85ed07c6005411f8c75185a402465a40158026189c2dc853907f615544278f351776145c00a81110e621cd481f859f21b248ac88583af087243943ad40158026189c2dc8539160a0fec2aa884f1e6a2eec28b80150e5a15541fd803b00720ebc78b80dd0b3e1ab4354828f0876199200ac3fb0aaa3cd439f865b0c9a0fec2aa803b075e))) (q (q (ReplayFast.packedGroup 6 0x386a033c0710006004c02b8011007a013462d800100ce18cc250406782461c1c1f1802326b20ff403381872176146484b83931dd220dc20384ed096a01a42878aa280e7108c28c81bf01e60d62038c0010006015c04a8073239a07ac0098daf1b5a01c46d34073a39a00ec1fe935900ae004c01e800318b61c1c039914905fd01ce1f1847b023202240514057807a015c11e80030522316c0398c8b00cd01ce01e8057047a316c9ac8067824608e48cf40578006025401e801318b6000423a83e30802061c2dd9359116200ec83182d1016e0eba01ec003009a00240018da5009a000c01e806714020bdc0098011080e20d4419807300ae35fa039c01300220e148bf85b51b59019e01e8003009a1e5c6ce802300b74ad4055802c80af45446c0403d800603c4026401187e20fbc7134003802230bc008804d18b6000c000803d00ce01cc31a805700b618d46fe85091fbe43540e3809680b718d4009805b07e20fbc6fd405b8e0e01f4276805a80e7004c2504067807a004c6af8023070a348c69484f30b6a101c41a883310264ce40c58390807b0004018c01326b2032431a9359019e0f8c2008475030e0a2c0ec83d921ce36342ab90d7087200f42538270800700440268c5b00060004018807300ce349a042c38518c246da033cdf907de02bc1de806718ce12ac7b78ed9042a3c5c211913080e7068469380679bf20fbc05780671ed500c601180a70136029c03980311a4613cc21183ef165901ce053808500e634a2042c0a7070a3c12038c07117f901ce0ff862f00e5019e7b781c708460b3c6de40038022013462d8023262e00dc0008067037e07540018d271b7a437c90592030f5a1e940f58ec11d4a3d7c095805880074c5c01b8001052212f41c280a72386307c6118d191a4a16bc00180511a520fc48db90ed211a127441a883b08e211bc292851f0fa621e4402882f23e206e44558861028a07cc394854d0bf9019e00083d900760a44572840108ea019c09282671d921c6484e904303364e2c288853b028e2f5437f866506620cbc36982af15a631fc0bb4067a62e00041ec829115ca00dc01180671a4e36f486f920317ce07ac28c8f5f26c24c2488f40678002029c68c81c90006470c69280511a5246dc84688350a321f4c161404b88da47ca021ce7b002639e2008c0110116010c008804d16b2012c0118067017247b2033c001011e012c365808f007638040118a171efa00b2025c08f1dde37c2021c01101160134008804b00ce023c365808f070a45148b381d7079a041c08a9351052202140438d971b2200ec458804301aa0bfa025c011009a012c033c023008e459a025c011011e0134365808f256a316c0eb82910096032c6cb8e6500ce38da065c02307e246dc5f088370a321e849b090db1d51021e23690ed079638da042cd951cc636e4033c2bf116207241658a12808f041c0164011809a011c00880a7010e019c0098023262a37e2033c00118b601340238011010e004c04281ff014e008c9ac8f5f154604ac09d855d1f22019c88f8be70f4a3a9428c803720ca467432f4087814e004c6f84011809a011c00880871a41026e69282b31a45021e01193151a4500460008d21010a07fc7af8aa300260fa41de84ab09ae13747eb8607002102160008051880607fc01d80871ebd011e065804d0046316c066808501a2035c421800100a2026c08393571bf607740238f98813747a480e88351f3237ea028caa30702026c09d909b04ca014204dc02300ce1ea477483930a322dec01180670f4a3a943d68ec126ae026c01b8dbf057e071c89a40d78002210c31a802301ae015c84591e926ae37ec7048c07242d035e421863501a6426c028d35700a1034e011908b00cd014693b805081a302144218e04810b37c46f9800101a20fc40118ded236e4b6c04293250a3237d40e380d281a30344551838101ae07641ec816081af008c53240d181a20fc47488407106a40748f481070a7218d40ec8bcb21ce37dc99d8fd881a741bc6db40d18046439c36d8c4704b214e431a8df700a236dc1818036819b013469088431a51014601d813b264201447af90c90bdd032e02680a71a52029c01183f123da3482026cd9f009a339a064caa3077a032c25540bd819e17fa058cec11d4a0162026c0b1009a30bc6e340b1800202f40098dcd1a36032401080b11b91032605e8d1b03fe3d7c095803b0522027c2018c5b271204ec04383bd029a008401b85af0396412c3d687a51f0a3b0475285cb01ce0a8205ec04d18b6346c6e380bd0002373c148809f077a319c25580c90936032e1f183fd08ea061c2dd81ed1ebe0b4405b40bd8002373c68d8dc7019618d4066805701790336148809f019e17fc0668db0819f0ff401d8c4103f503361f88021038e3da427f80bc8197346c064c48b1b9902f66e8870721cd02ee14490fe81730fc473f40b788ea10e426b81e701671c342584043a322010a058c0ed209502be2798df8815b00ec1fe88b1239a47dc63c813501ea0912026c04d1b3d02ae08680368153418c1d740a5a2920ff401d9359040a09dc0bd83af1e2e05e204ec4f917424054153409ba546019a04bc01d1b81013604b83f1009a446c047803723ce36c450b809b1b99025e04b804c8137072409f408b811e022a04bc08f1b9e022e8d28000810f) (ReplayFast.packedGroup 6 0x1284633823d0a26012c7458f8e802300342e1802300060134103863b077a12ac6338541094200447ce81eb1ebe135c7c68be4804700f4001804d040e00342e18023007202040189261000601340068dc91ba236c48a586e5053100c6011803900060134103800d0b8602042fc8031106a3d846e388731ba100e600180231d8a00442b48003009a0a44023800c804700f401180010ad208fc0259359007611d41fc83e5030e15549c48551007208bc049803f051e10e47e5853b02861d6c30591cd1ebe01bc38880c68097000c0268291001a373c1f88047808e46da011c001000600ec9ac823f009615545399389012600fc01c903f051e008c6e38003009a00340e28555166220d47b085af03323ab483e85191b8218b483640238aa210e40f0936d02861634011404b800600446e383f10ad2000c0268291001a327c023c83510763d843e988791d5a3ffc338823524920514023403d8002000c68d804b0006013400682071f7e07443d687e1012a47340f58213007a22c48e6803b07fa3efc3d687e103a207ac1088181203a20d47c285690522207c7a583c31122172c33880471b9e15540498a5b09ba0a52025c003009a00340278d1a808f2a6c2a6403d9f7e407441a85c3040e102420783ef1d8a224404087571cb500c6018808109f6103a018ce531f323962006c00d000100b60f68186801b00340018dcc8047199439a803c801b008c11f800d005a000c0268031106a1f4c0f2831d008d00c6001840f09e63722016c003009a0fc40168003009a0fc40f283e700760ff49ac8031106a20ec3e9887924920a942a08721075e10e4298919f0a16344c023c03704d61e5c6d840318006327c0f2919f1b8d0036001800d1b9900b69c28aa2801b0034011c0130023000c6e7400d87e2000c02682fb1a35000e0118bf3002200348f38291000600440168023010d000e0118bf30005008e0008013004633d402390270061011e0118ced0062012c0118877081e20d402382f7006d012e0118ced09f2103c41a8031256a00dc023c3f1070a0972018c013004633d401180311989010e0e085b5009500c60c6802c804700040119027008600c40098d288087000c01180471fd2010a023c057037e000c1f88be10a32011a011c0310026008c028886900cd0146011879700060fc45f0851900b606fc023c20700260254034402380b6000c00980510046070471b402380a2016c0388023008e43d2038c0310006004c0e08d4280a301c400183f117c2016c42191b7107621e40118e1b0cee20d40df85c3070a0c740e08c991b0a07c42da9249105215042378aa30ad20142038c8430006016c01881c11a7d01a601d83fd18f247348fb90012611019e3cb8d5880b7016c02b803100261e5c694405b8026015c6f9805700264ae41f78dfb0026008c0188d2900b636fa02bc0030087008c2e1838507e246dc5f08e1b106a20ec3f088790cee16d402184131051010e3e981f125ce4924108856d00a100c600080030386000c7d8901d106a2fe4211804300760ff401883e300ca081c0098095239a103c27680570e260b9c644914908ea0bfa02bd32507de3e7c01180131bf647340f5803b075a38046e092031b35010e0c68002806300c402b80030386170c7d8804317f100c6018800280af00ec0328003040e004c04a8e010062034c6f9405180a216c441486030c021b0428690b080a31a5434b86048087407441a914b0852010a018c023210100b60068011000601340168031198a028c662871303ba33bc1f785d3106a484a018c02d000601340188051199a333c43b807080a301340018011014600c66628025002633b47758cf4805b00340088003009a316c01680ab26b202f4064402d80060134008800d006202bc84d8cc5004a20b40164031a13600c44168cc48063004c02b8ced09f2026c01b400d801a0144008803107ca04748d74051800601340288cc519de488486a405180624c5c00640318022003461782910022000c02683850062004c028806719b633246828cfb269e47ac68340678026019c66281ff1ebe04ac009806880a3004c1488051010f33240538d0680a307fc0098f5f00a204ac03380691986334466982bf0b5e14840e48f5118d6172a034c08723d2029c3d687a501623382033caf3198d00c6001804d0062331467a8ce5006e33bc04383f100cd00c600680110006013462d8001006202aa006c069001a446c0084069800601a4676407187de01c2034c003009a33149109322801b0044001800d00d20a446818cdd19fa0afc0478a171162473468482cb039228d410f8a1280d300340018011011e080450b808b19e633d404e8036801b000c008804d001a33b404b8013011201a2057cccd014e3422006c04d00060044006801301573314051c0a719e5003620080890522025c67e8cdd199a340c685802523d200ec15f80bf24061e9400681eb221d026e1c283f1080e097441a4097998a33d467280c1006d01a604b8ccd199e427c66f83ef00d1025e05391e91a124c3c686408999da02ac6724087821200da03ec3e51db501c623080699886334a033c46d057e071c2da816c80af3354012802d1a1500466718003800601340088008807b0ffc21c85552061004600080030026019c02680571b5e007431f8aa1007a01c40118011114e)) (q (ReplayFast.packedGroup 6 0x6200dc007003500660048016800f005c00480550032001c004801300660fd401580030062070c8758fb121862fe428c86770f5a1e943d4817f03060604760881d0f420a0499f8b3725ae00d455f82bd0822030c2a286508033000c00084230032023496e8028803300042118009002600cc1fa80030046316c00683e31dca0b44014823b038600947f88019103210d476091232131002e005802e8013002c0044011801647da007c00b0129000e001800b80a600dc01c80130016009c0068c5b001e004401a400f8016007c0328053008e100401c80130122001c01081c700da1eb43d28ec11d4a003c01d804080230f8c11d82d117ed002e008800a802b0ff42558c67239a22c4098802c802300e40ec8013001a18d429c852f003a0042005c03d0072006400980530122001c00a8045077a126c2da8049001500f601c8013012215a41de849b0072004c0204039809a007e02a8029011e1b2c0479071020e01f402980350072007c01a808f00fa316c04881c9009e003201cc03f0072010c01e405580a200a2029d11b00aa003400b80272236316c02083fd00a6015e1f1805680ab005c0098053840e00a402c801e804f2b9407780268087072415f804280a3004c87a8123001900be01d80a8800b0f8c01781db07fa4d6470b800503ce154c24d404f806a004c0eb9145026648d403c83e50c620edc734871b16ad010e2d7819908ce44e2000c0010026016a000c0910002000a007d203200a013a000c033008601440068091002e1984030800105ce003a021c05b001a014c006805b15b2016c0068017006600dc00c838503e20fdc021805480b7198400b4055801e00d2028c029208a005a025c0130019003e1f1812505521c4c606400d801e0032024c46d00a1003e00780490082023c8e681eb116204ac5ac86cb003e446c01a81c9006e012c04140498092003a026c01f014e005a024c0290122001c024803300b6041c809801908c20fdc2da8017070a20ac83440498052031402d4041803603bc019400f801a0124001800f00aa1e5c0148c5b0046070c00b802508520134020807b006d013621487970052070c27780192136013401b40558f2e00a40e180071f621ea47749069002d003e00780498012005a007c003009200a40198035001e45d402e400f87ce00cc0468055248e006401b83f7001d01760038035002e41a440c88171d823b0c83f8019256a04b2024c0350092016e803801680b3029c001405788f6061c168805280ab44ec03b4051870e0262027c10900b101360858054800300040d5404b8002115a024c00126bd011e000902e808b0004739403f800230ea01ec001197100e60008cb6806b00046da4033800237a2018c00118b100ae0008c5c8053000468f4027800232ea011c00118bd007e0008de6803300046f140178002371200ac0011b2500460008dea801b00046f0400b80023982003c00119d500161fc8475030d000e6d18001800e00040018091001600140098dad03864b2c9928bf9203a0fbc21188351bf6103c27c8fbb1be62b64704400b800e00140098dce8003001c0018091000a08fc0098c7d000234a41fe83e7011a45dc03b80ad0491001e005800d004a4204003400d80160e140018007040e0fc40028013001a41143828d21174220d441985b522a245fc691807f006d0036001800700024d6400583f1000a0f8c82283fd236e021441a845f0fa6061c01585bd0b76003468c400b80160634003400b8016346a006c0450551002e00290410005001e002823f0026000c005802300020ff400380f100ee38d48ac80a4800f000c01183f1000a411468b802525b63dd40398e1a800b000c3308dcd000a19840014005800e008c00180010522027c11f81d1031a373c006840f106a40747b087d3166601ac002810722aa47c47568f0303d60aec17485190db63d7c6d8826706560cbc1a680170669003600083fd0522027c11f84ed09f2371c27984ff1b92374423a931701d210e4006901d106a3d2c11786ab0c8a12c2006c03709fe37442798dc909da019403580a1020e1c2c45787ed1521001e0018007003e0032003c0030cc200640018023040e08fc68d8291000e3a44046809f002218ec860802923c640ec1d98033034600d2003c003040e08fc1f29261011a00548b0805d0c76001c4958a3c8047002c6cf401f80c6000200cc00b0012002c00c8d9f1b8e000c68d913f011a32346d884b3039e007a00cc00d1cfa000a006c00b0012346a005c0910007000c673800d0006013410382910046002c00c8d451c7a07440c2881f1da2407c1f581eb004e23d200cc03900060134006803103a2002c01182070032226c72f4031806200e6005802300060134103912b1546183c04a8a488063002c0018d4d0033002c0118003009a0034103912b154607ac2a08f9c8023017c003400b8002000c026800d0062061400c81c51b62004441a883b106e3d843e987e10f423ffc10b82dd23e2001400540118072000c0268207001a170c0118aa70022103c20484ed07de09346e440398032000c0068db100ea371a00cc1210062000c02681850022008c00685c303c23fdc1338f4b106e1e840248b6b01b62a8c05a855b00323bd494b400b80163fea018c0230006372a008c001002200342e1802300060134103863b077a) (q (ReplayFast.packedGroup 2 0x3c4588017001200741f1801307fa001c57280570022002c05d81310476135c21c82d1016643a2000c01700122b34009800d0006001c5728001076210b421582d10009000e00c804b0006006c00f8015038600a200ac01f002a000401492c3002d00561de8019003e0f8c0078014803f014400c401d8096) (ReplayFast.packedGroup 0 0x1b002e00245a880510002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33010 : (runProg 6 (evenMask 217) (s33010,get4 s33010 0) p33010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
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
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s33010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1193 71),(R Z4761 u8 8),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5820,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R Z2829 u56 56),(R (R Z7484 u16 16) u80 80),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u71 Z335 71),Z3837,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u91 Z1385 91),Z5065,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2317 101),(R (R Z6348 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2975 121),Z7850,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4164,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1524,Z5236,Z1524,Z1524⟩,⟨Z2464,(R Z6844 u98 98),Z2464,Z2464⟩,Z3195⟩,⟨⟨Z995,Z4508,Z995,Z995⟩,⟨(R Z1658 u80 80),(R Z5544 u36 36),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2678,Z7341,Z2678,Z2678⟩,Z3307⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1232,(R Z4818 u8 8),Z1232,Z1232⟩,⟨Z2112,(R (R Z6042 u16 16) u80 80),Z2112,Z2112⟩,⟨Z2856,Z7658,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z450 65),Z3877,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1402 27),Z5096,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2354 u38 38),(R (R Z6540 u98 98) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z714 74),Z4256,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1543,Z5401,Z1543,Z1543⟩,⟨Z2553,(R (R Z6940 u16 16) u80 80),Z2553,Z2553⟩,Z3211⟩,⟨⟨(R u82 Z1028 82),(R Z4572 u36 36),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z1789 u36 36),(R Z5649 u56 56),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2696,(R (R Z7425 u16 16) u80 80),Z2696,Z2696⟩,Z3353⟩⟩,⟨⟨⟨Z141,Z3726,Z141,Z141⟩,⟨Z1249,(R Z4857 u8 8),Z1249,Z1249⟩,⟨(R Z2219 u108 108),(R (R Z6303 u16 16) u80 80),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2911 u104 104),(R Z7739 u98 98),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4004 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1456 21),Z5129,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2386,Z6704,Z2386,Z2386⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z773 u80 80),Z4328,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1566 27),(R Z5454 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z6988,Z2594,Z2594⟩,Z3262⟩,⟨⟨(R u21 Z1097 21),Z4648,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1879 37),(R Z5704 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),(R (R Z7443 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3462⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3789,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u74 Z1345 74),(R (R Z4900 u8 8) u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u37 Z2278 37),(R (R Z6325 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2943 121),(R Z7772 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4080,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1506,(R Z5174 u56 56),Z1506,Z1506⟩,⟨Z2427,Z6776,Z2427,Z2427⟩,Z3167⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4416,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨Z1617,Z5489,Z1617,Z1617⟩,⟨Z2642,Z7033,Z2642,Z2642⟩,Z3291⟩,⟨⟨(R u82 Z1138 82),Z4708,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5765 u36 36),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2794,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2794,Z2794⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1202,(R Z4765 u8 8),Z1202,Z1202⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5849 u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2834,(R (R Z7488 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3854,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u91 Z1390 91),(R Z5078 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2329,Z6458,Z2329,Z2329⟩,(R u121 Z2979 121)⟩,⟨⟨Z679,Z4184,Z679,Z679⟩,⟨Z1529,Z5320,Z1529,Z1529⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6871,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3199⟩,⟨⟨(R Z1011 u18 18),Z4524,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5591,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2683,(R (R Z7354 u98 98) u104 104),Z2683,Z2683⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3663,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1236,(R (R Z4828 u8 8) u36 36),Z1236,Z1236⟩,⟨(R u44 Z2128 44),(R Z6062 u98 98),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2887,(R Z7688 u98 98),Z2887,Z2887⟩⟩,⟨⟨(R u74 Z491 74),Z3882,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1423 91),Z5101,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2368,(R Z6556 u98 98),Z2368,Z2368⟩,Z3089⟩,⟨⟨(R Z721 u80 80),Z4280,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1548,(R Z5427 u56 56),Z1548,Z1548⟩,⟨(R Z2563 u18 18),(R (R Z6944 u16 16) u80 80),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3234⟩,⟨⟨Z1032,(R Z4588 u36 36),Z1032,Z1032⟩,⟨Z1811,Z5658,Z1811,Z1811⟩,⟨Z2700,(R (R Z7430 u16 16) u80 80),Z2700,Z2700⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3743,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1253,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1253,Z1253⟩,⟨(R u44 Z2224 44),(R (R (R Z6309 u16 16) u80 80) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2929 57),(R (R Z7745 u98 98) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4020 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1483,Z5136,Z1483,Z1483⟩,⟨Z2394,Z6722,Z2394,Z2394⟩,(R u121 Z3136 121)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4352,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u91 Z1580 91),Z5463,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2615,(R Z6997 u98 98),Z2615,Z2615⟩,Z3267⟩,⟨⟨(R u21 Z1104 21),(R Z4660 u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1885 37),(R Z5728 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z7448 u16 16) u80 80) u98 98),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3509⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3811,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u82 Z1351 82),Z4914,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u37 Z2287 37),(R (R Z6330 u16 16) u80 80),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2947 57),(R Z7803 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z628,Z4096,Z628,Z628⟩,⟨Z1510,Z5178,Z1510,Z1510⟩,⟨Z2432,(R (R Z6784 u16 16) u80 80),Z2432,Z2432⟩,Z3175⟩,⟨⟨Z936,(R Z4432 u36 36),Z936,Z936⟩,⟨(R Z1629 u16 16),Z5493,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2647,(R (R (R Z7297 u16 16) u80 80) u98 98),Z2647,Z2647⟩,Z3295⟩,⟨⟨(R Z1145 u85 85),Z4724,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5774 u36 36),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2798,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2798,Z2798⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4800 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u57 Z2067 57),(R Z5858 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2840,(R (R Z7644 u98 98) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z385 71),Z3861,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1394,Z5085,Z1394,Z1394⟩,⟨Z2339,(R Z6493 u98 98),Z2339,Z2339⟩,Z2998⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4208,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1534,(R Z5359 u56 56),Z1534,Z1534⟩,⟨(R u121 Z2523 121),Z6883,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3203⟩,⟨⟨(R u82 Z1016 82),(R Z4540 u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5604 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2687,Z7364,Z2687,Z2687⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1241,(R (R Z4839 u8 8) u36 36),Z1241,Z1241⟩,⟨Z2170,Z6096,Z2170,Z2170⟩,⟨Z2894,(R Z7695 u98 98),Z2894,Z2894⟩⟩,⟨⟨(R u74 Z501 74),Z3891,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1427 91),Z5113,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2376,(R Z6564 u98 98),Z2376,Z2376⟩,Z3100⟩,⟨⟨(R Z747 u16 16),Z4296,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1552,(R Z5439 u56 56),Z1552,Z1552⟩,⟨Z2568,Z6973,Z2568,Z2568⟩,Z3245⟩,⟨⟨Z1040,(R Z4608 u56 56),Z1040,Z1040⟩,⟨Z1854,Z5662,Z1854,Z1854⟩,⟨(R u37 Z2712 37),(R (R (R Z7434 u16 16) u80 80) u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3441⟩⟩,⟨⟨⟨Z175,Z3756,Z175,Z175⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4876 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2230 44),(R (R Z6313 u16 16) u80 80),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2933 121),(R Z7756 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4035 u8 8) u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1498 u85 85),(R Z5151 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2406,Z6727,Z2406,Z2406⟩,(R u121 Z3143 121)⟩,⟨⟨(R u82 Z914 82),Z4364,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u91 Z1590 91),(R Z5468 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2621,(R Z7012 u104 104),Z2621,Z2621⟩,Z3274⟩,⟨⟨Z1111,Z4676,Z1111,Z1111⟩,⟨(R u101 Z1891 101),Z5736,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z7452 u16 16) u80 80) u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3517⟩⟩,⟨⟨⟨Z289,Z3817,Z289,Z289⟩,⟨(R u27 Z1377 27),(R Z5018 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2296 37),(R (R Z6338 u16 16) u80 80),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2951 57),(R Z7811 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4116,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1514,(R Z5183 u56 56),Z1514,Z1514⟩,⟨Z2437,(R (R Z6789 u16 16) u80 80),Z2437,Z2437⟩,Z3181⟩,⟨⟨(R u91 Z967 91),Z4460,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1645,Z5506,Z1645,Z1645⟩,⟨Z2662,(R (R Z7302 u16 16) u80 80),Z2662,Z2662⟩,Z3299⟩,⟨⟨(R u21 Z1152 21),(R Z4744 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1961 37),(R Z5780 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2802,(R (R Z7476 u16 16) u80 80),Z2802,Z2802⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1228,(R Z4806 u8 8),Z1228,Z1228⟩,⟨(R u121 Z2096 121),(R Z5998 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2850,(R Z7650 u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3868,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1398 27),Z5091,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2348,Z6509,Z2348,Z2348⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u74 Z704 74),Z4228,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1539,(R Z5376 u36 36),Z1539,Z1539⟩,⟨Z2541,(R (R Z6935 u16 16) u80 80),Z2541,Z2541⟩,Z3207⟩,⟨⟨Z1022,(R Z4556 u36 36),Z1022,Z1022⟩,⟨Z1782,(R Z5634 u56 56),Z1782,Z1782⟩,⟨Z2691,Z7387,Z2691,Z2691⟩,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3692,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1245,(R (R Z4849 u8 8) u36 36),Z1245,Z1245⟩,⟨Z2207,(R Z6255 u98 98),Z2207,Z2207⟩,⟨Z2903,(R (R Z7733 u98 98) u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z3988 u8 8),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1446,Z5124,Z1446,Z1446⟩,⟨Z2380,(R Z6620 u104 104),Z2380,Z2380⟩,Z3105⟩,⟨⟨(R u71 Z764 71),Z4312,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1559 27),(R Z5444 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2580 82),Z6979,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3257⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4632,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5691,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u101 Z2729 101),(R (R Z7439 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3449⟩⟩,⟨⟨⟨Z186,Z3780,Z186,Z186⟩,⟨Z1307,(R Z4886 u8 8),Z1307,Z1307⟩,⟨(R u44 Z2239 44),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2939 121),(R Z7761 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z560,(R Z4048 u8 8),Z560,Z560⟩,⟨Z1502,Z5158,Z1502,Z1502⟩,⟨Z2418,(R (R Z6764 u16 16) u80 80),Z2418,Z2418⟩,Z3155⟩,⟨⟨(R u82 Z922 82),Z4396,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u91 Z1597 91),Z5479,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2630,Z7025,Z2630,Z2630⟩,Z3283⟩,⟨⟨(R u82 Z1134 82),Z4692,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1896 101),(R Z5749 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2790,(R (R Z7457 u16 16) u80 80),Z2790,Z2790⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3824,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u91 Z1381 91),Z5029,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),(R (R Z6342 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2955 57),Z7834,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z648,Z4148,Z648,Z648⟩,⟨Z1518,Z5191,Z1518,Z1518⟩,⟨(R u44 Z2446 44),(R Z6819 u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3188⟩,⟨⟨(R u91 Z979 91),Z4488,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,Z5519,Z1654,Z1654⟩,⟨Z2674,(R (R Z7306 u16 16) u80 80),Z2674,Z2674⟩,Z3303⟩,⟨⟨Z1181,(R Z4756 u8 8),Z1181,Z1181⟩,⟨(R u101 Z1995 101),Z5793,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2806,(R (R Z7480 u16 16) u80 80),Z2806,Z2806⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1194 71),(R Z4762 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z5829,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R Z2830 u56 56),(R (R Z7485 u16 16) u80 80),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3839,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u91 Z1387 91),Z5066,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2320 101),Z6450,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2976 121),Z7851,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4172,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1525,Z5247,Z1525,Z1525⟩,⟨(R (R Z2482 u104 104) u108 108),Z6850,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3196⟩,⟨⟨Z1006,Z4512,Z1006,Z1006⟩,⟨Z1659,(R Z5568 u56 56),Z1659,Z1659⟩,⟨Z2679,(R Z7343 u98 98),Z2679,Z2679⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1233,(R Z4819 u8 8),Z1233,Z1233⟩,⟨Z2117,(R (R Z6043 u16 16) u80 80),Z2117,Z2117⟩,⟨Z2857,Z7659,Z2857,Z2857⟩⟩,⟨⟨(R u74 Z486 74),Z3879,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1403 27),(R Z5098 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2358,(R Z6548 u98 98),Z2358,Z2358⟩,Z3052⟩,⟨⟨(R u74 Z715 74),Z4268,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1544,(R Z5413 u56 56),Z1544,Z1544⟩,⟨Z2555,(R (R Z6941 u16 16) u80 80),Z2555,Z2555⟩,Z3219⟩,⟨⟨(R u82 Z1029 82),(R (R Z4576 u36 36) u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1798,(R Z5653 u36 36),Z1798,Z1798⟩,⟨Z2697,(R (R (R Z7426 u16 16) u80 80) u104 104),Z2697,Z2697⟩,Z3359⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3727,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1250,(R Z4858 u8 8),Z1250,Z1250⟩,⟨(R Z2220 u108 108),(R (R Z6304 u16 16) u80 80),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2915 57),(R (R Z7742 u98 98) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4008 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1470,Z5131,Z1470,Z1470⟩,⟨Z2388,Z6715,Z2388,Z2388⟩,(R u57 Z3118 57)⟩,⟨⟨Z830,(R Z4332 u36 36),Z830,Z830⟩,⟨(R u27 Z1570 27),Z5457,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2600,Z6990,Z2600,Z2600⟩,Z3263⟩,⟨⟨(R u21 Z1098 21),Z4652,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1880 37),(R Z5709 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,(R (R (R Z7444 u16 16) u80 80) u98 98),Z2753,Z2753⟩,Z3463⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3792,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4901 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u37 Z2281 37),(R (R Z6326 u16 16) u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2944 121),Z7782,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4084 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1507,Z5175,Z1507,Z1507⟩,⟨Z2428,(R (R Z6781 u16 16) u80 80),Z2428,Z2428⟩,Z3172⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4420,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨Z1621,(R Z5490 u56 56),Z1621,Z1621⟩,⟨Z2644,Z7035,Z2644,Z2644⟩,Z3292⟩,⟨⟨(R u82 Z1139 82),(R Z4712 u56 56),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1939 101),(R Z5769 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2795,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2795,Z2795⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1203,(R Z4766 u8 8),Z1203,Z1203⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5850,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2836,(R Z7633 u98 98),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3858,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u91 Z1391 91),Z5082,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2330,Z6460,Z2330,Z2330⟩,(R u121 Z2980 121)⟩,⟨⟨Z680,Z4188,Z680,Z680⟩,⟨Z1530,Z5340,Z1530,Z1530⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6872,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3200⟩,⟨⟨(R Z1012 u18 18),Z4528,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5595,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2684,(R Z7356 u98 98),Z2684,Z2684⟩,Z3312⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1237,(R (R Z4834 u8 8) u56 56),Z1237,Z1237⟩,⟨(R u74 Z2150 74),(R Z6064 u98 98),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2889,(R Z7691 u98 98),Z2889,Z2889⟩⟩,⟨⟨(R u74 Z495 74),Z3883,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1424 91),Z5103,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2369,(R Z6558 u98 98),Z2369,Z2369⟩,Z3093⟩,⟨⟨Z724,Z4284,Z724,Z724⟩,⟨Z1549,Z5431,Z1549,Z1549⟩,⟨(R Z2564 u18 18),(R (R Z6945 u16 16) u80 80),(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3237⟩,⟨⟨Z1033,Z4592,Z1033,Z1033⟩,⟨Z1813,(R Z5659 u56 56),Z1813,Z1813⟩,⟨(R u37 Z2703 37),(R (R Z7431 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3746,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4865 u8 8) u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2226 44),(R (R (R Z6310 u16 16) u80 80) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2930 121),(R (R Z7747 u98 98) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4024 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1494 u85 85),Z5141,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2398,(R Z6723 u104 104),Z2398,Z2398⟩,(R u121 Z3137 121)⟩,⟨⟨(R u82 Z910 82),(R Z4355 u56 56),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u91 Z1584 91),(R Z5464 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,(R Z6998 u98 98),Z2616,Z2616⟩,Z3268⟩,⟨⟨(R u21 Z1105 21),Z4664,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5731,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z7449 u16 16) u80 80) u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3510⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3813,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u74 Z1352 74),Z4988,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u37 Z2290 37),(R (R Z6334 u16 16) u80 80),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2948 57),(R Z7804 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4104,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1511,(R Z5179 u56 56),Z1511,Z1511⟩,⟨Z2434,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2434,Z2434⟩,Z3178⟩,⟨⟨(R u27 Z941 27),Z4444,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1631 u16 16),(R Z5499 u56 56),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2649,(R (R Z7298 u16 16) u80 80),Z2649,Z2649⟩,Z3296⟩,⟨⟨Z1148,Z4728,Z1148,Z1148⟩,⟨Z1958,(R (R Z5775 u36 36) u56 56),Z1958,Z1958⟩,⟨Z2799,(R (R (R Z7467 u16 16) u80 80) u104 104),Z2799,Z2799⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4801 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u57 Z2070 57),(R Z5869 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2841,(R Z7646 u98 98),Z2841,Z2841⟩⟩,⟨⟨Z391,Z3862,Z391,Z391⟩,⟨(R u27 Z1395 27),Z5088,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2341,(R Z6494 u98 98),Z2341,Z2341⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4212,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1535,Z5366,Z1535,Z1535⟩,⟨(R u121 Z2525 121),(R (R Z6917 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3204⟩,⟨⟨(R u82 Z1018 82),Z4544,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5605,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2688,(R Z7373 u104 104),Z2688,Z2688⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1242,(R Z4842 u8 8),Z1242,Z1242⟩,⟨(R u44 Z2172 44),(R (R Z6234 u16 16) u80 80),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2896,(R Z7696 u98 98),Z2896,Z2896⟩⟩,⟨⟨(R u74 Z504 74),(R Z3976 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1428 91),Z5115,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2377,Z6580,Z2377,Z2377⟩,(R Z3101 u108 108)⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R Z4300 u56 56),(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨Z1553,Z5440,Z1553,Z1553⟩,⟨(R u82 Z2571 82),(R Z6974 u104 104),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3246⟩,⟨⟨(R u21 Z1044 21),Z4612,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5665 u36 36),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u37 Z2714 37),(R (R Z7435 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3443⟩⟩,⟨⟨⟨Z176,Z3763,Z176,Z176⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4883 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2233 44),(R (R Z6314 u16 16) u80 80),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2934 121),(R Z7757 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4036 u8 8) u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1499 u85 85),(R Z5152 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2407,Z6728,Z2407,Z2407⟩,(R u121 Z3144 121)⟩,⟨⟨(R u82 Z916 82),Z4368,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u91 Z1591 91),(R (R Z5469 u36 36) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2623,(R Z7013 u104 104),Z2623,Z2623⟩,Z3276⟩,⟨⟨Z1115,(R Z4680 u56 56),Z1115,Z1115⟩,⟨(R u101 Z1892 101),Z5737,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2781,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2781,Z2781⟩,Z3519⟩⟩,⟨⟨⟨Z293,Z3818,Z293,Z293⟩,⟨(R u91 Z1378 91),Z5021,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2299,(R (R Z6339 u16 16) u80 80),Z2299,Z2299⟩,⟨(R u57 Z2952 57),(R Z7813 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4120,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1515,Z5184,Z1515,Z1515⟩,⟨(R u44 Z2440 44),(R (R Z6790 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3183⟩,⟨⟨(R u91 Z971 91),Z4464,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1647,Z5507,Z1647,Z1647⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7303 u16 16) u80 80),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3300⟩,⟨⟨(R u21 Z1163 21),(R Z4752 u8 8),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1969 37),(R Z5781 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2803,(R (R Z7477 u16 16) u80 80),Z2803,Z2803⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1229,(R (R Z4809 u8 8) u56 56),Z1229,Z1229⟩,⟨(R u121 Z2102 121),Z6026,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2853,Z7654,Z2853,Z2853⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3873,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1399 27),(R Z5092 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2350 u38 38),Z6528,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z705,Z4244,Z705,Z705⟩,⟨Z1540,(R Z5377 u36 36),Z1540,Z1540⟩,⟨Z2542,(R (R (R Z6936 u16 16) u80 80) u98 98),Z2542,Z2542⟩,Z3208⟩,⟨⟨Z1025,(R Z4560 u36 36),Z1025,Z1025⟩,⟨(R Z1786 u36 36),Z5636,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2692,Z7397,Z2692,Z2692⟩,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3694,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1246,(R Z4852 u8 8),Z1246,Z1246⟩,⟨Z2211,(R Z6264 u104 104),Z2211,Z2211⟩,⟨(R Z2908 u104 104),(R Z7735 u98 98),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z3992 u8 8),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1447,Z5125,Z1447,Z1447⟩,⟨Z2381,(R Z6624 u104 104),Z2381,Z2381⟩,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z765 71),Z4316,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1560 27),Z5447,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u82 Z2582 82),Z6980,(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3258⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z4636 u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5694 u56 56),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u101 Z2732 101),(R (R Z7440 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3451⟩⟩,⟨⟨⟨Z187,Z3783,Z187,Z187⟩,⟨(R Z1330 u10 10),(R (R Z4894 u8 8) u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2242 44),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2940 121),(R Z7762 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z565,Z4052,Z565,Z565⟩,⟨Z1503,Z5163,Z1503,Z1503⟩,⟨Z2420,Z6770,Z2420,Z2420⟩,Z3158⟩,⟨⟨(R u82 Z924 82),Z4404,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u91 Z1598 91),Z5481,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2632,Z7026,Z2632,Z2632⟩,(R Z3286 u56 56)⟩,⟨⟨Z1135,(R Z4696 u56 56),Z1135,Z1135⟩,⟨(R u101 Z1898 101),Z5750,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2791,(R (R Z7458 u16 16) u80 80),Z2791,Z2791⟩,Z3525⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3830,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u91 Z1382 91),Z5033,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2311 101),(R (R Z6343 u16 16) u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2956 57),Z7835,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z656,(R Z4152 u36 36),Z656,Z656⟩,⟨Z1519,Z5214,Z1519,Z1519⟩,⟨(R u44 Z2447 44),Z6830,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3192⟩,⟨⟨(R u91 Z980 91),Z4496,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1655 u80 80),Z5521,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2675,(R Z7333 u98 98),Z2675,Z2675⟩,Z3304⟩,⟨⟨(R u71 Z1182 71),(R Z4757 u8 8),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 Z1996 101),Z5799,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2824,(R (R Z7481 u16 16) u80 80),Z2824,Z2824⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1196 u85 85),(R Z4763 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5847 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2831 u56 56),(R (R Z7486 u16 16) u80 80),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3840,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u91 Z1388 91),Z5072,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2322 101),(R Z6454 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z670 u69 69),(R Z4176 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1527,Z5265,Z1527,Z1527⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6851,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3197⟩,⟨⟨Z1008,(R Z4516 u36 36),Z1008,Z1008⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5583 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2680,Z7347,Z2680,Z2680⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1234,(R Z4826 u8 8),Z1234,Z1234⟩,⟨(R u44 Z2119 44),(R (R Z6044 u16 16) u80 80),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2858,(R Z7661 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u74 Z488 74),Z3880,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1404 27),Z5099,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2365,(R Z6552 u98 98),Z2365,Z2365⟩,(R u44 Z3069 44)⟩,⟨⟨(R u74 Z716 74),Z4272,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1545,Z5415,Z1545,Z1545⟩,⟨Z2558,(R (R Z6942 u16 16) u80 80),Z2558,Z2558⟩,Z3232⟩,⟨⟨(R u82 Z1030 82),(R Z4580 u36 36),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1799,Z5656,Z1799,Z1799⟩,⟨Z2698,(R (R Z7428 u16 16) u80 80),Z2698,Z2698⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3737,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1251,(R (R Z4859 u8 8) u36 36),Z1251,Z1251⟩,⟨(R Z2221 u108 108),(R (R Z6306 u16 16) u80 80),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2916 57),(R (R Z7743 u98 98) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4012 u8 8) u36 36),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1476,Z5132,Z1476,Z1476⟩,⟨Z2389,(R (R Z6716 u16 16) u80 80),Z2389,Z2389⟩,(R u57 Z3124 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4344,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1571 27),Z5461,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2606,(R Z6992 u98 98),Z2606,Z2606⟩,Z3264⟩,⟨⟨(R u21 Z1099 21),Z4656,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1882 37),(R Z5710 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2758,(R (R (R (R Z7445 u16 16) u80 80) u98 98) u104 104),Z2758,Z2758⟩,Z3465⟩⟩,⟨⟨⟨Z247,Z3799,Z247,Z247⟩,⟨(R u82 Z1348 82),(R Z4902 u8 8),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u37 Z2284 37),(R (R Z6327 u16 16) u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2945 121),Z7785,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4088,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1508,Z5176,Z1508,Z1508⟩,⟨Z2429,(R (R Z6782 u16 16) u80 80),Z2429,Z2429⟩,Z3173⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z4424,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R Z1627 u16 16),Z5491,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2645,(R (R Z7295 u16 16) u80 80),Z2645,Z2645⟩,Z3293⟩,⟨⟨(R u82 Z1140 82),(R Z4716 u56 56),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z1940 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2796,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2796,Z2796⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1206,(R Z4792 u8 8),Z1206,Z1206⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5851,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2837,Z7640,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z380 71),Z3859,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u91 Z1392 91),Z5083,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2332,Z6470,Z2332,Z2332⟩,(R u121 Z2981 121)⟩,⟨⟨Z681,Z4196,Z681,Z681⟩,⟨Z1532,(R Z5348 u56 56),Z1532,Z1532⟩,⟨(R u57 Z2490 57),Z6875,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3201⟩,⟨⟨(R Z1013 u18 18),Z4532,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5596,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2685,(R Z7357 u98 98),Z2685,Z2685⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1238,(R Z4836 u8 8),Z1238,Z1238⟩,⟨(R u74 Z2162 74),(R Z6070 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2890,(R Z7693 u98 98),Z2890,Z2890⟩⟩,⟨⟨(R u74 Z497 74),Z3886,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1425 91),(R Z5105 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2371,(R Z6560 u98 98),Z2371,Z2371⟩,Z3096⟩,⟨⟨Z737,Z4288,Z737,Z737⟩,⟨Z1550,Z5432,Z1550,Z1550⟩,⟨(R Z2565 u18 18),Z6971,(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3239⟩,⟨⟨Z1034,Z4596,Z1034,Z1034⟩,⟨Z1814,Z5660,Z1814,Z1814⟩,⟨(R u37 Z2708 37),(R (R Z7432 u16 16) u80 80),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3378⟩⟩,⟨⟨⟨Z172,Z3750,Z172,Z172⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4866 u8 8) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2227 44),(R (R (R Z6311 u16 16) u80 80) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2931 121),(R Z7754 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4028 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1495 u85 85),Z5146,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2401,Z6725,Z2401,Z2401⟩,(R u121 Z3138 121)⟩,⟨⟨(R u82 Z911 82),(R Z4356 u56 56),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u91 Z1585 91),(R Z5465 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2618,(R Z6999 u98 98),Z2618,Z2618⟩,Z3270⟩,⟨⟨Z1109,Z4668,Z1109,Z1109⟩,⟨(R u101 Z1889 101),(R Z5734 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7450 u16 16) u80 80) u98 98),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3512⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3814,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z5013 u36 36),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u37 Z2291 37),(R (R Z6336 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2949 57),(R Z7807 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4108 u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1512,Z5180,Z1512,Z1512⟩,⟨Z2435,(R (R Z6787 u16 16) u80 80),Z2435,Z2435⟩,Z3179⟩,⟨⟨(R u27 Z945 27),Z4452,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1636,(R Z5503 u56 56),Z1636,Z1636⟩,⟨Z2651,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2651,Z2651⟩,Z3297⟩,⟨⟨(R u21 Z1149 21),Z4732,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1959 37),(R Z5776 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2800,(R (R Z7474 u16 16) u80 80),Z2800,Z2800⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4802 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u57 Z2076 57),(R (R Z5970 u16 16) u80 80),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2843,(R Z7648 u98 98),Z2843,Z2843⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3864,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u27 Z1396 27),Z5089,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2342,(R Z6495 u98 98),Z2342,Z2342⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z702 74),(R Z4216 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1537,Z5370,Z1537,Z1537⟩,⟨(R u121 Z2529 121),Z6931,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3205⟩,⟨⟨(R u82 Z1019 82),Z4548,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z1737 u38 38),Z5606,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2689,Z7383,Z2689,Z2689⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1243,(R (R Z4845 u8 8) u56 56),Z1243,Z1243⟩,⟨(R u44 Z2175 44),(R (R Z6236 u16 16) u80 80),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2898,Z7702,Z2898,Z2898⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z3980 u8 8),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1429 91),Z5116,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2378,(R Z6606 u104 104),Z2378,Z2378⟩,(R Z3102 u108 108)⟩,⟨⟨(R u71 Z761 71),Z4304,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1554 27),Z5441,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2574 82),Z6976,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3251⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4616,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z5668 u36 36) u56 56),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3446⟩⟩,⟨⟨⟨Z184,Z3775,Z184,Z184⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4884 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2235 44),(R (R Z6315 u16 16) u80 80),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2935 121),(R Z7758 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4040 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1500,(R Z5154 u36 36),Z1500,Z1500⟩,⟨Z2414,Z6729,Z2414,Z2414⟩,(R u121 Z3149 121)⟩,⟨⟨(R u82 Z918 82),Z4380,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u91 Z1592 91),(R Z5470 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2626,(R Z7015 u104 104),Z2626,Z2626⟩,Z3277⟩,⟨⟨(R u82 Z1132 82),Z4684,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1894 101),(R Z5747 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2784,(R (R Z7455 u16 16) u80 80),Z2784,Z2784⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3820,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u91 Z1379 91),Z5022,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),(R (R Z6340 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2953 57),(R Z7816 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z645,Z4128,Z645,Z645⟩,⟨Z1516,(R Z5187 u56 56),Z1516,Z1516⟩,⟨(R u44 Z2441 44),(R (R Z6791 u16 16) u80 80),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3186⟩,⟨⟨(R u91 Z973 91),Z4472,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1650,Z5508,Z1650,Z1650⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7304 u16 16) u80 80),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3301⟩,⟨⟨(R Z1173 u7 7),(R Z4753 u8 8),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u37 Z1970 37),(R (R Z5783 u36 36) u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2804,(R (R Z7478 u16 16) u80 80),Z2804,Z2804⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1230,(R Z4811 u8 8),Z1230,Z1230⟩,⟨(R u121 Z2106 121),Z6028,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2854,Z7655,Z2854,Z2854⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3874,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1400 27),Z5093,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2351 u38 38),(R Z6536 u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z706,Z4248,Z706,Z706⟩,⟨Z1541,(R (R Z5378 u36 36) u56 56),Z1541,Z1541⟩,⟨Z2544,(R (R Z6937 u16 16) u80 80),Z2544,Z2544⟩,Z3209⟩,⟨⟨(R u82 Z1026 82),(R Z4564 u36 36),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1787 u36 36),(R Z5639 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2693,(R (R Z7423 u16 16) u80 80),Z2693,Z2693⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1247,(R (R Z4855 u8 8) u56 56),Z1247,Z1247⟩,⟨Z2214,(R (R Z6301 u16 16) u80 80),Z2214,Z2214⟩,⟨(R Z2909 u104 104),(R Z7737 u98 98),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z3996 u8 8),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u21 Z1449 21),Z5127,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2382,(R Z6628 u104 104),Z2382,Z2382⟩,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z768 71),Z4320,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1564 27),Z5451,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u82 Z2585 82),(R Z6982 u98 98),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3259⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4640,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5702 u56 56),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u101 Z2734 101),(R (R Z7441 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3456⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3784,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R Z1331 u10 10) u18 18),(R (R Z4898 u8 8) u56 56),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R (R Z6319 u16 16) u80 80) u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2941 121),(R Z7763 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4060,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1504,Z5165,Z1504,Z1504⟩,⟨Z2421,Z6773,Z2421,Z2421⟩,Z3160⟩,⟨⟨(R u82 Z927 82),(R Z4408 u56 56),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1606,Z5487,Z1606,Z1606⟩,⟨Z2639,Z7027,Z2639,Z2639⟩,(R Z3288 u56 56)⟩,⟨⟨Z1136,Z4700,Z1136,Z1136⟩,⟨(R u101 Z1899 101),Z5751,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2792,(R (R Z7459 u16 16) u80 80),Z2792,Z2792⟩,Z3539⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3833,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1383 91),(R Z5038 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2313 101),(R (R Z6344 u16 16) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2973 121),Z7836,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4156,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1520,Z5215,Z1520,Z1520⟩,⟨Z2449,Z6833,Z2449,Z2449⟩,Z3193⟩,⟨⟨Z985,(R Z4500 u56 56),Z985,Z985⟩,⟨(R Z1656 u80 80),Z5529,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2676,Z7337,Z2676,Z2676⟩,Z3305⟩,⟨⟨Z1183,(R (R Z4758 u8 8) u36 36),Z1183,Z1183⟩,⟨(R u101 (R u71 Z1997 71) 101),Z5800,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R Z2827 u56 56),(R (R Z7482 u16 16) u80 80),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1201,(R (R Z4764 u8 8) u56 56),Z1201,Z1201⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5848 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2833,(R (R Z7487 u16 16) u80 80),Z2833,Z2833⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3841,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u91 Z1389 91),Z5073,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2325,(R Z6456 u98 98),Z2325,Z2325⟩,(R u121 Z2978 121)⟩,⟨⟨Z671,Z4180,Z671,Z671⟩,⟨Z1528,Z5267,Z1528,Z1528⟩,⟨(R (R Z2485 u80 80) u104 104),Z6853,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3198⟩,⟨⟨(R Z1010 u18 18),Z4520,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5587,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2681,(R Z7353 u98 98),Z2681,Z2681⟩,Z3310⟩⟩,⟨⟨⟨Z88,Z3661,Z88,Z88⟩,⟨Z1235,(R Z4827 u8 8),Z1235,Z1235⟩,⟨Z2122,Z6054,Z2122,Z2122⟩,⟨Z2886,Z7680,Z2886,Z2886⟩⟩,⟨⟨(R u74 Z489 74),Z3881,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1421 91),Z5100,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2367,(R Z6554 u98 98),Z2367,Z2367⟩,Z3074⟩,⟨⟨Z717,(R Z4276 u36 36),Z717,Z717⟩,⟨Z1546,Z5417,Z1546,Z1546⟩,⟨Z2562,(R (R Z6943 u16 16) u80 80),Z2562,Z2562⟩,Z3233⟩,⟨⟨(R u82 Z1031 82),(R Z4584 u36 36),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1801,Z5657,Z1801,Z1801⟩,⟨Z2699,(R (R Z7429 u16 16) u80 80),Z2699,Z2699⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3739,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1252,(R (R Z4861 u8 8) u36 36),Z1252,Z1252⟩,⟨Z2222,(R (R Z6308 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u57 Z2923 57),(R (R Z7744 u98 98) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4016 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1477,Z5135,Z1477,Z1477⟩,⟨Z2392,Z6720,Z2392,Z2392⟩,(R u121 Z3132 121)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4348,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u27 Z1572 27),Z5462,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2613,(R (R Z6993 u98 98) u104 104),Z2613,Z2613⟩,Z3265⟩,⟨⟨(R u21 Z1103 21),(R Z4659 u56 56),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1883 37),(R Z5712 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2771,(R (R (R Z7447 u16 16) u80 80) u98 98),Z2771,Z2771⟩,Z3508⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3810,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4903 u8 8),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u37 Z2285 37),(R (R Z6328 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2946,Z7796,Z2946,Z2946⟩⟩,⟨⟨Z621,Z4092,Z621,Z621⟩,⟨Z1509,Z5177,Z1509,Z1509⟩,⟨Z2430,(R (R (R Z6783 u16 16) u80 80) u98 98),Z2430,Z2430⟩,Z3174⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4428,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1628,Z5492,Z1628,Z1628⟩,⟨Z2646,(R (R Z7296 u16 16) u80 80),Z2646,Z2646⟩,Z3294⟩,⟨⟨Z1141,(R Z4720 u56 56),Z1141,Z1141⟩,⟨(R u101 Z1941 101),(R Z5771 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2797,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2797,Z2797⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1212,(R (R Z4795 u8 8) u56 56),Z1212,Z1212⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5852,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2839,(R Z7643 u98 98),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z382 71),Z3860,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1393 91),(R Z5084 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2335,Z6478,Z2335,Z2335⟩,(R u121 Z2982 121)⟩,⟨⟨Z691,Z4200,Z691,Z691⟩,⟨Z1533,Z5350,Z1533,Z1533⟩,⟨(R u121 Z2516 121),Z6882,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3202⟩,⟨⟨(R Z1015 u18 18),Z4536,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5601,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2686,(R Z7358 u98 98),Z2686,Z2686⟩,Z3314⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3668,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1240,(R Z4838 u8 8),Z1240,Z1240⟩,⟨(R (R Z2164 u98 98) u108 108),Z6094,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2892,(R Z7694 u98 98),Z2892,Z2892⟩⟩,⟨⟨(R u74 Z498 74),Z3888,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1426 91),Z5109,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,(R Z6562 u98 98),Z2374,Z2374⟩,(R Z3099 u108 108)⟩,⟨⟨(R (R Z745 u7 7) u16 16),Z4292,(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,⟨Z1551,Z5436,Z1551,Z1551⟩,⟨(R Z2567 u18 18),(R Z6972 u98 98),(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3240⟩,⟨⟨Z1035,Z4604,Z1035,Z1035⟩,⟨Z1817,Z5661,Z1817,Z1817⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7433 u16 16) u80 80),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3380⟩⟩,⟨⟨⟨Z173,Z3754,Z173,Z173⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4869 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2229 44),(R (R (R Z6312 u16 16) u80 80) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2932 121),(R Z7755 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4032 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1496,(R Z5150 u36 36),Z1496,Z1496⟩,⟨Z2403,Z6726,Z2403,Z2403⟩,(R u121 Z3142 121)⟩,⟨⟨(R u82 Z913 82),Z4360,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u91 Z1586 91),(R Z5466 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2620,Z7006,Z2620,Z2620⟩,Z3271⟩,⟨⟨Z1110,Z4672,Z1110,Z1110⟩,⟨(R u101 Z1890 101),Z5735,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2778 u38 38),(R (R (R Z7451 u16 16) u80 80) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3515⟩⟩,⟨⟨⟨Z287,Z3816,Z287,Z287⟩,⟨(R u27 Z1364 27),(R Z5014 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2294 37),(R (R Z6337 u16 16) u80 80),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2950 57),(R Z7808 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4112,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1513,Z5181,Z1513,Z1513⟩,⟨(R u44 Z2436 44),(R (R Z6788 u16 16) u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3180⟩,⟨⟨(R u27 Z954 27),(R Z4456 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1643,(R Z5505 u56 56),Z1643,Z1643⟩,⟨Z2656,(R (R Z7301 u16 16) u80 80),Z2656,Z2656⟩,Z3298⟩,⟨⟨(R u21 Z1150 21),(R (R Z4741 u8 8) u36 36),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1960 37),(R (R Z5779 u36 36) u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2801,(R (R Z7475 u16 16) u80 80),Z2801,Z2801⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4803 u8 8) u36 36),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),(R (R Z5972 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2845,(R Z7649 u98 98),Z2845,Z2845⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨(R u27 Z1397 27),Z5090,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2345,(R Z6496 u98 98),Z2345,Z2345⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z703 74),Z4224,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1538,Z5372,Z1538,Z1538⟩,⟨Z2537,(R (R Z6934 u16 16) u80 80),Z2537,Z2537⟩,Z3206⟩,⟨⟨Z1021,Z4552,Z1021,Z1021⟩,⟨Z1765,Z5607,Z1765,Z1765⟩,⟨Z2690,Z7386,Z2690,Z2690⟩,Z3326⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1244,(R Z4847 u8 8),Z1244,Z1244⟩,⟨Z2181,(R Z6254 u98 98),Z2181,Z2181⟩,⟨Z2900,Z7721,Z2900,Z2900⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z3984 u8 8),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1430 91),Z5120,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2379,(R Z6608 u104 104),Z2379,Z2379⟩,(R Z3103 u108 108)⟩,⟨⟨Z763,Z4308,Z763,Z763⟩,⟨(R u27 Z1558 27),Z5443,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2578,Z6978,Z2578,Z2578⟩,Z3252⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4624,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5689 u56 56),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7438 u16 16) u80 80),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3447⟩⟩,⟨⟨⟨Z185,Z3776,Z185,Z185⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4885 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2236 44),(R (R Z6316 u16 16) u80 80),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2937 121),(R Z7759 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4044 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1501,(R Z5155 u36 36),Z1501,Z1501⟩,⟨Z2415,Z6730,Z2415,Z2415⟩,(R u121 Z3150 121)⟩,⟨⟨(R u82 Z920 82),(R Z4384 u36 36),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u91 Z1596 91),(R Z5471 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2627,Z7023,Z2627,Z2627⟩,Z3280⟩,⟨⟨(R u82 Z1133 82),Z4688,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1895 101),(R Z5748 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2788,(R (R Z7456 u16 16) u80 80),Z2788,Z2788⟩,Z3522⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3823,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u91 Z1380 91),Z5026,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),(R (R Z6341 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2954 57),(R Z7817 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z647,Z4140,Z647,Z647⟩,⟨Z1517,Z5190,Z1517,Z1517⟩,⟨Z2443,(R (R Z6792 u16 16) u80 80),Z2443,Z2443⟩,Z3187⟩,⟨⟨(R u91 Z977 91),(R Z4476 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1653 u80 80),Z5509,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7305 u16 16) u80 80),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3302⟩,⟨⟨(R u71 Z1180 71),(R Z4755 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u37 Z1972 37),Z5789,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2805,(R (R Z7479 u16 16) u80 80),Z2805,Z2805⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3644,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1231,(R (R Z4816 u8 8) u36 36),Z1231,Z1231⟩,⟨(R u121 Z2109 121),(R (R Z6041 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2855,Z7656,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1401 27),Z5095,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2353 u38 38),(R (R Z6538 u98 98) u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z707,Z4252,Z707,Z707⟩,⟨Z1542,(R Z5379 u36 36),Z1542,Z1542⟩,⟨Z2547,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2547,Z2547⟩,Z3210⟩,⟨⟨(R u82 Z1027 82),(R Z4568 u36 36),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1788 u36 36),(R Z5647 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2695,(R (R (R Z7424 u16 16) u80 80) u98 98),Z2695,Z2695⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3725,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1248,(R Z4856 u8 8),Z1248,Z1248⟩,⟨(R Z2217 u108 108),(R (R Z6302 u16 16) u80 80),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2910 u104 104),(R Z7738 u98 98),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z512,(R Z4000 u8 8),Z512,Z512⟩,⟨(R u21 Z1455 21),(R Z5128 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2385,Z6668,Z2385,Z2385⟩,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z770 71),Z4324,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1565 27),Z5452,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2588 u98 98),Z6986,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3260⟩,⟨⟨Z1095,Z4644,Z1095,Z1095⟩,⟨(R u37 Z1878 37),(R Z5703 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2738 101),(R (R Z7442 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3460⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3786,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u82 Z1344 82),(R (R Z4899 u8 8) u56 56),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2276,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2276,Z2276⟩,⟨(R u121 Z2942 121),(R Z7764 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u44 Z585 44),Z4064,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1505,Z5171,Z1505,Z1505⟩,⟨Z2424,Z6774,Z2424,Z2424⟩,Z3166⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4412,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨Z1608,Z5488,Z1608,Z1608⟩,⟨Z2641,Z7029,Z2641,Z2641⟩,(R Z3290 u56 56)⟩,⟨⟨Z1137,Z4704,Z1137,Z1137⟩,⟨(R u101 Z1901 101),(R Z5761 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2793,(R (R Z7460 u16 16) u80 80),Z2793,Z2793⟩,Z3546⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3835,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u91 Z1384 91),Z5039,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2316 101),(R (R Z6346 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2974 121),Z7846,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4160,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1522,Z5221,Z1522,Z1522⟩,⟨(R u44 Z2452 44),(R Z6842 u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3194⟩,⟨⟨Z989,Z4504,Z989,Z989⟩,⟨(R Z1657 u80 80),(R Z5538 u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2677,Z7338,Z2677,Z2677⟩,Z3306⟩,⟨⟨(R u71 Z1184 71),(R Z4759 u8 8),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z1998 101),(R Z5819 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2828 u56 56),(R (R Z7483 u16 16) u80 80),(R Z2828 u56 56),(R Z2828 u56 56)⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33010 ok33010)
