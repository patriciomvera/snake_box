import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s18484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131956428505099) (lf 57349) (lf 57349)) (node (lf 106114751783081) (lf 103363220307976) (lf 106114751783081) (lf 106114751783081)) (lf 14967070931) (lf 1153061709118554302)) (node (node (lf 9887652997285959254020) (lf 9297996766251510611992) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35738222026805) (lf 108863462883376) (lf 35738222026805) (lf 35738222026805)) (lf 130307497681093) (lf 3211553)) (node (node (lf 85232590957989897410068490) (lf 8265105202209998159902) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197728417) (lf 130854501072956) (lf 141300197728417) (lf 141300197728417)) (lf 1958123) (lf 3309933)) (node (node (lf 15503515783) (lf 9298167918430513791028) (lf 15503515783) (lf 15503515783)) (lf 15906480325) (lf 8121131109) (lf 139651063988252))) (node (node (node (lf 872488965) (lf 1144052856904466556) (lf 872488965) (lf 872488965)) (node (lf 8855301943827497287824) (lf 108861046964236) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 69825498701911) (lf 14167680481138641207360)) (node (node (lf 792721505079361672) (lf 1008893184392282140) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 139101174472891) (lf 140750776959046) (lf 139101174472891) (lf 139101174472891)) (lf 128108608643271) (lf 3473717)) (node (node (lf 105014166282395) (lf 963880282695057448) (lf 105014166282395) (lf 105014166282395)) (node (lf 1859779) (lf 129757942218856) (lf 1859779) (lf 1859779)) (lf 132507057627309) (lf 3416479)) (node (node (lf 1044931881915957384) (lf 1026930679088971840) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 22549364814) (lf 16443416757) (lf 109964250431534))) (node (node (node (lf 13355901063) (lf 131956428898400) (lf 13355901063) (lf 13355901063)) (node (lf 104465954029718) (lf 7231970430594467725324) (lf 104465954029718) (lf 104465954029718)) (lf 9371954918371161194654) (lf 141303956250849)) (node (node (lf 116560313385106) (lf 1035926877187244060) (lf 116560313385106) (lf 116560313385106)) (node (lf 4228341807) (lf 108861986488346) (lf 4228341807) (lf 4228341807)) (lf 66527500738601) (lf 3440961)) (node (node (lf 10625756967207516225560) (lf 1135039058768003112) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 127007083520135) (lf 8781695123058330501190) (lf 127007083520135) (lf 127007083520135)) (lf 9372026984762366017742) (lf 107214867136570)) (node (node (lf 33538393350157) (lf 9150593983432754987092) (lf 33538393350157) (lf 33538393350157)) (lf 16443416773) (lf 16980599019) (lf 1144021520219095098))) (node (node (node (lf 92919001391241) (lf 6862900447727854010392) (lf 92919001391241) (lf 92919001391241)) (node (lf 12953526441) (lf 103364830920736) (lf 12953526441) (lf 12953526441)) (lf 17248821409) (lf 3227913)) (node (node (lf 1253401) (lf 138554572242972) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 8781442900588476366880) (lf 1581121) (lf 1581121)) (lf 132506789159081) (lf 3293521)) (node (node (lf 1008911880453030032) (lf 8412553062806469427246) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 647235) (lf 1153054011731837160) (lf 878307490654584856)) (node (node (lf 1360147564766552102) (lf 1117024664419237990) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 5839167513) (lf 16980598973) (lf 16107765955)))) (node (node (node (node (lf 548871) (lf 1135030264486920288) (lf 548871) (lf 548871)) (node (lf 132504104607919) (lf 129751499767816) (lf 132504104607919) (lf 132504104607919)) (lf 16980386011) (lf 2105473)) (node (node (lf 112159850864772) (lf 7896161310237346398232) (lf 112159850864772) (lf 112159850864772)) (node (lf 33539064438813) (lf 108864268189756) (lf 33539064438813) (lf 33539064438813)) (lf 134706081079493) (lf 3408169)) (node (node (lf 119859250970779) (lf 8412490009113151242280) (lf 119859250970779) (lf 119859250970779)) (node (lf 141300197630113) (lf 129755526299716) (lf 141300197630113) (lf 141300197630113)) (lf 68726792478821) (lf 3391859)) (node (node (lf 57727649128457) (lf 8486457139288823463994) (lf 57727649128457) (lf 57727649128457)) (lf 15906480269) (lf 8389566517) (lf 1116999920575774750))) (node (node (node (lf 1122437) (lf 109962438246440) (lf 1122437) (lf 1122437)) (node (lf 169332575764533) (lf 84671790792716) (lf 169332575764533) (lf 169332575764533)) (lf 105784551419033653416149022) (lf 141304358969585)) (node (node (lf 1728659) (lf 810740295393411100) (lf 1728659) (lf 1728659)) (node (lf 139101174472885) (lf 140752387571806) (lf 139101174472885) (lf 139101174472885)) (lf 131407143526599) (lf 3408183)) (node (node (lf 122606218076311) (lf 8265096200508301541416) (lf 122606218076311) (lf 122606218076311)) (node (lf 1459221259480481796) (lf 140753327095916) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8855504637150434525356) (lf 3383707)) (node (node (lf 11745468579) (lf 1117024661869101120) (lf 11745468579) (lf 11745468579)) (lf 22549364814) (lf 141303956283625) (lf 878307492533633076))) (node (node (node (lf 1188963496369373188) (lf 138554572406908) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3825639449) (lf 8707754992490189996044) (lf 3825639449) (lf 3825639449)) (lf 1843297) (lf 9482770506747171700960)) (node (node (lf 1237015) (lf 16107765788) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 8707745992987516633114) (lf 8523341871) (lf 8523341871)) (lf 136905372803303) (lf 3195205)) (node (node (lf 106113677910161) (lf 1144024268058640428) (lf 106113677910161) (lf 106113677910161)) (lf 8486466154191170060422) (lf 9372026984762097385646) (lf 116561319952468)) (node (node (lf 12685025453) (lf 1080989269256601686) (lf 12685025453) (lf 12685025453)) (lf 5839151175) (lf 17114816699) (lf 1008913531800387648))) (node (node (node (lf 6198790635083801870468) (lf 6862945483724127797272) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16711622825) (lf 127554087092256) (lf 16711622825) (lf 16711622825)) (lf 15772459235) (lf 3244301)) (node (node (lf 10268893321) (lf 8264898036627138740254) (lf 10268893321) (lf 10268893321)) (node (lf 70922862469153) (lf 8707863089876363362336) (lf 70922862469153) (lf 70922862469153)) (lf 8855486620552901755048) (lf 3318163)) (node (node (lf 1368103) (lf 963880283097710638) (lf 1368103) (lf 1368103)) (lf 1695949) (lf 1153054011597586608) (lf 1008913529116033048)) (node (node (lf 131403519221927) (lf 76974940848136) (lf 131403519221927) (lf 131403519221927)) (lf 8120967253) (lf 16980549869) (lf 963886881576763476)))) (node (node (node (node (lf 1597573) (lf 131956831969382) (lf 1597573) (lf 1597573)) (node (lf 106114751766673) (lf 8781541966586139164680) (lf 106114751766673) (lf 106114751766673)) (lf 16980385997) (lf 70927023808609)) (node (node (lf 88520417976457) (lf 9150548914451132366872) (lf 88520417976457) (lf 88520417976457)) (node (lf 35738221912093) (lf 122058944790596) (lf 35738221912093) (lf 35738221912093)) (lf 1099005867797004484) (lf 3408175)) (node (node (lf 33537051025421) (lf 6862999535715749363752) (lf 33537051025421) (lf 33537051025421)) (node (lf 9445602264933595480224) (lf 127556637229126) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1639370194860933164) (lf 3408249)) (node (node (lf 97318121824393) (lf 1080987068354265146) (lf 97318121824393) (lf 97318121824393)) (lf 909391) (lf 16712114405) (lf 1008913530189774888))) (node (node (node (lf 1613957) (lf 131952939237420) (lf 1613957) (lf 1613957)) (node (lf 134153036562613) (lf 96766418878476) (lf 134153036562613) (lf 134153036562613)) (lf 123710025162911) (lf 141304358904001)) (node (node (lf 14295441555) (lf 1134999473395925020) (lf 14295441555) (lf 14295441555)) (node (lf 1135012671898730676) (lf 130857722298476) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 1071984270166999206) (lf 3359035)) (node (node (lf 999903581619609750) (lf 9150548923247225389096) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 7822338331541218279556) (lf 8191246189211708604484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1957999) (lf 3309953)) (node (node (lf 15772000419) (lf 1026938376207237206) (lf 15772000419) (lf 15772000419)) (lf 14430134419) (lf 140754200461496) (lf 1116999922052169780))) (node (node (node (lf 84122371432583) (lf 1008889885857382424) (lf 84122371432583) (lf 84122371432583)) (node (lf 8120705081) (lf 9445777877827245113356) (lf 8120705081) (lf 8120705081)) (lf 6510338081) (lf 9482770504547611443392)) (node (node (lf 10671562903) (lf 1144031961552699420) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 103364830920736) (lf 12953575583) (lf 12953575583)) (lf 128108608430249) (lf 3211591)) (node (node (lf 123705863905425) (lf 9150611975841031946284) (lf 123705863905425) (lf 123705863905425)) (lf 128106595147913) (lf 132507192107185) (lf 125357412974692)) (node (node (lf 15906349229) (lf 1135039062526099552) (lf 15906349229) (lf 15906349229)) (lf 118211661586583) (lf 2072701) (lf 1116999922857476160))) (node (node (node (lf 7379454317793767399558) (lf 6862999526919656341528) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1414197357364871227) (lf 1540156) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 8634112179769926238370) (lf 3490073)) (node (node (lf 12416393353) (lf 9150395795362336374814) (lf 12416393353) (lf 12416393353)) (node (lf 106115691421873) (lf 108863462883376) (lf 106115691421873) (lf 106115691421873)) (lf 1925227) (lf 3359079)) (node (node (lf 11342766243) (lf 8486340042399976734772) (lf 11342766243) (lf 11342766243)) (lf 1695939) (lf 2007267) (lf 1144021517937393688)) (node (node (lf 1071961176731410598) (lf 107761266884616) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1549304248956272724) (lf 70927023726687) (lf 1135023667417153620)))) (node (node (node (node (lf 1335443) (lf 138554572824700) (lf 1335443) (lf 1335443)) (node (lf 132503030800529) (lf 87970325725196) (lf 132503030800529) (lf 132503030800529)) (lf 138553499271372) (lf 70926889590849)) (node (node (lf 87970662154376) (lf 9298194924635115274264) (lf 87970662154376) (lf 87970662154376)) (node (lf 68723570745373) (lf 122059079008326) (lf 68723570745373) (lf 68723570745373)) (lf 61029808365639) (lf 3309873)) (node (node (lf 52229017165851) (lf 1080966176425066536) (lf 52229017165851) (lf 52229017165851)) (node (lf 581699) (lf 127558247841886) (lf 581699) (lf 581699)) (lf 139104396091627) (lf 3539321)) (node (node (lf 128104984289417) (lf 9150620990736868098106) (lf 128104984289417) (lf 128104984289417)) (lf 14966972615) (lf 16980549845) (lf 109964250415148))) (node (node (node (lf 4764803079) (lf 131954281414720) (lf 4764803079) (lf 4764803079)) (node (lf 1515671) (lf 122055186694156) (lf 1515671) (lf 1515671)) (lf 140202699579551) (lf 141304224751809)) (node (node (lf 14295670937) (lf 810743593928343580) (lf 14295670937) (lf 14295670937)) (node (lf 4362592315) (lf 8560009910810986151962) (lf 4362592315) (lf 4362592315)) (lf 1908841) (lf 3277117)) (node (node (lf 35736342749213) (lf 1080990365681238056) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027736550504854511682) (lf 8781713136357328388164) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 132507192058031) (lf 107213659177000)) (node (node (lf 128655344124076) (lf 131956697792612) (lf 128655344124076) (lf 128655344124076)) (lf 7852433477) (lf 8523849851) (lf 1008913531397734458))) (node (node (node (lf 92918464454789) (lf 1134990677302804504) (lf 92918464454789) (lf 92918464454789)) (node (lf 12953526453) (lf 127553684439066) (lf 12953526453) (lf 12953526453)) (lf 8657838113) (lf 3514795)) (node (node (lf 10671546503) (lf 1035953265466703900) (lf 10671546503) (lf 10671546503)) (node (lf 17114325179) (lf 127554087092256) (lf 17114325179) (lf 17114325179)) (lf 136904835899593) (lf 3178833)) (node (node (lf 1008894837821472912) (lf 6862999539014284247086) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1044945627757707400) (lf 141303419347177) (lf 138551552508028)) (node (node (lf 130304812884109) (lf 9150621013826612281444) (lf 130304812884109) (lf 130304812884109)) (lf 122060220711062) (lf 14020102025499227619388) (lf 117661167542358))) (node (node (node (lf 1155085) (lf 7896044216647034552344) (lf 1155085) (lf 1155085)) (node (lf 12685107355) (lf 1900648) (lf 12685107355) (lf 12685107355)) (lf 13134604257418583777378) (lf 3490077)) (node (node (lf 32437673631771) (lf 9150422816960100646942) (lf 32437673631771) (lf 32437673631771)) (node (lf 141300197744801) (lf 107764756545596) (lf 141300197744801) (lf 141300197744801)) (lf 16846266603) (lf 3309929)) (node (node (lf 11745419427) (lf 1144024268595511348) (lf 11745419427) (lf 11745419427)) (lf 1925315) (lf 1859795) (lf 123158389325852)) (node (node (lf 35737416605737) (lf 140746616209416) (lf 35737416605737) (lf 35737416605737)) (lf 1827035) (lf 141304358887647) (lf 1135024766928781398))))) (node (node (node (node (node (lf 155653) (lf 131956428505155) (lf 155653) (lf 155653)) (node (lf 97318524493969) (lf 107761266884616) (lf 97318524493969) (lf 97318524493969)) (lf 16846151899) (lf 1153061709118423230)) (node (node (lf 95117487743109) (lf 963880281621315608) (lf 95117487743109) (lf 95117487743109)) (node (lf 35738222026781) (lf 127555160834096) (lf 35738222026781) (lf 35738222026781)) (lf 134706081112293) (lf 3277089)) (node (node (lf 120409073868947) (lf 1080987066475216926) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 140750105870396) (lf 106115288670369) (lf 106115288670369)) (lf 1925347) (lf 3285391)) (node (node (lf 8486285992611741450374) (lf 9298276004821570879540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13758931085) (lf 8121131061) (lf 878307491057238046))) (node (node (node (lf 4630585349) (lf 16107307036) (lf 4630585349) (lf 4630585349)) (node (lf 8855301943827363070096) (lf 129751768203276) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 53332690001951) (lf 141304359002361)) (node (node (lf 1204243) (lf 131951998779420) (lf 1204243) (lf 1204243)) (node (lf 103916399665325) (lf 127558247841886) (lf 103916399665325) (lf 103916399665325)) (lf 131407277777095) (lf 3506485)) (node (node (lf 122606352326811) (lf 1026930677478359080) (lf 122606352326811) (lf 122606352326811)) (node (lf 1613893) (lf 130857453863016) (lf 1613893) (lf 1613893)) (lf 139104127590573) (lf 3441021)) (node (node (lf 1044936279962468488) (lf 1117002671636545600) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 22549364814) (lf 2039929) (lf 1008913530592428078))) (node (node (node (lf 13356032135) (lf 1117018061578109028) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 8560136003903971360780) (lf 1515577) (lf 1515577)) (lf 9371954918371161129118) (lf 141303956250817)) (node (node (lf 954862087250788484) (lf 1116991671687872540) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 4228341791) (lf 129752707727386) (lf 4228341791) (lf 4228341791)) (lf 1621361843598295080) (lf 3473729)) (node (node (lf 88521357598865) (lf 9150422824656682041388) (lf 88521357598865) (lf 88521357598865)) (node (lf 8486466157489772093634) (lf 9445795942803289505896) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9372026984762366017710) (lf 107215269789760)) (node (node (lf 59927477755949) (lf 1144046260975550548) (lf 59927477755949) (lf 59927477755949)) (lf 1745093) (lf 16980598971) (lf 109964250579008))) (node (node (node (lf 110511187435657) (lf 8264852997332330070040) (lf 110511187435657) (lf 110511187435657)) (node (lf 12953526425) (lf 107762877497376) (lf 12953526425) (lf 12953526425)) (lf 140752589668512) (lf 3326217)) (node (node (lf 2214797321) (lf 139654083887132) (lf 2214797321) (lf 2214797321)) (node (lf 35738221944865) (lf 8560136014899087638560) (lf 35738221944865) (lf 35738221944865)) (lf 136904835670185) (lf 3342673)) (node (node (lf 1368227) (lf 8486340039101441851438) (lf 1368227) (lf 1368227)) (lf 876623) (lf 1085498367919587504) (lf 109964250251288)) (node (node (lf 11879702695) (lf 1135043461646352504) (lf 11879702695) (lf 11879702695)) (lf 8120967255) (lf 17249050869) (lf 136352865214584)))) (node (node (node (node (lf 1106053) (lf 1144037463741677664) (lf 1106053) (lf 1106053)) (node (lf 132503030849681) (lf 130851011411976) (lf 132503030849681) (lf 132503030849681)) (lf 16980336853) (lf 70927023841401)) (node (node (lf 918828891648401540) (lf 8265096191712208519192) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 68723570860077) (lf 127555966140476) (lf 68723570860077) (lf 68723570860077)) (lf 9003074085041039229124) (lf 3424553)) (node (node (lf 119859250946194) (lf 8486276985408123666472) (lf 119859250946194) (lf 119859250946194)) (node (lf 7121298999747529801888) (lf 130855037943876) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 59930565189677) (lf 3539315)) (node (node (lf 57728185999369) (lf 8265105217603160948794) (lf 57728185999369) (lf 57728185999369)) (lf 1695823) (lf 7852564533) (lf 1144021518340046878))) (node (node (node (lf 13221568645) (lf 1026913083681701928) (lf 13221568645) (lf 13221568645)) (node (lf 169332575797301) (lf 8559982881516640485388) (lf 169332575797301) (lf 169332575797301)) (lf 105785658228184424664121374) (lf 141304358969569)) (node (node (lf 10403111059) (lf 837761893560287260) (lf 10403111059) (lf 10403111059)) (node (lf 139101174472877) (lf 129757942218856) (lf 139101174472877) (lf 139101174472877)) (lf 131407143526567) (lf 3424567)) (node (node (lf 999887088878043286) (lf 1080980470076440616) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 11953940565910645915652) (lf 140753461313646) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9298240007368015970476) (lf 3408255)) (node (node (lf 12550791341) (lf 1135039060378615872) (lf 12550791341) (lf 12550791341)) (lf 2752608) (lf 141303956185273) (lf 109964250480692))) (node (node (node (lf 1188972292462395396) (lf 139654084034686) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8120639541) (lf 9445624755439914237964) (lf 8120639541) (lf 8120639541)) (lf 794719) (lf 9482770506747171700928)) (node (node (lf 2080579607) (lf 139651399532572) (lf 2080579607) (lf 2080579607)) (node (lf 8523341855) (lf 9445615755937240875034) (lf 8523341855) (lf 8523341855)) (lf 132506789404873) (lf 3227973)) (node (node (lf 123705863954577) (lf 1080987067414741036) (lf 123705863954577) (lf 123705863954577)) (lf 8486466157489704943750) (lf 9372022478413690945710) (lf 117657408553027)) (node (node (lf 11879686285) (lf 1080989269927690336) (lf 11879686285) (lf 11879686285)) (lf 6376054855) (lf 16846250171) (lf 1026927930309902400))) (node (node (node (lf 7379382255801213173892) (lf 1080958478769815576) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16711622809) (lf 129753110380576) (lf 16711622809) (lf 16711622809)) (lf 15369789603) (lf 3293453)) (node (node (lf 88520954929289) (lf 8264925058224903012382) (lf 88520954929289) (lf 88520954929289)) (node (lf 96718788228421268288241712) (lf 8781650066171335786528) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 9150634525732254580904) (lf 3514795)) (node (node (lf 3154452519) (lf 1117002670428586030) (lf 3154452519) (lf 3154452519)) (lf 1679555) (lf 1007715) (lf 131954482806808)) (node (node (lf 131404458762415) (lf 76974940848136) (lf 131404458762415) (lf 131404458762415)) (lf 6510256153) (lf 16980549821) (lf 1008922877850550356)))) (node (node (node (node (lf 1204359) (lf 1117019164512288870) (lf 1204359) (lf 1204359)) (node (lf 132504104607917) (lf 9445624753240890982408) (lf 132504104607917) (lf 132504104607917)) (lf 1135030266031145164) (lf 70927023808577)) (node (node (lf 97316510998665) (lf 9150593950447406153752) (lf 97316510998665) (lf 97316510998665)) (node (lf 68723839311901) (lf 127556503011396) (lf 68723839311901) (lf 68723839311901)) (lf 1099008066820260036) (lf 3440943)) (node (node (lf 33537319477261) (lf 1080962877890134056) (lf 33537319477261) (lf 33537319477261)) (node (lf 9445602264933327044768) (lf 129755660517446) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1639378441399517228) (lf 3424633)) (node (node (lf 128104984289447) (lf 9150593969139103825978) (lf 128104984289447) (lf 128104984289447)) (lf 6375989319) (lf 16712114389) (lf 131954482937896))) (node (node (node (lf 1105927) (lf 1008905282241953844) (lf 1105927) (lf 1105927)) (node (lf 1396149973103722518) (lf 103363488743436) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 140202833862863) (lf 141304358772929)) (node (node (lf 14295670931) (lf 1035922479140667420) (lf 14295670931) (lf 14295670931)) (node (lf 1135012671898730668) (lf 140753327095916) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 1044962122311188646) (lf 3440955)) (node (node (lf 999903581552459926) (lf 1080987067146305576) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412634141899923931268) (lf 8781650085962545086532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826438291503) (lf 107212585435160)) (node (node (lf 15772115117) (lf 1117010368754810966) (lf 15772115117) (lf 15772115117)) (lf 8043744303020015894674) (lf 136905574121656) (lf 1135014320561684532))) (node (node (node (lf 92919001325703) (lf 1035911484024258584) (lf 92919001325703) (lf 92919001325703)) (node (lf 3825541145) (lf 1261594) (lf 3825541145) (lf 3825541145)) (lf 70925010329633) (lf 9482761497348356702400)) (node (node (lf 14429659287) (lf 131956428505116) (lf 14429659287) (lf 14429659287)) (node (lf 17114341567) (lf 107762877497376) (lf 17114341567) (lf 17114341567)) (lf 136905372803301) (lf 3227975)) (node (node (lf 123708011454617) (lf 1117024660526923820) (lf 123708011454617) (lf 123708011454617)) (lf 128106595131529) (lf 141303419363561) (lf 126456924602470)) (node (node (lf 15906218125) (lf 1144046261780856928) (lf 15906218125) (lf 15906218125)) (lf 122060220809414) (lf 70926889492541) (lf 1135014321366990912))) (node (node (node (lf 7379454317793767399556) (lf 8264952076524132401176) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11585104751533025091610) (lf 1605700) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1876069) (lf 3162395)) (node (node (lf 101715631349897) (lf 7822257243650597011486) (lf 101715631349897) (lf 101715631349897)) (node (lf 141300197744829) (lf 122057602613296) (lf 141300197744829) (lf 141300197744829)) (lf 7449976939) (lf 3424615)) (node (node (lf 11745435815) (lf 9150422829054728552500) (lf 11745435815) (lf 11745435815)) (lf 1794255) (lf 2007251) (lf 107215269134364)) (node (node (lf 1450033) (lf 108860778528776) (lf 1450033) (lf 1450033)) (lf 1794139) (lf 14093889002893577404478) (lf 1008923977362178134)))) (node (node (node (node (lf 1597587) (lf 139654084452478) (lf 1597587) (lf 1597587)) (node (lf 132504104607889) (lf 1146892) (lf 132504104607889) (lf 132504104607889)) (lf 138553096569036) (lf 70926889394241)) (node (node (lf 96766755176584) (lf 1144046256949018648) (lf 96766755176584) (lf 96766755176584)) (node (lf 95509714830349899919687724) (lf 127556637229126) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 13208364209916567371814) (lf 3375413)) (node (node (lf 86441664369572614550798358) (lf 9297996775047603634216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1614019) (lf 129757271130206) (lf 1614019) (lf 1614019)) (lf 139104127639781) (lf 3187075)) (node (node (lf 128105521160329) (lf 9298194943326812946490) (lf 128105521160329) (lf 128105521160329)) (lf 16040714439) (lf 16980549813) (lf 1008913530458210348))) (node (node (node (lf 10134560903) (lf 126457260146790) (lf 10134560903) (lf 10134560903)) (node (lf 1564839) (lf 129751768203276) (lf 1564839) (lf 1564839)) (lf 140202699514015) (lf 141304224686305)) (node (node (lf 14295670917) (lf 1116988373152940060) (lf 14295670917) (lf 14295670917)) (node (lf 4362592303) (lf 96767358402586) (lf 4362592303) (lf 4362592303)) (lf 66527500755045) (lf 3350935)) (node (node (lf 35736342732825) (lf 9298194933431208296488) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027664488512300269574) (lf 8707863110767084290118) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 140203907735759) (lf 107213927612460)) (node (node (lf 128655344107682) (lf 136355549610104) (lf 128655344107682) (lf 128655344107682)) (lf 14295916741) (lf 8389615707) (lf 131954483085370))) (node (node (node (lf 110510650499205) (lf 6198817661073102192664) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416622761) (lf 130852219371546) (lf 12416622761) (lf 12416622761)) (lf 17248821471) (lf 3547567)) (node (node (lf 14429708439) (lf 1117018059967332380) (lf 14429708439) (lf 14429708439)) (node (lf 12819226783) (lf 129753110380576) (lf 12819226783) (lf 12819226783)) (lf 136904835899561) (lf 3211601)) (node (node (lf 1008911880453079192) (lf 8264952088618760306734) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1044945627757707400) (lf 132507057856689) (lf 139651064135806)) (node (node (lf 1062952877965025420) (lf 9298194966416557129828) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 999917328870719638) (lf 17249050875) (lf 123158725681248))) (node (node (node (lf 1206980094170578948) (lf 8264979098121896673304) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16845873339) (lf 1933420) (lf 16845873339) (lf 16845873339)) (lf 13134604255219359170628) (lf 3359007)) (node (node (lf 50029859676187) (lf 963880282023968798) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115557171361) (lf 108864268189756) (lf 106115557171361) (lf 106115557171361)) (lf 1941739) (lf 3195245)) (node (node (lf 15503515811) (lf 8486511179185817124916) (lf 15503515811) (lf 15503515811)) (lf 1925339) (lf 137455329886418) (lf 16107724828)) (node (node (lf 1369121227842879528) (lf 84671522357256) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1794259) (lf 141304358887615) (lf 1144031966183538774))))) (node (node (node (node (node (lf 90119) (lf 131956429316192) (lf 90119) (lf 90119)) (node (lf 132503030849705) (lf 108860778528776) (lf 132503030849705) (lf 132503030849705)) (lf 14967070875) (lf 1153061708313116862)) (node (node (lf 112711552868493) (lf 1008916277895102488) (lf 112711552868493) (lf 112711552868493)) (node (lf 33539064504349) (lf 130853695766576) (lf 33539064504349) (lf 33539064504349)) (lf 130307766132933) (lf 3326241)) (node (node (lf 102265185853586) (lf 9150593953745941037086) (lf 102265185853586) (lf 102265185853586)) (node (lf 141300197695665) (lf 108864805060676) (lf 141300197695665) (lf 141300197695665)) (lf 2056427) (lf 3482023)) (node (node (lf 1384489) (lf 1080969476167958586) (lf 1384489) (lf 1384489)) (lf 1941709) (lf 8389566565) (lf 109964250300446))) (node (node (node (lf 4630618117) (lf 136349106503708) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 130851279847436) (lf 1482805) (lf 1482805)) (lf 69825498701855) (lf 141304359002353)) (node (node (lf 1237139) (lf 1116979577059786780) (lf 1237139) (lf 1237139)) (node (lf 139100906021045) (lf 129757271130206) (lf 139100906021045) (lf 139100906021045)) (lf 131407277777063) (lf 3522869)) (node (node (lf 122606352326807) (lf 131954818482216) (lf 122606352326807) (lf 122606352326807)) (node (lf 1459221260487139394) (lf 140753058660456) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 9298240007368016167116) (lf 3539325)) (node (node (lf 8560118009301034123400) (lf 1144024269400817728) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 2752590) (lf 8658034793) (lf 1116999921649516590))) (node (node (node (lf 891803995751907463) (lf 1117019161089736806) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 4362543157) (lf 8707745985290935238668) (lf 4362543157) (lf 4362543157)) (lf 9371954918370892693662) (lf 141303956119745)) (node (node (lf 116560313335940) (lf 1116994970222805020) (lf 116560313335940) (lf 116560313335940)) (node (lf 8523341883) (lf 7305757414586021543962) (lf 8523341883) (lf 8523341883)) (lf 128108608659657) (lf 3522881)) (node (node (lf 106113677910169) (lf 1080969475228434476) (lf 106113677910169) (lf 106113677910169)) (lf 7896134315035445444742) (lf 8855513644349823500462) (lf 13423370384)) (node (node (lf 59926672416781) (lf 1080987070233313366) (lf 59926672416781) (lf 59926672416781)) (lf 2007253) (lf 17114816747) (lf 954870336271843392))) (node (node (node (lf 110512261177481) (lf 8486213926217247342616) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711688377) (lf 108862389141536) (lf 16711688377) (lf 16711688377)) (lf 6913040483) (lf 3178765)) (node (node (lf 10330428900450345598984) (lf 1135043453861691420) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 70922862567473) (lf 8781496943784004911136) (lf 70922862567473) (lf 70922862567473)) (lf 9150666052579048063176) (lf 3227993)) (node (node (lf 15235080355) (lf 9150422825756193669166) (lf 15235080355) (lf 15235080355)) (lf 647179) (lf 1153054011731837104) (lf 954870333587488792)) (node (node (lf 12819243183) (lf 1144050660901109880) (lf 12819243183) (lf 12819243183)) (lf 6510272537) (lf 17249050861) (lf 138551888470140)))) (node (node (node (node (lf 1204357) (lf 131956697751652) (lf 1204357) (lf 1204357)) (node (lf 106114751766697) (lf 140746616209416) (lf 106114751766697) (lf 106114751766697)) (lf 15101239501) (lf 70927023841377)) (node (node (lf 112161729937549) (lf 9150539907251877609496) (lf 112161729937549) (lf 112161729937549)) (node (lf 68723570860061) (lf 130854501072956) (lf 68723570860061) (lf 68723570860061)) (lf 1099008067021611234) (lf 3457321)) (node (node (lf 18143888236557) (lf 1080958479843557416) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 140750642741316) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68726792429613) (lf 3252619)) (node (node (lf 10920940896786848227366) (lf 9150548933142830039098) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 647239) (lf 7852433461) (lf 878307491728326696))) (node (node (node (lf 1155205) (lf 131952670801960) (lf 1155205) (lf 1155205)) (node (lf 12685090997) (lf 8191075021639542636556) (lf 12685090997) (lf 12685090997)) (lf 140202833862875) (lf 141304358969537)) (node (node (lf 14161240211) (lf 1035920280117379100) (lf 14161240211) (lf 14161240211)) (node (lf 139100905971885) (lf 130857453863016) (lf 139100905971885) (lf 139100905971885)) (lf 131407143297191) (lf 3473719)) (node (node (lf 8191210140627843104918) (lf 9150539916047970631720) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 8781695110963702595632) (lf 125908377215173) (lf 125908377215173)) (lf 9298226494919463764140) (lf 3539327)) (node (node (lf 15772016813) (lf 1144046259633373248) (lf 15772016813) (lf 15772016813)) (lf 5839167571) (lf 140754200461544) (lf 1008913530995081268))) (node (node (node (lf 1188972293469052934) (lf 783709901133414424) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4362543145) (lf 8781650055176219508748) (lf 4362543145) (lf 4362543145)) (lf 6510338081) (lf 9482770506747171569856)) (node (node (lf 5838675991) (lf 1117009263874179100) (lf 5838675991) (lf 5838675991)) (node (lf 12953575611) (lf 8191246166121964421146) (lf 12953575611) (lf 12953575611)) (lf 132506789404841) (lf 3342661)) (node (node (lf 123708011454623) (lf 8486529189186280128556) (lf 123708011454623) (lf 123708011454623)) (lf 128106595147973) (lf 132507192107241) (lf 117660831580246)) (node (node (lf 15906250925) (lf 9298185957018279116896) (lf 15906250925) (lf 15906250925)) (lf 122609976631495) (lf 16846119099) (lf 1035935129564659776))) (node (node (node (lf 7379454313395251101828) (lf 6862972505321892069400) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1531963) (lf 130852622024736) (lf 1531963) (lf 1531963)) (lf 15772475619) (lf 3326221)) (node (node (lf 10805780617) (lf 6862999530218191224862) (lf 10805780617) (lf 10805780617)) (node (lf 96718788228421268288241696) (lf 103365904662576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9150666052579047833768) (lf 3375461)) (node (node (lf 6912548903) (lf 7822257255745224917044) (lf 6912548903) (lf 6912548903)) (lf 1794253) (lf 1666398940121808978) (lf 1116999920173121560)) (node (node (lf 16040452263) (lf 1114120) (lf 16040452263) (lf 16040452263)) (lf 8120868889) (lf 16980484285) (lf 131955624009812)))) (node (node (node (node (lf 1335431) (lf 1135033563021803622) (lf 1335431) (lf 1335431)) (node (lf 106114751733905) (lf 8560289124092278980616) (lf 106114751733905) (lf 106114751733905)) (lf 123159933780172) (lf 70927023611969)) (node (node (lf 97317584773261) (lf 9298167903037351002136) (lf 97317584773261) (lf 97317584773261)) (node (lf 33538661785629) (lf 130855037943876) (lf 33538661785629) (lf 33538661785629)) (lf 1099008067021611204) (lf 3457327)) (node (node (lf 1279055281669775386) (lf 8264979106917989695528) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 9445602263833815416992) (lf 130855172161606) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 13429788191944845590572) (lf 3449251)) (node (node (lf 101716705222793) (lf 9298167921729048674362) (lf 101716705222793) (lf 101716705222793)) (lf 7449731143) (lf 16712114357) (lf 1116999921246863400))) (node (node (node (lf 1543577607) (lf 1008908580776837178) (lf 1543577607) (lf 1543577607)) (node (lf 1564857) (lf 107761535320076) (lf 1564857) (lf 1564857)) (lf 140202833862815) (lf 141304224751857)) (node (node (lf 12147957893) (lf 131952938418204) (lf 12147957893) (lf 12147957893)) (node (lf 1135012671898681516) (lf 140753461313646) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1071984270166769830) (lf 3506491)) (node (node (lf 1318945) (lf 9150593959243499175976) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 9445732872617296904260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203907735787) (lf 13087408156)) (node (node (lf 102266259734690) (lf 131956429357152) (lf 102266259734690) (lf 102266259734690)) (lf 1744981) (lf 140754200363192) (lf 878307492936286266))) (node (node (node (lf 110511187370119) (lf 131951596109848) (lf 110511187370119) (lf 110511187370119)) (node (lf 8120639529) (lf 107762474844186) (lf 8120639529) (lf 8120639529)) (lf 1056865) (lf 3252619)) (node (node (lf 10671546515) (lf 1135030259721961500) (lf 10671546515) (lf 10671546515)) (node (lf 12819325103) (lf 108862389141536) (lf 12819325103) (lf 12819325103)) (lf 132506789388489) (lf 3162443)) (node (node (lf 123708011454609) (lf 1144046258291195948) (lf 123708011454609) (lf 123708011454609)) (lf 127556839325892) (lf 132507192074417) (lf 16107724944)) (node (node (lf 130304812916909) (lf 9298276029010826690656) (lf 130304812916909) (lf 130304812916909)) (lf 122060220809366) (lf 14020102025499227619436) (lf 1144021520621748288))) (node (node (node (lf 106507) (lf 9297969744653746339864) (lf 106507) (lf 106507)) (node (lf 12819341499) (lf 1622086) (lf 12819341499) (lf 12819341499)) (lf 59930162520133) (lf 3195163)) (node (node (lf 828750302635278472) (lf 8264979101420431556638) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115691323553) (lf 129754184122416) (lf 106115691323553) (lf 106115691323553)) (lf 8255283307) (lf 3457383)) (node (node (lf 11342766215) (lf 9297996781644673400884) (lf 11342766215) (lf 11342766215)) (lf 1925327) (lf 2056419) (lf 13423370268)) (node (node (lf 26941189365801) (lf 127552476479496) (lf 26941189365801) (lf 26941189365801)) (lf 6376087579) (lf 14093889002893577273406) (lf 131955758227542)))) (node (node (node (node (lf 1597603) (lf 1135043458626453624) (lf 1597603) (lf 1597603)) (node (lf 8855301943827497320616) (lf 96766418878476) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 138553499222220) (lf 70926620958785)) (node (node (lf 96767761850508) (lf 810734797835190300) (lf 96767761850508) (lf 96767761850508)) (node (lf 106115557187765) (lf 129755660517446) (lf 106115557187765) (lf 106115557187765)) (lf 13208337187768711561254) (lf 3391797)) (node (node (lf 10551960982613844549654) (lf 900825489865179176) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1630403) (lf 130856782774366) (lf 1630403) (lf 1630403)) (lf 139104396091621) (lf 3219847)) (node (node (lf 828759099802173576) (lf 9298276008120105762874) (lf 828759099802173576) (lf 828759099802173576)) (lf 16040845519) (lf 16443547861) (lf 131954482970668))) (node (node (node (lf 11208302727) (lf 16107765904) (lf 11208302727) (lf 11208302727)) (node (lf 1564823) (lf 130851279847436) (lf 1564823) (lf 1564823)) (lf 9371954918371161194702) (lf 141304224686273)) (node (node (lf 98966248243332) (lf 1008905279020367900) (lf 98966248243332) (lf 98966248243332)) (node (lf 4362592287) (lf 103364428267546) (lf 4362592287) (lf 4362592287)) (lf 57731273498665) (lf 3375425)) (node (node (lf 53330676293661) (lf 9371981909726180720680) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 8781650087062056714310) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140203907735727) (lf 107214061830190)) (node (node (lf 128655344124066) (lf 8265105231896812109908) (lf 128655344124066) (lf 128655344124066)) (lf 1745107) (lf 8389615675) (lf 1116999922454822970))) (node (node (node (lf 92919001325701) (lf 6420178589958019465240) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416622745) (lf 140747824168986) (lf 12416622745) (lf 12416622745)) (lf 15101321377) (lf 3383707)) (node (node (lf 14429642887) (lf 1117019159478976540) (lf 14429642887) (lf 14429642887)) (node (lf 17114325167) (lf 130852622024736) (lf 17114325167) (lf 17114325167)) (lf 136905372803273) (lf 3244369)) (node (node (lf 1008911880453079184) (lf 7822257252446690033710) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 127556839325832) (lf 141303419347121) (lf 107212584484888)) (node (node (lf 1433647) (lf 9371981942711529554020) (lf 1433647) (lf 1433647)) (lf 6510272597) (lf 16980599021) (lf 125357748936804))) (node (node (node (lf 1206988890263601156) (lf 8486340027006813945880) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1126004373065261210) (lf 1949806) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 130307766132963) (lf 3440927)) (node (node (lf 50031738724379) (lf 1008916278297755678) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557105825) (lf 122058407919676) (lf 106115557105825) (lf 106115557105825)) (lf 16040943843) (lf 3244397)) (node (node (lf 11745419399) (lf 1080987067951611956) (lf 11745419399) (lf 11745419399)) (lf 1053962173398220994) (lf 2007157) (lf 136352529055772)) (node (node (lf 1369129474381430828) (lf 87970057289736) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 2056411) (lf 140204578824415) (lf 1026943873429831776))))) (node (node (node (node (node (lf 155655) (lf 1117015865977405536) (lf 155655) (lf 155655)) (node (lf 106114751783057) (lf 127552476479496) (lf 106114751783057) (lf 106114751783057)) (lf 15101288661) (lf 1148555359906676926)) (node (node (lf 94567664820356) (lf 1117002668952191000) (lf 94567664820356) (lf 94567664820356)) (node (lf 68723570860085) (lf 107764756545596) (lf 68723570860085) (lf 68723570860085)) (lf 134705812644037) (lf 3375401)) (node (node (lf 119857371898002) (lf 9298167906335885885470) (lf 119857371898002) (lf 119857371898002)) (node (lf 141300197695649) (lf 122058944790596) (lf 141300197695649) (lf 141300197695649)) (lf 1941613) (lf 3359091)) (node (node (lf 26940786663433) (lf 1008916280176803898) (lf 26940786663433) (lf 26940786663433)) (lf 1679501) (lf 8389566549) (lf 1008913529518686238))) (node (node (node (lf 9463472261) (lf 131951999713310) (lf 9463472261) (lf 9463472261)) (node (lf 1387172460931514421) (lf 140746884644876) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 69825364418591) (lf 141304359002305)) (node (node (lf 1269907) (lf 1144001175226662940) (lf 1269907) (lf 1269907)) (node (lf 106115557138605) (lf 130856782774366) (lf 106115557138605) (lf 106115557138605)) (lf 128108608413863) (lf 3359031)) (node (node (lf 122608365609119) (lf 7896161319033439420456) (lf 122608365609119) (lf 122608365609119)) (node (lf 1459212463387459588) (lf 130857722298476) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 9298240007368016167084) (lf 3359103)) (node (node (lf 1044936280432255112) (lf 1080987068756918336) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 22549364814) (lf 13872528070710125199416) (lf 1135014320159031342))) (node (node (node (lf 1122313) (lf 136355549151352) (lf 1122313) (lf 1122313)) (node (lf 3825639465) (lf 8191246158425383026700) (lf 3825639465) (lf 3825639465)) (lf 9371950412022486253726) (lf 141303419248833)) (node (node (lf 116560313385092) (lf 131954280759324) (lf 116560313385092) (lf 116560313385092)) (node (lf 4228243487) (lf 8560136011600552755226) (lf 4228243487) (lf 4228243487)) (lf 128108608659625) (lf 3547567)) (node (node (lf 123705863954585) (lf 131954818514988) (lf 123705863954585) (lf 123705863954585)) (lf 8486430125394151096454) (lf 9372026984762365821102) (lf 116557896908867)) (node (node (lf 59927477723149) (lf 9150593984532266614870) (lf 59927477723149) (lf 59927477723149)) (lf 1761367) (lf 17114816731) (lf 963877535526600768))) (node (node (node (lf 110512261243017) (lf 9150296712871999160344) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416524441) (lf 122056528871456) (lf 12416524441) (lf 12416524441)) (lf 15504023779) (lf 3195149)) (node (node (lf 10805780631) (lf 6862945487022662680606) (lf 10805780631) (lf 10805780631)) (node (lf 70922862567457) (lf 8191237162221244547104) (lf 70922862567457) (lf 70922862567457)) (lf 9150666052579048063144) (lf 3162463)) (node (node (lf 1859747) (lf 954873083842953262) (lf 1859747) (lf 1859747)) (lf 12175328519692063621130) (lf 1153054011731804336) (lf 963877532842246168)) (node (node (lf 16040468655) (lf 1144052859924365436) (lf 16040468655) (lf 16040468655)) (lf 8120885273) (lf 17249050813) (lf 139651400097918)))) (node (node (node (node (lf 1335429) (lf 1135032463510175844) (lf 1335429) (lf 1335429)) (node (lf 97318390276241) (lf 8560181037701221892104) (lf 97318390276241) (lf 97318390276241)) (lf 16980386005) (lf 70927023841345)) (node (node (lf 112161729912964) (lf 8265105198911463276568) (lf 112161729912964) (lf 112161729912964)) (node (lf 68723839311925) (lf 108864805060676) (lf 68723839311925) (lf 68723839311925)) (lf 1062977070778040516) (lf 3522857)) (node (node (lf 33537319477275) (lf 6862972514117985091624) (lf 33537319477275) (lf 33537319477275)) (node (lf 9445602264933595545760) (lf 122059079008326) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1639378441399517284) (lf 3375481)) (node (node (lf 10920940896786378440712) (lf 8486511182484352008250) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 778319) (lf 16980582645) (lf 109964250382376))) (node (node (node (lf 13221601413) (lf 1116985076229275688) (lf 13221601413) (lf 13221601413)) (node (lf 16443220149) (lf 8560009903114404757516) (lf 16443220149) (lf 16443220149)) (lf 140202833862871) (lf 141304358904033)) (node (node (lf 12147957907) (lf 131952669949980) (lf 12147957907) (lf 12147957907)) (node (lf 864795044787683500) (lf 140753058660456) (lf 864795044787683500) (lf 864795044787683500)) (lf 1071984270166999238) (lf 3522871)) (node (node (lf 999903581619609754) (lf 8265105207707556298792) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8412670172896167502018) (lf 8707746011679214305340) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9298240007367613317292) (lf 3277185)) (node (node (lf 12550774947) (lf 1008923977697722454) (lf 12550774947) (lf 12550774947)) (lf 14430150867) (lf 1153058410180968632) (lf 131954483036212))) (node (node (node (lf 1188972293469052932) (lf 810731499300290584) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4362543129) (lf 9445732841830971326476) (lf 4362543129) (lf 4362543129)) (lf 8657838175) (lf 9482770506746634698944)) (node (node (lf 5838725143) (lf 1008923970718318620) (lf 5838725143) (lf 5838725143)) (node (lf 12953575599) (lf 96767761055776) (lf 12953575599) (lf 12953575599)) (lf 136904835915977) (lf 3162439)) (node (node (lf 106113677861009) (lf 1080989266438029356) (lf 106113677861009) (lf 106113677861009)) (lf 110514274869385) (lf 141303419363565) (lf 123158389719136)) (node (node (lf 12684992653) (lf 1117024664016584800) (lf 12684992653) (lf 12684992653)) (lf 122609976631447) (lf 9372081034554964132026) (lf 131954483134528))) (node (node (node (lf 7379454317793297612932) (lf 9297942723055982067736) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1414164371881811994) (lf 1441840) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 15504007331) (lf 3408153)) (node (node (lf 12416458905) (lf 8264952079822667284510) (lf 12416458905) (lf 12416458905)) (node (lf 96718788228421268019740704) (lf 107763951239216) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 9150666052578913616040) (lf 3391845)) (node (node (lf 6912598055) (lf 8264979113515059462196) (lf 6912598055) (lf 6912598055)) (lf 1925325) (lf 2056437) (lf 1135014318682636312)) (node (node (lf 16040583343) (lf 103363220307976) (lf 16040583343) (lf 16040583343)) (lf 8120967193) (lf 2089087) (lf 1117009268907638868)))) (node (node (node (node (lf 1597575) (lf 136355549569144) (lf 1597575) (lf 1597575)) (node (lf 132504104607913) (lf 9445795890026731372552) (lf 132504104607913) (lf 132504104607913)) (lf 138553499271380) (lf 70926889590881)) (node (node (lf 97317584773257) (lf 1080989265095852056) (lf 97317584773257) (lf 97317584773257)) (node (lf 68723570810909) (lf 140750642741316) (lf 68723570810909) (lf 68723570810909)) (lf 61029942616135) (lf 3211569)) (node (node (lf 1302559) (lf 8486340035802906968104) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 140750776959046) (lf 565315) (lf 565315)) (lf 1639378441399468076) (lf 3473785)) (node (node (lf 128105521225897) (lf 8486529196882861523002) (lf 128105521225897) (lf 128105521225897)) (lf 7449862223) (lf 16980549861) (lf 1135014319756378152))) (node (node (node (lf 2617319431) (lf 131953878761530) (lf 2617319431) (lf 2617319431)) (node (lf 1515687) (lf 108861046964236) (lf 1515687) (lf 1515687)) (lf 140202699579599) (lf 141304224751841)) (node (node (lf 14295441541) (lf 1116987273641295900) (lf 14295441541) (lf 14295441541)) (node (lf 1564735) (lf 87971265249306) (lf 1564735) (lf 1564735)) (lf 1071983720075411622) (lf 3522875)) (node (node (lf 18144022470681) (lf 1080989266169593896) (lf 18144022470681) (lf 18144022470681)) (node (lf 8412670172895966150788) (lf 9445777908613570691140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203907735783) (lf 107212988088350)) (node (node (lf 128654538801314) (lf 1117015866312949856) (lf 128654538801314) (lf 128654538801314)) (lf 5704933445) (lf 2056315) (lf 963877535123947578))) (node (node (node (lf 84122371432581) (lf 1116976278524887064) (lf 84122371432581) (lf 84122371432581)) (node (lf 8120639513) (lf 108861986488346) (lf 8120639513) (lf 8120639513)) (lf 794657) (lf 3318163)) (node (node (lf 14429642899) (lf 1144037459110920220) (lf 14429642899) (lf 14429642899)) (node (lf 12819325087) (lf 122056528871456) (lf 12819325087) (lf 12819325087)) (lf 132506789388457) (lf 3195211)) (node (node (lf 864779649745617040) (lf 9298276000423524368428) (lf 864779649745617040) (lf 864779649745617040)) (lf 110514207752328) (lf 141303419363505) (lf 136352529252472)) (node (node (lf 130304007577741) (lf 1080990369707769956) (lf 130304007577741) (lf 130304007577741)) (lf 118211594469526) (lf 114852675792889672658419772) (lf 116561655914580))) (node (node (node (lf 221195) (lf 900822190256504856) (lf 221195) (lf 221195)) (node (lf 105016045559963) (lf 1818718) (lf 105016045559963) (lf 105016045559963)) (lf 59930430971973) (lf 3440925)) (node (node (lf 1269787) (lf 8486340030305348829214) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 140749300564016) (lf 141300197744817) (lf 141300197744817)) (lf 16040960235) (lf 3539303)) (node (node (lf 15503532199) (lf 1080969475765305396) (lf 15503532199) (lf 15503532199)) (lf 1794243) (lf 2056403) (lf 117660831105052)) (node (node (lf 35737416622121) (lf 129751499767816) (lf 35737416622121) (lf 35737416622121)) (lf 8255135771) (lf 141304358985951) (lf 1117010368419266646)))) (node (node (node (node (lf 873787397950718084) (lf 1144050657881211000) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8855234388183685070992) (lf 107761535320076) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1826911) (lf 14167680482238421270592)) (node (node (lf 96767761850504) (lf 963857187447488540) (lf 96767761850504) (lf 96767761850504)) (node (lf 106115557187757) (lf 130855172161606) (lf 106115557187757) (lf 106115557187757)) (lf 131407277777123) (lf 3424565)) (node (node (lf 88521357615255) (lf 1080969474959999016) (lf 88521357615255) (lf 88521357615255)) (node (lf 1728707) (lf 140752387571806) (lf 1728707) (lf 1728707)) (lf 132507057823917) (lf 3391869)) (node (node (lf 1044936280432255142) (lf 1008916280579457088) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 130856783569094) (lf 16443547829) (lf 878307492130979886))) (node (node (node (lf 13355786375) (lf 136352864796792) (lf 13355786375) (lf 13355786375)) (node (lf 1368215) (lf 140746884644876) (lf 1368215) (lf 1368215)) (lf 8265145767599913156766) (lf 141304224555201)) (node (node (lf 116558434287748) (lf 1026919677798285340) (lf 116558434287748) (lf 116558434287748)) (node (lf 8523358271) (lf 107762474844186) (lf 8523358271) (lf 8523358271)) (lf 66527500754985) (lf 3408193)) (node (node (lf 10625756967207516225564) (lf 1117024660258488360) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 127008023060679) (lf 9445732873716808532038) (lf 127008023060679) (lf 127008023060679)) (lf 140203773452463) (lf 107214464483380)) (node (node (lf 1417261) (lf 9150548947436481200212) (lf 1417261) (lf 1417261)) (lf 14295916741) (lf 17114833147) (lf 1135014320964337722))) (node (node (node (lf 110511187370117) (lf 6641539518842936737816) (lf 110511187370117) (lf 110511187370117)) (node (lf 16711622837) (lf 1310752) (lf 16711622837) (lf 16711622837)) (lf 141302345490593) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 136355548954652) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325151) (lf 8191147090228696973344) (lf 17114325151) (lf 17114325151)) (lf 136905372803241) (lf 3260753)) (node (node (lf 8265006124671624741008) (lf 8264979110216524578862) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 127556839309448) (lf 141303419314353) (lf 878304192119652376)) (node (node (lf 11142328850567662002214) (lf 1117024664285020260) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 8120885333) (lf 139105067180221) (lf 126457260564582))) (node (node (node (lf 1206988891270258698) (lf 9150422813661565763608) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1548349) (lf 2097280) (lf 1548349) (lf 1548349)) (lf 128108474425541) (lf 3490079)) (node (node (lf 85232590831888008332066826) (lf 1117002669354844190) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197728433) (lf 129754989428796) (lf 141300197728433) (lf 141300197728433)) (lf 16846282987) (lf 3260781)) (node (node (lf 15503581351) (lf 9150593965840568942644) (lf 15503581351) (lf 15503581351)) (lf 1679557) (lf 8389599349) (lf 138551552344092)) (node (node (lf 1369129474381414440) (lf 96766150443016) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1794203) (lf 1153061709118554334) (lf 1035951072684589152))))))
set_option maxRecDepth 524288 in
private def p18484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe45984be184c602f25eec3fb0af5195601286548d5f08cc36386ae8ceb1c7433a49f38a0627ca5e9c5a90ca52ee61de857a9737071451946678e3a199a5cbc31f06f92dfe2e386028d2f00840c4807d0d2e07fa5b6c2d704f92cfe17181fc9677199c38e865f1663038c0244b0f8a0a15ea091c38d02451bce38a86f2959b14040dc47098e1215b2532c02d014e031233fc6eb0cfd291e18d835317851a4e119869303c11a16342857a8e03009423b86548df71bec38e86da8247048c544404f804a2f7403e404d809e000402646ff87820eec1b246cd87861a6618d8031066d1a16190850306f919ae0b3801e89ff140c2bd44fd802a06d2091c38f02462a62094c6bb0d09048e09483870722048c2e8838b07f21a6454e436589fe13f42bd422585c604fa094c1230cd604a4366822486c30f0c20e42258ba20d941b0838f148e2cec2e98b3f08c21bfc1ff8225083a0ed41e18b9716611bfe2e884188d9b174421ec3f9177104a6335836d06fe10f409481230ba20e3c5238b3b1662174c012807d167e19b435d86cd08c20d8419383b5082d10f63358b13072211741b681230ba20e2c2e98a9f15421bfc2fc8125087a2e6420b466b961e2a741c883f90cd6048c2e8838b0d33174c54f8aa108b62fc42fc8413173610f2335cb0f0d3219ac54e469994ca044c510466b8246174c1c8837f06de04a41c5836506c629945108a8f153e2a84171807f0bf219ac37487010d322db40fe8a9b03ba2b3259ec391071e2cf2566c5530a8d29260c4804a93e7059c0de46ff88be2f4a37ec45d0d970dfc5bf46b9864215ea340c3f917e50a6e00c80bc844b291c0888acc82830034085412983860704524412386c62fb45f48a9d1512144c38086e90cd61bf438686cb071e2a641b0812914ca048c52b8141144211741fc8387125e2dfc20a8091151e0ed44f98023064d05061b2811100fd04a638086e90cd61bfc38186b90df61c74340838f15320e4454f811707160b8c1fc8be114422fd40878a570252029c0168bff02162a8413684590536050411280e101792fd617186fb0e3a1a0408b8bf497c30d945f04bff8bf20fe41c3845b082a2e6421e4b0f871e2c3a341c7030d052ff62808bfb83b606e25fcc5010a8d2fde28081bd003a0df25fac457027d2fa61c88bed071e0e2c5f48a9f15322fc45504bf38a020df25f8c5f917df0fe422d844297db2bec0e18b1297d711641d54b85814e2e125f4c363153a144c37d871d17cf1b6c5f14be58a0206f25f1c45507552f86089807e97bf10140834bdd8cda1aec37183aa97b7008403e4bd9875607fc5e286e096b30d8c5ac4bd78042012a084c27902112f562a3855703b52f4e2fc844297a300fc1a78346979f0dbc1b48553094615025accb5900f92f3617c830704812d665ac851296e700840c48b729797128c1a68346979317442894bc78ca614f43264bc58dd21a620cdc19b01e201ba5e1c03106fe0f0c1984b6b870a2daa5e0c16d168911161c1808e888311141b98440977f14ec29a837c977b035c1ea4b9185b22e425ddc239046a04ca5dcc45d08312ede18b802507460c9c5dac6c90db52ece0128bb180fa2ebe1d18bad8cda1aec37146618e1a19825d5c265175313742da4ba78e3a1bea5d2c26b16c92e8e169863106252e8607c82728e4f1ca43934b9f847a0c4a5cecb9500f91b2638e86c88ce719cc3324b97804a2e5c03d44e389c622425cdc0db17330ebc1eb4b97864e2e5633686bb0d991a7e38a869e8d631ca43584b93899a05de0bb84b28cdf19bc11344db89b616ba389c2dd0a891a9613082d3042e0c3232dc65b0d491c162df85fe8d1b1c1434647078e2a1c4a097c69d0e2104ae095823d025d1b1632d86c48deb1c1437a465d8cba1c1c2b6466f8cde1a76390869c9723172430146a78cba1a9c119468b8d821c5434546f18e521bc2338c58f0b5d196632c8670971f17242bd4b8d85822e2e2de827097131bc43948686970f16fc3004b8587fe041a5adc0d30d7b0ebc1ea44958aea1232247c2bb05de08cc5ad86bc862b123c2b8849486230c5411a8310970709a45c0c5930b65278e4d489e30c1e27925bfc3c308292df60918b7b814e041a5bcc02f01112dde2ce848a96a318cc37cc2d30c050c1618282f70481195e32b86f8926b2db45b786fd12631c34365492f870e24b60168088925309942da4893805e2d42349c6930e2a1aaa1a3c31d068d224613485b48d2b1c1434a44b581a603d20d3c177096906860d08237034d223613485b29117222c446889107ba224a493c26b0b65223e4478931126a0f74496488f911e24bc1ef8928911f0f8c1f489269117222444783df111522261f183e911112dd62c885ac96e701f40fd86978cce1c7434b4b7183ce15125b7c31708ee008c194465580fa19a432a86cb06512db623b851096d713ec1be427783a614a2090c277024204125b4c40506f92d9e0b8819e80fb01d403e4b658b1e16c25b1c015001e2d860cc806c84cf099c0cf4b5f84c60c4a367c71b0d9d2d76119869b16b71ca435340eb81d60902339c71b0ce52d6638086e90cd52d5e2c385d896ab05dc1204b5385b2172413e4b5187060cca5a7c263029e03d25a6c17f096d27864f084bd127d2d2e0bb84b09693034c1ea4193832e064c1204b4780820d2a5a2c4650935) (ReplayFast.packedGroup 6 0xffc1fe8301170e27045ee49c78796112c4d749c1937a14fc4dfc49f0b6526f64f98bdc8a7f14fc29c86489117056c1bd83730816178c31c86270c7a1504664870b91161c2c4de83e507c227024dec9bf07d6271a385c3ed0e160f9c4de4ccb86ee006400a800f01be05e24ddc03d00dd26c649289b9098226ea490c4b906b606944d989b109822482664c3fb07f22f7425483d2998f13cc1c886ac998b1b7c1d3441d8cd2199c49886db064e0e8c1da8449082f105c1b6841c8117009c0454c3781da00a417a82fd0606313c01e80a5012e30da661c36f06da09e4660c10b197f00640dd4cbd80720cea65dcbb5064d32e6012807a996f029c65ac2790215022e1c4808a8a5f05b425e818e8a4f149c1b7852e996716fc2178b5082f3007c0bc82408d171a2c1774cb1859217ca657c4bb16891c6e1a8803f0e3532b618d837f06f932ae1c384148ca31944327858f1119195618b8654970f0b3413e4b6f8c4a0b7429e8b868b87166c2e1827d046a08c2176c60f057e0bb249ac5370c090d8e5b7893512620d8c36e83a4995313dc295465f8cd2199c498865f0651329e1fc839d06f932961c883a4979700e45c4cb8917952e5e2e68be49713326438a46d185be181a32fc0390cbe1b44024804b067a094c5c446a189ee2e5c1be468d8d1a1a82641cc8316f5328e1bd8414994319845984c9f8cc60e8a079c48501e532762f2846108320dec29246658cce199436d83a28ccb00e433286690d9e198419d83e50091326e36c83a08cc7198c3714c998da61b725d6cbad00f5144628886fb0e29325e0108c958e2a2eb403e4c93863a11ac233801f06920d1c1cc83b09923116c20c4c8f894e0902646c399068d322e36483269127167c118450586ba224a201c4030a093226357871898b30d4c62c4c7b805a1aec1e18c7b125d321e12585a68b83106420a85990b8215ea642c3b5064d0b662e482d90c01320e16b810a98ff31fc047408b8126075c0454c81890212242bd45058a0a0df263fc1cb013d31f61a786ba81e300a41e186cd017e03142cf80f1046131ee03180be98f3036c1ec4c7787f22daa63acb95010131ce053810a98e302a41e6c3cd076531be08c83f501fd2f2e1ca8bca971305b45c48bc098db03c401e40c7863a031a635c04304812e5e1908b9698d313cc2884c67870a17a41e2841a988331042bd4c65869e00c41e180bf018a0344631c25d01e93186012847718bf2e5403d451588e614525b4c50116d11c6e1cd871a98b70e2462d4c5d805a023a048c0270122022262dc1d3011d11c60b38470988716546214c59870212145d54c538796314a62bc0bd0b4202fa62ac4610831314e1ca849706712e565ca8328988f0e146234c0b8b4a302a628c0a7189f02f460980be98531b246144c4d8bca14aa625c4850d99312618d838106f9311e294852d0bca159a622c1cd0a51310e12f85b0988302a41d940c789ee3032060c0c7001a030261fc4fb039a06da61ec381090212241968bdd0836146c1be4b97870a14942f485dd17ba2e5c2bd4c2589f607346124c3b8712009c04881d3011530e60e681990ab6087a5b6c02b16d930de0c88068986b0e14619c5e50a4930c632986510b7e181a617c2d90b92181a616c467096130ae27b85510a5103ce27b854d0a5103ae07980ea985311cc19442d585aa09f2613c381091214b42cc8336984b0e042ad84850a512db61a7803f00d517362e68b6c9847035406c801e8a2b174428a4c21812a072c610800f010d30860e58be88687128c1a14b69873a2da260fc59d0919307612e8230983700f40344c1983ce08820afc309012e057a60bc5f90c9d3056015803f069e01b2609c5a104612f2e24b833c977b008403d46cd86fe1b325cdc025064d2cf61a686ba911307145ed473181ce03bc120472f894a139a1b0c37f06c11ca605380be8e4312940c1471f87960cea38ec29b17c91c6e2518346832306440ca82408e2b0e341d2470d83862e6a380c3170e01066e014819a8e170fbc4444327862e0c9a195c31706550c9618b832486530c5c194410180ee040219cc31906710cf618c833c8e1312ec4dd40ff80ee03fa19dc319067501ee03a807a80ff01d403f408180ea0202375c38d16791b1e1cd8bca8d6f1b1c35b468f8d8e1a3a355c7150d550d9e38e83668cf31bac33c47038e421c22377c7210e3d1ba639086ee8cf71ca433d46e78dd21cc2372c7030e5d1b5e38686e48da71c3436946ad8e361ab236ac71b0dcd15b6385856c86cf1b5c1b346ad8daa0d9a119c6ad04651aae35582328d531aa41194bab80560cca26dc64317550ec61d88bbc84d309a426d46a58c621a921a5c31d06950d0e18e8342968f0c745a343b3863e0eca198c31b06610d2618e8348868b0c741a24471864211c2197c31b065d0cde18d8336866b0c6c19a433386360cca449c31b112530461da8414981f00640d7810a981b0e6c1be4c0b8be227925eec3fd17b930262d28846980f11ac00f4c0588fe121c2bd4c0381da0582600c5c3037500f601d803c97e302445f8403d807a09025ffc38701112fd62e884730a2d2e265c4818c97e30e1c5f6c02701112f0e1f080488d770c6c5e146638d76198a5bcc37f16f119b633686bb0dc60e92039c44f074d01c6038800b00e52fa628081e7036d2f5e01c8bd69663)) (q (ReplayFast.packedGroup 6 0xd72041c089010501662f18bd2808b03742f385e3012201142f283fd07fe0dec0ed80d500b102461ff837b06e6079c2ab89bd16a6151a02cc625036d011606e85e30bce016460e80dd18422fc42f185e7081607bc022805907f60fe409a80e701de00b44978b49018a053c0a18019110a0ff41ff83f90c1214c45f2888717ba09f4255809108ce12a415b819d06be062c05d892105f2083c447849f02d609340fb80cf091d062e1af819d041e0b5c17c888f02d6062c0c482ef03be1a5436142f993462684260891c85af223c54181f71632112c4cf420f92ce25ac1ef896881bb01641b680dd041e053c496420f80b2011420b80dd07fe0ff405c820f05ae2f1c1e289bc841f0c042e640dd882e07bc022837b01ba0c04329864d0a9e154c29b83c517ba0c5423840dd882e0114107805907fa0ffc16b866b05f2222c06e859d0e6226f2445c04507fe0ff416b820f00b219ac17c873117f917360e782b4893f23f447f83e311f507be1e18417110601641b685e50bc6127c2e6802f066e123423381ef110f0ffc1bd8373137a2d4c2a541ef83de1cc60f687308b9b178c24f85e511060ff41ff837b06da0dcc44385cd066d127e1bd849f17b9221e2f185e507fa0ffc1bd8373001e18944de81b716a62f52312c1e703de076c13e81ba8b9b12340b384670c4a15042a28b530b9918962ab862503b6152c0dd81ef04f919ae3298bc70a9e2ff2311c3c300620312024c02300911296012807c808b01641bd837706e609ac33580d501da039c2d985530c46105c05b80b1003e129402284a3110a1512252c37b06e612940f685448c47154c1bd83730c46151c442c1ed03de0902441c5e7082d127e23f849e81bb179406e449f893e11c2335c5e30c93164c20b4089838a02222e6c1bb03ce076a29fc66d00f90b5e5a98b870c99083e18485570ca506ae23b83288353153c65440d9804a317a06ac16717b902ee1ae8a15138e283a048c37b06e6154c24f854480b712a41a5405987fe016c02c80910b9a0c042f382b5017606aa048c05907f20ffc02d8bbb06f606ec00c800f0356313a044caf503822bfa041c70d1475016604183f907fe016c5dd80d500b206a42f184170112164c0b08bc70ca6083c5f2855316cd01661fc83ff00b6020c06a8bbb06da003c5f281ed03ce067c0ce809100b2058418081db0bca037423e870b17b903565dd83770b9a0b5c14f81af039204cc0b0823f01b203540ce8059003d020e02d83ff07f20ddc041853f0c920b5c0d78c230265192629f808300b606a42f18649082d06a61ff83f906ee335409980d901aa26f40d4801e8c93016c041853f081602241ff83f906e6168438583c10b260ac406e864d0ca617ec2ab85530a6e04cc0ed80db17e22d1c443408987fe0fe41b6837702920c0417c8309011204cc06c80d5003e06a40ed89bd0e16037229fc08300b60ffc1fc837b06e606ac2e681bb037200540b381ef0266036c5ee85e3082e0f042c9853f168e2f1c0a4806906ae220a0d5c3ff07f20ddc18085e7056a0acc20b85a105ae04cc06c80d50cd62f72041c3ff00b60dec00780830376173418085e701760ad2041c00f00b60ffc04181c903ce2e5a041c0830602334c0b04083810606ac02d83f907fe003c4d7813301b60db44428c9d03b5020e0d5864900b60fe41ff800f135e04cc06d837317e2020c0e7802f02c2173444286270c5a2f9429f8b4709ce221e1ac888283570dec1b9870b17ba119c443855308fa15140f381ab111600b40ed488b8602179c15880bb8176105a443c3f900b60ffc00789af02661c2c5ee846706e6036c44583fb07fa0dec4d9854503ce221c6408cd302c23324441802906b126ce2a78557110f221c18a464986f60dcc324870b17ba119c2a0854f0aae221c2a98314910f221c017802b0135221e0b0830106122de40ed470b8bc6167420b464980b60fe41ff800f135e04cc06d837b06da0dcc4438547193a079c324840b0bce33340b086390e1519261bd83730a820fe41ff8bbb082e19242c989bf17b926be16d82d717c9221e2a983f907fe016c5dd88850602179c20b8b810c9922162a985570a9e003c02d83ff07f20dec1b985cd199a2f940b081ef0a7218f43218133168e11c420b8bdd07820d54441c883135e22141f18886935f0f9c1f289b6910726bc44183ef1365335616d89bc99a700a4016809a911712a45a3405b9116105c1e2805a990f112c1c783a8860f2ed41d241598312282206ec37b06da153c292405b9116056c1ff83fd06022e1c18482f9060e05641b680dd0a9e32a40e989bd03da016a4e0c583190d016e2a7836d06f6149420b83c300b6035e23e8bdc80b7026c1188373033e270401f849108ce09041a3834b00b6035c05e4bcd804a2e7419349c186aa00a44dd40dd82b60ffc1fe8301170e0c24183815906f60db41b989c101ba18c42a581ed179a024401481db197e313a5e6c309060e0c0404d802d189e02945e64cd188962a92667c37b06da023c00781ba999701041a340dd82b627041ff83fd06022e1c17c830702b20dec1b9854503da037466581bb02b60c0418482f9060e05640ed80830482029462740dd87fe0ff41808b8706120fec1fc837b06ee0ec41ea80dd17ba059c0dd801f199b020c0ed4cc986f60dcc31686430a8127060ad83071116) (ReplayFast.packedGroup 6 0x1174226869b106a08ac1528832990b012c60dca7f17af115402744a7894e139a4b3c03f06a9012e4b3804a979f039c32a404b8096141c012832301ce0ca449886dd1a42141c191804b01ce0c542ab835f13712ee66528aac8097012c4b3c309012e118460144ed93e615ea025c04b13d913a66428c5c87a332ec1d2416786a2259a02cc0eb1835012e02581c7037e11842af830900b20f4453885e718ba0acc5f4864f0b92059c5dc43d18096071c0128a7d14e2329462e86db076a322a1b2c4ef09da119c249404b8caa11cc012807d0cd21984230855f0612016402384b903e62f5c69285310cbe29d41cd84a309d20614101804b0a8a150c01983650bf60d2c1e8819289d32f3c274465f804a197a5e7cbcd076a118419183571a3629dc2fc83f9179e10525ebc02500fa19a4330855f0612349460c818517ae29d45b8c39b09462dc2692c0251a4701f433386db1a43329453e4b9b8d922e6a68fc17d02f12c3e0de89f3161d2ed65da8730975b04345d64c95804a32525cac473172934761da844d88ba105a214c44d08512c861f58bcc82b3056459048839106076a68dc38f08962eca2f1c10d0bc631be0868c6e9a330e4468241ab804a06aa64dc10d18c1197e1c6865e8d5b09641204397872e1ab264cc39119351c7e6438c990e3d345e36e8c869a2b0b3c186427b84f615ea689c647062134461e587d89a1f0b4c3024cbd89e62f22215c11907ea10aa64fc4710af52cc664f8b308d2b1c5401cc38d0db61b6436e86c90d9e198401c869492470d7c49144b58762031405f825d09692f265cb8cbd037e2f22686c1bf172d32461fc8c908a2713cc2894cbd870e106a38bc6f50e2d00e665e83e10071342e03b8d009a130d7c41e4ca180461c5465086dc9a0f0f9c3fa4ad988ee2b6259fc28f025d10a61e5842881d3070c59f40a581d2029406f4cdd82320892192c3b50649323e1a8819b191e0d1a532c3b507e108960878224948b29941c383ff172e291466e472182c61c82667c00f17c9330e66386d8885304641fa84288283073c13c8cc3199e050404746ad80ee1ab22e0c5c106f931ce1ff8c72827f0b9c09f468385fa0ad21d4c36d06f614aa181c3850a4e1a0c296422387220ea20cbc303032e088a682c0250a7d311627d8c449a07075450a4ced99da2f1a680c38f0d5b0fd43564073871e01ca080c117020133fe1ff8cb685ab06ec16a81b699fb0c9c67dcbb5075533e61b6837b0a5910f61c285ed087933de0128ced0e2933d60168c4e98cb319435d4c6b8e0a31aa64ec385193904be125812e808b1184022454985a21522599c2bf1665127625e849c80b70e6c02d4c5d88c2220a2e1c2a50b852f0625e8bc0972f0e1c62e450385522e5a1cac383072911c628184709733034c5cc42698b2209a2679c449083133c667683a4942b0e1450a4cef812e0bf41114ced976a0ca2675c399063a31da646c3ff0831320616781f0855f0ca45da8ca4824313ec295411f814e048417e8cb704f207241bd8c8d03760abc0dc811f002a003c11681789823079c36147138e261502263c467098e2d2a5d5c3f908ba10525cdcc11173511160178444974b0d3c5d546378c6e2e92024c3fd190100e601c804899d30ffc20d4b6184d616c21a9c02b06a62d82673c01d036d024e01381cb0126021a672c0af003d338e204837c99c30ed45e64bc7871e2f1a66fc1c50e011ae618f86b899bb0e1c01680a707fe299405f841b19b7166c60e4cd9834220b266bc5930b592dc6280855516e1335636d8714999b10d43014b7d880a2df2664c3810d31331601c871e996b00ac1a78330978f11441d14549828a102a2a1c54906ea150a097cbc7025e2702646c0a702091c7e1c9871e98d718145c882d30565317e2de85d89843162c1134c0d8b02130412a85a697ab036c099466f8cde03925e9c589044d224626f8890978f160c1134b9784b22e062cd823096ff18e41328b6496f3163c2d64b678d3e089a5acc5bd04e52d1e16e86049667183c2fac5b90be92cbe2ec86ef0e212bd62f3841895071654541468b849a1a2c0c64a8384be16ca522c2ad083528562f6852a941f11241d349c7863a0c7c17c49bf8e9e007a4dec593124d26de59781c1148926ce0e780ba80d701ac2708068935f0ffc65a49a3948a00844d0c07d12d7199c36d8ca48bd717ac2bd410987fe042247dc5e711f51a0618e868092d30de42a546638072198c38a482f897620ba4b3c03f00d924861bc801e923b00fc1a346638cc6012a47fc2fd02c123ee18082b4911f0c0417e856691170e441c78b32910f00ac19a488585861aba24ec16d08ca1272398c391074d1b0e13c81b8860f13dc1c28ca716fe0df20d5c30703551a5601183268d070e141bd8519083519ae2e8850e8c4b071403e42ef838a2d62071c45701c60bba2f1c67300f501060208c6a8b9b165412f8230875311541d44395805e0cda19dc395067512ae3418cc489532ebc03d449f863a3032247c10d19710d0e1cd83428817098c18742f981a60f5a11ec23d046a03d2177c04d0cc21b741d542d786fe0cda107c211062107be27081a083bf0dfc015833683170dfc19740ef886a0b7c30240e794e629e423b8a7a81bb086c04e80bb870e023a05bc3d7191a0f52058c25701961aaa048c0b70162007a044c06709c2))) (q (q (ReplayFast.packedGroup 6 0xf0c5c286cb028e1ca262ac03f191d15e62bc848c85d30ba4581437586ea149235ecccb0d79314e21886bc988b07145894c41988602f216ec53d05ba1802614c247031d26ae4f189e71355307e16d81f093cf184c4f349ab8c1626aa4f3c61913cd306610082611a29305e1e18a449823073c2224b25974a0d3c01f8c93164930065ee80a297f3029c63240f18056029c1e180f1054b0a946744bb98bca31525d6c395088a148c20d45f9873a152c2a285f90ad11bf61fc86fc8177076405d4b95805a316a5b8c399167f00fc1a384c700d92cee22f8c1696630c7418d83550e891bfe37f8432964b2e9460f8cb4964705ec23784b2854b029c1528c72963309942c886450b612c460a9840b06220b3c11e8063043d1a3630c8b3e831f089c346818e845309241144ad989a62dd2556caef03822be2219c31b06fe329a216c433085a0df20d4c3850bca06a254dc5930b612a2e1f98caa94d313dc1c28ca680bb0174029801e883b009420e807c94b30e042428524949b0fe420d46638312198a521c0210a7d283e0e58b968bc70e3450740c7870a031a203c0210bc604340038406801302fc12e80c4800b00140048cc688d30f0c366837f07f231c4656841b08d21772236c46d09611446239851089071bec105432588e60c9206bc48301ad14462798510945f0e0418d85ed0d760f0c3668c3d0dcb0dcc20d46df8c421b9436f4a0f8042283a335c4730cd501261fd80488da71b4c6624a0f88ae2cc2503cbad178d254662986d38da6345a1ecc0d307b1253623189d292131bec634467387220e3c526465f9486043c5174655929a242425f89508bd70094364830289f313e430045e187f20e1422d85e5083117762f085ea8b9707240db4557877a02a405f430386520c9c23983b5060510561c2840d875210621c5c025081903fe60082d481470e14633841b0bba3102040c50b070a0e2c32a8415004a172c545808114d2044c03e80d90cce11cc36d8557188902065458029004a0c8c04b80ed186e055c32f8c03022e065422e8c4f1546028c0538a5902220fd4040867301fd172e1c5850b004a075403e8b950b9527d60e6852a8d4306642ad81d519dd1956012838b140e27d403e866912620ca423986670db62f341da850b1a3619945518a9b070a0fe41cc8bab14d2115c226865507221a845564a07871610542854665871a19924c8c37b08351056012807d0cd224c420a832892d70e44553496782c606f21c5ca790a1606fc2ad838a911b006400780bc906b11cc6224833876a11cc07e470188e633b2152c2a501891b0e1a883448cbf025c038c0ed005201c44b380688cab15441d08391155911f667d8328871700941c2838b081b1034622438b8ab60e14622847d09060e2a20ac4730ca90e2e27d838517ba14ac2ee857b0d720ef45b584150716283a32ac55b0c0f0e1462245cb8bda0e142a180fd06f60ed46798cfc8aaf15445dc45438bda0e1429643cf879e10fa285c0fb14f503f62f6830281f703f407d836689ff00a40368c6d00e1088e10586fb044507a612081e904421286169854681f703f407d8025134201f433386db09fd07a60f484a081fb03f4025444d88ae2eca1b3c70114f103f61b3844d18c211dc07e44a183d609021b3ca7901f611341b3802500f6199c36d84a109ff29f438a871b14e91286012896b00f503f61b380fc880f2cec03d4367821a33fc52940fb81f6101c1b38701140d0d9e0e381bf0026009418b89fd140e28041b38c610a02043460889fa880f03ec203802500fa199c36d81f31a321c0432f865500262c8c56c8b1117d62f1c1cd8b251632155c2fc847183ce2fe2206cc290db5101e07d8407089a06fc025840d14f2326c529444d8026297a206ccb706f61b0a1b3c1c700ea280450584f307220e9436d866706ce01ec1f9810d106903ee4f68407097207cc01280fb134201f432f8a7501f6009403e86670db626840098a5f14fa2f1c2aa84a314ee150c2fc8c1a81f703ec0098a5f194229d207dc013062e297c0258b7101f629f2203c9ed004a101c4d081e714f9101e00981e7062e297c53e804b01f703ec65283f30db6199c65b8bbd021a294a1fbcc310ca222342b786068417174c28941ad807e0d2208fc4a108e103f632a804b838e29c2009c0250a0e0c8c00980e7065224c436e804b17c629fa07dc0750073330c65240138026012c53f8c85038e29c404b89ed037e009403a831717c6115401c86db0db233f453a86670d920ed41dc83b7063a2dc403d8329023e29f423a850b14a6331c68080fd07ee03ec1f98a770ada1174226865b082a08ac1b781ad054a06e41058990835b03040a188ee82c3006400780c4802720cc014819901da01a401d80170026059c01280bf076a0c9c49886dd035a15540b088ff0892117437583a082c302f405f83bd18ae313c11a825902c2055c22e8407081a04cc1cf8c7306fa172c27f41ad805203b40cc8069002602f405f803b002e059c0d682fd19de23fc151822102ae1174203810b05b604ca0d6c0bd017e313c12c81970442058460c81ad08ba101c206839f06f920d665b89fa906732140e3804b004a01d418b8a7f13da29c422a8cfd075600e41da83b9076e1b6c36c8a750cce1b2418e8b71177a0ca408f8a7d08ea142c5298cc71a020fdc07e8a770cba) (ReplayFast.packedGroup 6 0x118c01f82f30609059e0a9845b088100f612e805f016a0a7420582f10d5a00f40b3405780be0a741858153084a0b4c205825d0c660c4c0c8803d09620aa405c81df09fa015c12e803d09fe0d5418e88a70695109602f822f08491106211831280af015c0b3442580be0aa405c840b10560a9c14e825d066e02d40b28423859e06e20b2c3210d5a00f40b2801e88170c2c1adc15318c50cde5ee83b28617017c15481a2860b05e40dc42f587020cda02fc25d1702017a043c3e90ead017e12e805f010e08ec18581530345096e1618ba0847b109416585f4841b0a3462f41f58eea007a0f4c37112d1068e05c8416832709540fa4171803206f2082c1531a25021e12e80b9119e017c082808702a60c44323863f02e21914356825d11260e1c11e8bed00c6018427789b114f105c64158bfb112630d2082c2cf0d59017e02f8087817209742b8405f810e09742ca8655015e233c10a805f02ce0c12043c10506d609742ca81531126233c10a806703460dbc1b48171010e310c20582d3059e1c24366841103262c440f4844106b620920c9c2130371041646781050426082405c8503105d041612e80af016a1654467810506120c1407a805502cf078c0b18921037904162a4825d046215cc05c88930d32140c05a820d02e2165404381a304b604141ad842305ea08f4033844102ce0be40c98a4d08c5110659b808114a1108e0b885cd0a06096c2ca810506b6152412e82310ae602e44498699015e02d4106808708161ab40a980ed0326271c19f835f183e139a0c9c4230882293c0408b34820b0974118856f0172224c34c85cd0b2a0b4c2588601081604140c9872e86b7238430588e284b716540d185cd02e2209210fc6f3093508364968211016a023a0b8c171119e31ca0b8c70904b608342ca80870cbe0bd40a780b5015e03b41ad84a704ba1ab40b88d1f043d129e12e88930412021c12d820d0b2a233c05c865f020a1a641b781b884b702e412e825b02a615c212dc20d094e233c10480b904b6319c0dc425b894e157c20582d30436096c2a480b50172097410a846302ce0fe411885030ae613f417c8446894f096c12e8893094d096e05c825d04b6066410a8416894f129c2e684e6894f08342ca828b0346087a106c5950172097410682131086054c17a8893082e1b3408280ed16fe0d5c25386ac9087233c421836d108a02bc085484590860dbc1b58369010e02e412e83870cbe07a42b8cb81082d07a6109820d0422165412e82150caa00a40b38c61112608c42e6857109ce058c0f484b6908702e466d841b06ee084466d88450426083404380b904ba105c1fc821517da197c44985cd08c6210c2734845817233a2421c8a70609165612e82310172166c2ca82090426233c417c1b910570dbc4c84595810e233c05c825d183a166c2ca859f18e61c24464841702a6197c277819901e91c264978211172d1b962d88b7f0c8a105a32fc6e50cbe28aa372c6e5158e044c55c46e582220434571465580aa085227ec3690dc90ece1d985cf0af512c616986ac85170b3c0bf86ac842b054c07a41a380c62d3a082c0ed06bd021e12e82310ae2140c2e688930972233c27e86ad060a0b4c04381bf020a068c56684b08347234410d81a3042a265c46c89d913b62774144860b16050856415884283470a2c58181a3097a20ba0d1c845098224ec305893c820b097411885710b9a224c25c8217042a068c082806713721c2441d408784ba12e40438217041a068c0338946820b2d2c259839b08e1021e05782d1020a0b4c12e82310ae202d428185cd112612e404384b309620e6c23882131599021e17a88d10436084c0438655113e22ac5688a33021a2af2455c8b7097622ca27ec25d015e02d42e68893119e242c60f88a711a2084c10484fd04ba224c2e688cf1216058c630489f915612ec260889e9157255c45b828d12850a2e458828b053222ac26088c49163246c14488b10982239248dc99b097a246a415c4bf1055229e0bd88a6921700741bc890b040206f2485c01d002e242c0c1820911a1242e0bf88d786f200740de48d1927227844ef48cf859a097411886ad0ade058c5c385030172233c5be840501ea00f4630836b0835233e35681630a06233c0a98416919f097407a803d18c204c4456c37716f5229e0c08c60913f22b448582991275108e44f8423119e109c46b4423884a108c468489f9142227c21088a687bb0f743a6433f867e0f5a0bac9b703860714520417184ba09040ba817118c302d46724c1f82ea31c20b9c173183d2dc65b88c6098f316b45ba858f0a49278e35889e2959b079c5664c7182e2007a610c285184131b62e285fe98cf0dbc651435b863a0c6c1ad44958ade12524ebc43118f1194606884350259088632882209273275c49b84bb1271275e26084bf13ad067611d823503391a061cc868098cb0e0465a4a07804a281a5c5ccc71931279e1b98c3c9213242439841f582d607d40c6425b84b62e02262c4c51859278e1618b8a935726ac4f189e71359318601f834f00562db40368b5b098e06b2592c02b1649315e015834f007e01ba5dcc18914f126ae2f789aa81e30dfc0784721870a2ee20f6c1ed0e4108a60538c82814b1634114403b80760292629c0db18a530f618d8c3c81bb055406e4353812e0d4a394c3ff0062)) (q (ReplayFast.packedGroup 6 0x25bc1f5896c896f086c1328ba302aa083c14f827f096e13fc2ac869b0de22d140b7895f07d625722acc249044d13fe31884b9125112de1248961044e05bc2e744378b2623d41f588f2885b18c413285b08487099431882d30b6215bc2c986010a6e263c1f58988832318c4107829f04360b4c0a7816910fe136c43b417f84ca2a6a0b4c21b05a618c40a7820f05560a7c13f82a702d20b7430085310a6e06440aa824310e22204436887d10f6092c30b816f10ee07bc434817f097e10b2121c27f04ae12dc0f7855883230b4c318821b029e05a4300853705ba180c10782ab053e09fc15383130486098421b84b709fe06441f387b6896f12dc48888ed12ea25644b8896f019615fc0b582c7097e185c2b8cc890b4d12de2c182270d3612dc48b88e7121e15260b7805c896f160c113869b096e23dc4b1816b00b912de2c182270d36168c2a4816d00ba0fbc4af44378a6e14c4438875f110221b443e886902d612fc0c8887b02fe185c216c56b13821c5c24d41918a6a10b4042809c829f053c5af4169841e0a7c10d82d30c620a9c0b4824b04ae21c20b4c20f053e086c169863102d2055421b875f08c606442fe8564886f0f9c231842f0bfa1edc0c8856482ff0fbc2b8887c82d3083c14f82ab04360b4c31882a702d205fc4c381ef80ca07ba0bfc27f0b6e0fbc43888810b06185c2ec87230d3e2f4a0b4c5c50b8e15d4107829f04fe086c1698631054e10dc2e5898f12de23d443d84b70b0605a40bf822712be173e02e869a8b9717142e385750ade15dc1f7887d096e05fc0bd8b0e886f16dc2d1820f05560a7c13f821b05a618c41538549086e15c61f7886910e2220425f85830c2e2cbc2d344378b8a171c10782ab053e09fc10d82d30c620a9c4b789150f7221ec4ca816d17a60f9c34d898b00ba257c29e8d0f0aca10dc290837c8a5b006c00880bc8a53148420c440581960d1a107c21b05a618c429685c70b7e083c0a4840502aa14a42b884188b83032c44245298b8e14f429d852917ed12de29b8935096e0c741cc859586fa15c629085648ab30fbc4c3454991f223d41f788608a5b086c31882d3041e053c16e86010292101429a82d30c620a9c44681bc8a5302142908bfc880b17245c88b530c022f7c202801b177e021429081da854f0964153830c89ff10bc37c44f989aa0d52277c54102fe151a275c4030d0912ce59184b30642007a273c4f70a9a150223bc47714f113960f385ca895b17ac66a44a787fa106a242c9cf13a218644d3446f88c22bd2206c7210ab21032235c1bf159911062258410884b0dfc65a83bb07822e9401f834f00560ff4649857a8847071429f42d796ea335c16b4411975e1892206c0d71939102e27d81d114290f665ee85c08093012467c43b3808a10621b7c6db037e17aa1b6c55119510d9611c823502610a96018837f07860a920d2c23b046a06921adc16f0a662d121a3c2c304e6046c33f86b4866f05ac0fb818c866700fc1a8806e865700ac5b8430b81fe14aa182c62d0c010bce2de825a85e3071456d81c105e20bcc5178ad085e711cc5698025055e33dc1948add15aa24c41cd831d0dba0e941c78c7715ad0bc60df81c109f6150c56842a98b4a24fa145c043095a0d1a12ec5591899075e0eb8b96842b13dc2a88d02837300c427d8c270702121419982f50a5214b41df84cb0bbe327a0dac41119c5068e13285ae833b09943228a9a83230e1453484f9085905f62c98b6082cf31b4382852a816b07642f6840c815f12e40404067897a29e202fc43905be036c301857707b5017616380cb0d4d015e4c980f9120901560128b9d0655014e2e786b8807b017c15481a3007a167c02f82a7053a0aa412e81530172015c02a8067016a02bc0b3805d06b60184029841b06de108c1b5801f062611ac5b1848c80bb059c01e8055015e02d412e80670172167c02f837706da307c198849308d61ab402e82f10339059e02f82a9054e054c05c825d007a015c02a817d042e135c189823b033d015612e815300ae015407a80b900be0a9c14e82a9105d015602b8153017200f42cf805f054e0aa412e8167042a01540c88463105613f41fc8cad09260c842358c6083230ea41c2841a82cf017c15482a7007a167c0b380b910561aec50a8365062905f64158a1482cb0b3c103831281eb0b3c104831280cf019c10a405780be18cc32382f302a602e415382a904ba20ac22d80f5142a017c15484fd105602bc05a803d0b3e09740b28bdd00ae12320b3c05f015e02d4153829d02ce310a0bcc2d30c5a0c4a0b3c2f30d5a059c0b1817d0369059e0b18921037500f602f829d0552097418580b91056102c01e816706ee0fec1fe83f916922d4405a80af045e1b940bc864705e60644033865509ce007c2378336832313bc5aa84e482f30c2c0a9816707f2118a0b3c05f055202e420d836b081620ac153829d04ba02d4057816700a605e20b3c05f04ba0c2c0b380af016a116c62182a90172106c1b5803d054e20ac14e819109d619540bcc1b9059e05e20c8c05f054e0a7414581b882cf017c154830b02a602e401e840b09fa20ac231863305e6015e02f822f015e02d414e82a904ba059462a83d9076500f602f82a701720aa4415829d197e097402f82a90616054c05c8057138e02d414e82a7081620ac01e816707b2) (q (ReplayFast.packedGroup 6 0xde41b882cf094118065f083128a1b084c28645fd86f2339a2fcc0bd04c62e8a2fac4351721177e1098379003a143610481b6895f0c8418e84ae85432034286881882cb29fc1bc801d036e06ec0b2853d054209942ecc5d90bbe202c30588088bbf184430b88208bb3207440f860d100d173e14e81ba83e31e1c3bc87b903e21da22e5c4dd0e8914e6190831d0a722d322b5c56b103a187440445c58022006c06145c3903e183c40e45c194fe15ac30c860f01de207a2dbca7f0fa61f4430586170faa03bc3e44595861a162e15082ab037515d603483568ae30f7c3e2456b8c32186c40344af8a6e12ba2acc42f07a5152e2df86b883d3306435281e88a930de41b8819304c203d42a545298a521f7229dc7e30fca182c3f340d381a61e7a290c5210f2d14d6190831b0b221242294c4bb0fc513fe27f88148a431e3430c879489ff204c30c87cc89db1f0c3f186190fc913ae40c88170c321f3a25bc8051032185c40b449b9036183c40c44478fc610fe1f187d888771d8c1f787e2886f0c7c18e875707de0f8c39982f90e9910b600e8011002e006c4df424986f209221e7c3e70f8d0eee18d831d06ae1d121bdc31d06360d521a3c7d9138e1d8a1a1c7eb0fde0cfe18f831d07de0f8c3b282f90fd1021e04389be84f71dcc3da828d0fa5083e107827b11250bee11c8b9e853700fc361427387fe031a138c3f906360f041dd84ea84d311746014249803a06ea121c27903a23302115c6390345087e58181c115ed083e1908c0683df0d341a1419384c2085c5d141718c1616e45ab41698982064a069c7a70c321e92068c0d301a2111a08dcb850b8504565b386b281cb09a429340df8cda01fa042cb5900af045433c86b480870b4c10780430c62171c16e837b0436053c14f82a719a605c405e404180820d2a021c42d043618c410782d3054e090c02b80430135015e0ec80850ac9010e10d82d30c620a9c10781910486010c44781ef0ad1010e0c882d3041e015c021821b0c6203940b48155029e0b4c31882a704fe0a7c155813505f6037c14f82fb05560b4c31885290aca14d429d871b13e608ac08d85770bfa0f4c01d411b8c060f3c2bd40df8972011c2b9857d0ade180c300841f0a6214dc29d871b087e333c1eb80c901be046c10f83ef10be09c443a421f930609c4478411b912213744dd40df81be092433740df84e60a6c16080df02de092c123833f01f2094c08d856b043e19f219fc8671122216a14dc85d04e221ba139c89910ca09c62de825381f20d1a06fc2c102de1abc35586f70d66126c2b5827080af010c10d82d30c620a9c10782ab01ca05a40c8824302aa053c02b85370a7a14d429d808501be15cc2be856f0c0610fc129827310b221344298bbf058205bc04d85210bf212e4324871b10ae0f5c1258617019215c2139c2730a6a14f429b81ef0bf109ce124853d0a6e14c425c864907de237445d88a502de170437b83eb168a23342ce88da84a714d429e85370a62227442788b9118205bc5df85210bf212e412985c107de1bdc4618b4509a622fa129c25704a6230c44888a881bf086c1698631054e090c02b808504e607bc1078631043615a437c85770a6a14f40c882fb02d20b4c0a7829f037a259c00c80150136090406f871b07a509ce107829f02d2064402b853b0a7a05542fe843f04e60ebc2764085810a2efa139c19102aa083c15584168457259c12041ef8a422efa02bc21b0c62083c0c88d0f087a1592021c21b05a618c4153820f04fe0aac0728169032205540a7804310a2228446a88bd080a278c34d4043841e064417d815502d2039410d82d30c62053c155829f04fe0a9c060822b10c623bc483842d049210142de88eb0d361a7416086b104e62a6c02b83e7120210dc064824111fa03041d783d7008607bc19f8cd30536060a21bc6a911fa05ac0f788e88457086c1698631029e0a9c107819102aa04d407282ab04fe03e41158895130210dc33b8114886f092434f82271842160c4e68ad913a908ae07280f904360b4c318814f054e083c0c8815504fe0bcc359869f086e21cc2c4822a886f1a7c07285bd0586086c1698631054e083c13f819105f6055409a80cb068e107c37c89351a1e15bc29e840512f6256c0b780b10b6225fa202c24917a5090e10d82d30c62053c29641f181f210120c8c20f039e086c04e416982d20b4c318821b054e083c14f814f0a7a333c38e418f8b16063a0b4c2d3043618c40a782a70c0214b40b440e58c620b4c10d80e502920c4c11b81910a7a07c20c8c19101ca0524169821b0c620c4c11c814f041e0a7c12185c7086e343c096810b00322f9221bc21b05a618c40728191029e083c14f84350bfa05a43dc83ef0ebd090e30184350872090c43d83e310f1090e1f383ef13150646169821b0c6203940a4831304ca053c107829f10fe064430184350872264c1f2898c8323083c169821b0c6203940a4831304ca0a7c3de823902d217f409841698b8a171c10d86311a1e10ec2ca40e5841e0aac14f827f04360b4c31882a702d20644121897311f223144ce8249026e032c5e9869b0d4619640728047085a25942a489990a6e15940ec809a885b083c318821b0a7a07442b242438322086c1698631041e0a7c153826517460554121842d0afa15bc2c9859105ba18042988437096e) (ReplayFast.packedGroup 6 0x13ac3ea87c901621d8412b80d10f6a02942db82df086a19bc298853d0a6e15542a885f5026615bc06984ff09160324160816f0f9608cc37a8cae814b019c02e8a7f0c2e1f240588761014a034601e80670faa2e4421783ce816329fc02e861700ce1f2401e87d5008604d41bc801d028e17d402b8b5309ca0b62021ca7f00ba185c01e806700861f543e480b1172210bc3e383e70caa1d82058ca7f00ba185c03380430f9202c40a587428163010c052c13500af019c3c187b50b7a1dcc13d825b01f2015a021ca7f00ba185c09a803d06ee007400880170036029406585d9096e26fc16980430292053c3cd8787020e1da414c80850f7216f416182f303e21acc20f80b11a1e24d429e87ff02de1e8a065ca7f0c2e029409a8377003605340aa8153020e1d5439b875b0e66032c04287408197032c16987550b7a0a34161825b04a61acc20f80b11a1e24d429e875302de1cf2052c77902aa1cd2042c0a516a5017601e806706f200743e8881f05a6017412c8085054e173c186408580ce1f4453f8245021612da02ec0670fa2017412280670c061f4202ec7b100ba0a5c3be405d80ce1f443d8810b00ba0214202876c810b29fc25b80670fa200f440f82d3026a098c0a2830d0f121df405287bd05860212052c379003a029202eca7f00ce1f4401e881f021612dc1698379003a1a6c358805d0eda098c0a2830d0f121df417987bd014b172414f82dd036d0176070852c807b019c53f85ef014a176430d803d0c161f44068805d021705543ab405d94fe182c122805d059a004400d860080bb29fc30587b10b720de41bb801d00361ef416282450efa042c02e879504c203d40de405d85f60a1c2c48247053a1e940b5805d06260b443c480cd822a096a02ec23504c61db45e9869b00ba0334353429d848e0a1c167853901ea204c131816d0eda2f4c34d86b10d4e096c066c0cd0f121fdc218812c81a302940338a7f007a182c3e885ef0c3617641bc801d04b2034407a82270379091610d8756844f0964166829d061d034612c8a7f0c160de400e8135029a054c3c4876d0efa032c06887bd059a0a74286830c81a316e418f831d051a094c20f842707a61fda01eca7f014a17bc2ec80670fa6207411382450fe200f41f6876e807b0ddc1b88153007a03442314245814a019c3e98a7f0bde186c122821b0eb109162f78a7f014a019c3e982270b420b2c2ec8259048a0c4a165c37906ee0b34029424582aa1d62113c0a514fe17bc30d8227048a138429d424594fe02942f78244844f029453f85ef044e09161bd853a844f1e5c052881d0f66160c12580670fa629fc2f7861b06360c7425c8227101e14ec265881506ae1194023852f0d0e1a2437886e906b62f0423c87a70a62141c1048564844f029453f85ef0c36135429d417d847608dc10d81550625029653f811d014a05f415e87ed188609143d9858d12522c6425c82270fc9091653f80a502fa0af43f68587023a24a458c84b90fc2089e27184cf14fe20642dc87af101a1e4c408824708ca09144e387f5075a197434d86ed044e174c23c4245876a17120bec8190c1a2012052c11d09b61f940be8649023a136c052818d857a1f5a052ca7f0c1a047418f831d0fb624a425c84c909be1f7c3c7816d18861eac123818d0fb20f5c4e389d701921d8c3c280a505962d720c6c24702da29fc30687db0b0a16e41d682450cb61a3c1f08227031a1d8c13f81f302090916232856c823b019c3e786450f85019e53f80670bde183c2e1849b0c8a1f92033c2e114fe0474410806709d62074269880f048a12e425d84af09fd091608e882114fe019c170881d04a2134c40784ed09d60c6c18e82450a7a13e406986f70d1e0d5427083370a41091608e882114fe019c2b582e1103a0944269880f09da15643fc84eb06360c7416c87bf07ce0f7c1ab83550ede1fc402384cb09c202e427f8521048a1eca27cc4eb0a6214f429b80d309fe05bc5a244d394fe0b8403384ed00ce29fc17084eb06360c7427c4067823a019c3f284d906f5019e08e806710310af6008801b0c49019e08e806709ba1f92033c11d10420af440a87e509c6203c0338796857b1324257428189ba335a122c4bd02da0a040c7411d823a18b20bec4d30a6904e6190831d0fbe2e4c3c7411d94fe1864170801100360a4c0be84eb0ad6170c2fa811d017a1db405f865902761ef415c80850f120b7c21a89350b81047653f817d0ad6170c2fa82930c320c743288789027219e415e80b917321ec433b87f7048a2f4c3de80cf0d362e4433d841f023919e609c82930022006c06286590f7a0ae4042c0f9010905f6008801b0cf205f462180c48cf3004400d8c408b8313fc53f856b0b8617d417084eb05261864190831f078a2e3c3de82b90cee02e43b6824f0276021407c87890b82314c29e87f701a603340b786ab0d662e3233bc2930022006c3d880bd048a2f4c34d86b105e61e24328c2df028e1942337c2df199919b61f087d88cbf073c5a9465986420c7c5a9822f171d17d61bb801b021617d408345c38b86186430988208cab05443a146498fba191618d831d09ba0d522acc31f063a1562319c59f092518b653f837706d6004400d877f083618643be862582fa310230dc8171036182c40c460394fe004400d80bd018a054c0be84b68943))))) (q (q (q (ReplayFast.packedGroup 6 0x1d54044804300d61d12021c105008501ae3aa831b063a0d54008801706ae01ac4e380f880d3166c2bd40438eaa01a453f80430c6a03d207cc7570e920f7c3a6408786420c6c28e849280d301a407c8743010e1d3a07cc0430b1e03e43a740ef8b32163c07741458b0212ec2d340f980d21d0c02186150a961d6a043c61d0ead01a602180690c7a1d52034c04300d216642a5875b010e03e43a7412f8b1e152a082c40f008503e6021840f00d301a43a4406d8b32152a034c01d0022005c00d806900da26fc02185bf06420c7c2bd858f086d01b6021806919661d343aa808907be1d5a034c75b0eaa010c190831b00d2165c28e848b09aa1d12034c06d010e1d3c044875700d20c6c18e87510e8a130407c873d020a0d6c0b28752820b03e439e80890eae01a43a880430dee1a3c0b483ed0e761ccc10982ab020903e603680890eae0824167815307da1cca044c6450e89021e53f80430c221d5c3aa85cb011101b6021801d0022005c00d863f0c72021a034c73900d21d5402182170c7a1d14270856680d31ce402183790642007418e8069172618f42c581e880d31ce41bc837100da0514034854080db1284036826100860de400e86270b2901b61bc832106e20c7410b82010a8a05dc034c4d10e89010e3ac804301f2004400b83bb00d201b40238755138e05ac09786410c86051c26e8a83124e15f40b983dd0f221ff43d687c902da12f40b7417381f2004400b83bb00d201b43aa812f09ba26f43a4416f851e30a2097c12f0ead05ae3aa80f90022005c1dd806d0ea60c6c18e816589960d52097c12f01f20eec00e801b0022005c4df8069138e0f8c3a6412f81f2004400b83bb00d2271c021806d0eaa0c6c18e864706aa12e40b2874300861d6412a87550e9a1cd414986090afe169c38886ef0c5e1d6c0b883e70e921ccc09780b90e7d059607c873882a7054c5af414d804a31d20a3c5910022005c036806909b2249a0a2c3790022005c1b8801b063a13bc2598540826f0c8418d8632819b03343fa40f981f21d52077c34301de0fb41f5880681df1da4077876c822b04b409b81150fe60fbc3fb41378ed21db41f18766825b0ddc18f8371063a0f4c1eb80db0885047618f831d01b60f6a08ac3e707ca201a07cc0f91661042e2998cb081eb00740088017003603d207cc4e10e8903d621b89be80cf019c01d87d2807b00ec01e882081e70a843ce40ef87d20cfa070c4fb0485034e1c9842881a3191c0be40cf804a0ca2065c60d047902c61018172814b0e0407940898b1e08aa042c39b051500ee2e8803a80bf0e64234405786fe2eb2021c7590077015c53f805f007612dc021821b0111010e0428a7f00be00ec25b85d900ae010c1bc801d062202940b282d90375029653f805f0076022600e8011002e006c3ab8617137d021602b8a7f00be00ec2ec82d3096e010c008801b04260a9c2fc403b8196015c021808504c603d4052831d0112005c00e831b06aa132c0c1835700c6118c18f82f9007a1d6c169843500760902042c0570086004400d8085044e02f2042c03d0086015c04280b10ee2032c06882490622045c14f88ad0f02033c3e040b1810a045c05280cb00ae010c06983110162064414f88ad0e661d0406787348163010c02b80cb014a034c05885fc81a7064c18d8011002e0c740704085810a17d406940e1843615d2069c0cb00be015c021803d103e1dc43c580d105a20c4c0698364810b032c02f8057008600f4042881f0ee21e2c16880d105f604b4069c43107ce1fea068c21b0eb5021605280cb00ae010c18d8011002e0c740c980d1010a02c446b40d1843601a41ac87370aaa03ba067c13701f22ada065c0a506360c741ab80cb0ed6029403187548197032c01e881b0ab2341a066c3e70ed5032e02f881681930de400e8211036d02963f0805f00ae010c53f80a5032614ea058cba3046e14f464040a5807a1f9c0588011002e015c02180a504c601bc04f87448163177c02b405f80ae010c01e826500be19143f380a59746086c3a2405f80ae0994021803d00be0c3c169881a80bf015c1328043007a0de400e85b10ade206c169817909ca0c1202bc11d14fe019c02187d10c2e1f24231806714fe1f4430b87c900ae1ea4125803d0faa10bc21a87c70f0602943da85bd050e017a052c0cf00ce1f4453f84eb007a1f54190831f0b922e3c16c82dd0a6214dc06984ff058e05bc11986f5195e0f7c3e5859d0f89017e033803d0faa29fc3e886170f9210d403387830fa2015c3d4824b0b1203343b94057807a019c3ea8a7f06420c7c62187d10c2e1f243b980a5171e017c3e380b1086a1e0c02b81370ec202e42b840b180ce00f43ea804318861f4453f86170f9217d4058812b0f0502c618f8321007a019c3ea80a5171e1dcc1bb836b022e015c09b87610172106a02fc31f064200f403387d5014a2e3c62187d114fe185c3e48773063a10bc02f8b490f06015c09b8760814b0ddc1b585a10835010e0338043014a02c43e487cf019209ac5d487c281931f3c3b080c907d61f12064c2810f8502c6052806700860af401e87d50ab21f1c32a87c507c21d82052c04300ba0af400d801102a602fa02ec37706d61062021ca7f00860294058805d0c2e00f4065842c8163086c0aa84b6814b010c53f805d0c2e00f403383210636) (ReplayFast.packedGroup 6 0x2e5c0df8bf113ee27c41e186cd074a11cc36d8ba70a2e04142e885d3082e11844fc40cb8d2a27b45f880ca820b30444f740f98196286a070c3ff01c1033627d81d10a85032e06680ca81e713c45cb83c30d9a20ac0df8514819b03340798a5e81eb13dc61940f394ee2f1c36c803b0daa034c52940ef870e0fe404740dd94ee294c2288bc70dc604a40e589b314de337453840cd870e140404340cb81a229f452f80cb14e62e5c36681bf0a21032e53e8ca50db62e9c36c84f3070e0c6465089ed004e2e5c0df85130ba2032c529839714ee324453f80cd136629c2065cb97037e0e1c01d8c910196088c53f40db94f22c2c62c8a0a81a32e5453d40bf817e2bdc1738aec819b120c5f540cb828229c2061c473018503260e881b881870e2427d8276817f0b8c17440bd839a06a2008c01107b102c600881b48123004404840a780220c1a047c01117e5021e0088ca680db0044201406b80222daa034c01106f9007e008801e80cf17b425681bf192901960088a6880bb0f04243839480af13ec18540438022010c5b48b5280a7027c49740478d760f0c36689e700ad010e1ce8470807b179420a81bf083900ee5cb83ff0022029c0168107045204c46078c22803b00440bd8181003d006e1808652802f070c57c40118022010c00d8065002d006e18d831d06ae005a008c01d00ba006c01e801d0076019c03485a306d60de402380110a4a0dc418e84490c56014c1da845b002e133c2a086eb07461b7436b83f1153a0f2c552405380a600443b580110fda0f8400e803b00ce0c7c18e806b08b60f4a035c0110fe9006e00d8053810e005a00dc01d007a00ec03380690b520c7c1b8831d00360f4c1eb80db0d7217dc5f7401b80a601ac00d816d00d200f4008806d102101ae008803b0f9d006e029801d0076019c01e80690b520044035801a80a700443c9401b8022011c3b5801d01e600f401d806700d216ac021801b00a607cc3fa83e5100a118404e81cf19e9014e01e84b9003a00ec03386090d1604ec029406d899e005a035c321063e0afc15c881b171e1eea034c011003a00ec03380690c95014e3bd8011807a004426e801680230c6c18e801706aa00741bb836b0836005c18e8087003a00ec033831f00d61934230845b07a60f14058801b0022010c04380bd003a00ec033855f06d60274047806b00a6304c1b288ad14be29c40878a5280a70de41bb82a300a501ae00e803b00ce0ddc1b5862f0831011e01e804709aa005a023c03d008e01ac034c01d0076019c00b8653102e021c2ac80cc808f00f400e803b00ce01ac325403d86360c741aa80168077007402e806d003a0c7c18e819d002e021c01d881d0ede0f9c3fc855907a6116c01e403b80da067400b801d06360c74021835506ae011c0328069102e005c18f831d0076116c1e9801d0636010c1aa8357008e01940348087019901a625c804302aa086c32380d10996135417d8311007600f440a880f096209fc3cb816d00d21eca036c017010e004400d80be80d7136400b401d802e004400d808700d602f400e85db188501ae0368017010e01ac08a40b18eba1df41f3877681130ab45c0406d8036005c0438011081e02fa035c06d00d5021e021831b063a021a035c01700860c6c18e806b010f018c1ab406b803616fc00e8011018501a6123818e803b0c8418f8068802f1f84043806b002e0074314812f00cd0076035801d0fb5005e3e187db0fce005c00ec7e308761f6c18e83e90fae2e6421f40178c2a29fc31a87e5002e09fc14785cd0f55005e30a8a7f0c6a1f94044872d0d8a1cac37785b9003a004400b801b16ae1f5c05882ed027a07d2058c24d049e1e3c3b184df1379022659980cb083e10843c2811d0fb1021e0358043010e022405882d30c4e053c077854a8163021c03587db0fce1f8431e8a7f0c222dfc3f140898086081c04440878fca00ec04386310fc102260648042810f1f9401d806b0fb604b422386430fc101ae3f0806b0f1e04e407c87e3010e1824323863b0c5e1f0c3f287e70b72037426b8089021602c43d0408780d61e3c07c87e314fe00ec3f280870f86184c3f3854b0b3203d207cc6411121022601d86090afe0c8418d872b0dde02243eb8b770a0e1752058c2bf0b7200ec3048043063e0c7459980b10be5037615f85b904a200ec30485a300860c7c18e87dd0a52051438786f10e4e0d6c59985f30f4202c620f853107a602c43ec84270f09021e31d8321063a2e4c021821902aa0c442a485ed0ac901ae021801100d61f8c07c81f3010e04143f2863b14fe04dc3e1815506220aac06e41378c2607dc3f38b6f0f41041603587e30fba0c7c18e803b0c12191c3178c0d0f861f9c38781f70de21c9c3d08b330a72107c3ef83d31a221272043c0870fca00ec32387c303ee07e43d087990a72147c3ef8137097e1a343d540f980d61f8c12a801d0022005c00d80f9010e1f9401d86470c5e1f0c3f381f5057e16e401d86090afe0c8418d829305d61b0435f87070dde169c0b885d709721f5c2838b76810f165c04340f980d61f8c3ee80f9020a103c3f2410584aa00740088017003600ec30486470c5e30343e187e70e320afc36282eb052607d207cc06b0fc603d63eb808987be0fb41a3406b863e0c74320818d00761f9431b8b650ec608e41eb866c8087)) (q (ReplayFast.packedGroup 6 0x2c2c5058023018633c204ac09514ed05b64e98d0f134d02560468a1b071e113c1d386db0cce29cc25284fb037e2854097408d80e60254046416b919625241488295134a140c4bc407380e6286a0b4c1cd02cd01ce021838514e601cc0128b1d106a0aba039c385071601ca0b2c6090bda340c0ea82fd0d0631b462189aa82c71c144e9415f95fa17c458040898702010c04489ab0136181463685ff047608d429285770b8e30b40cf8c49073e0d3c62b8b490359055e4e98903084e27120a9c9530c2625120a7c0b1029b01940a6861d0c2a27920a6c065135a18444d4414785220a244c240a591be029446341458c0a17fc11a856f0b5d04fe1b48374827b2ee4505413b870a097209cc401079904de2cf820e82670dfc13841198086311a083c32d0655036604e884080ff129403f81111595035e5488a6302322952053c9cf014e2742069c8471096182c42440bd93a6274430789a6814f182c4e940899092211c30c883880cf0b944d3406593a6273c30989a680872e54021405b921a2464457828505060a34489891f128209640444043800229d450d839b09ee029c021805b13d9010e139839b00b613dc02181a1017a026c033854f01a601940df838f074a1b6c3338bbd01ae29c42a18a6f177220a461e8a7281af07040888aba81a72f6c3338be714fd02f602d8043034209cc04d80670a9e02f40df812f0bda17ac0838a7f0db6297c039843d14ed02f6010853f071e01960328a7680cf29bc5dc882c80870e6c03381bf042a15441c28acd008602f2033cbdb0cce1b6c069806514ee01cc0338a7e81a729cc10a8273070a034c0df8c2b08e60364529811114e1034e10a827317b6199c5298a710db604440698a7f00ca01cc53b40c785ca113c5ec406780ce12242408bdd018d029e2a684a309ce1c4c27b838500d2029c06b8066825b2f8c554410d9772249205ec0bd0259021638d808481a329bc53b8a5314e20e3c22881190956089202dc06b0216016c0688a1b04e6297c083ca53021a123c06986670db62fac53f40d181a229ca06ec2f11a350346083810a80d7009c62d405b9876042c38d803f01a201ac21e805b143629cc0128a7f14ee11541c78d1b176e11f40df883280d7042c1cd80d114360374035812f183629ca02dc5ed087a09cc033854f08c20c04385864f0ca6124449385fb00b62f540ad406b808a01aa06ec10b00ca09cc38d839b025a154403384610bca0c2406e8653047216442d940dd812e154403384610bca0c2406e865302661644493815e825f29c40e08a6e825b15440e68acd172211c208ecaf103822bea085c00114e903460688107884a031a080cb5b01eb315c0cf823907a902161a78b6d182a021413340dd83d617ec17b822081a7019c0d48473037e0532068c6fd00f5029630988e2811b0e240e9808c8147114c09f407b805603b42ab83c30d9a0f4c052407993d62ee45184067870a153c07a400180f2000450d403388c201143654001800200cc5e58a7d00ce019401980010042198c537800100662f2c53e86d301a5019e06e8000800f025c0834001800e29dc068800100ca29f2000c033071a125c6528b890db61b6400086670d9e01ec19c83c70202297c08980a300ce29c2080c38507f211745cd80a281a3047400380d114fa034e285812c81a3001c08e8033194a2e2436d80010cce01ec0688a5f021a04bc4f640d18a16042c5394007823a00cc1c68c8708961c7c4a886db0dc21b6400080070cce19d437386d500f62ec40df8a7d01a6154427b81a9070a03442958a7f14e217442d282910c41034e0808a5f01a6044c09789fb19fe2802097c50b14a603c45394101837e27b453d8097038e2fa45668a7102c609b413a827905fa03ac529815707ea0402051ca7314ee0f0c36683f90902028a08ec11d025e29bc01987150dba1b5c1c2838d00ca29dc38f844b0796000429f81bf038206a45388a7f00ce17b42d28a730092299420d412f823a29bc27d8033070a12e41c68a7d171225440008a770a7e06fc0e08a71142a17b46488566823b29bc08e8a7b00660e340d5842300021c7c096c50114e610cc53b411d94de29f4019838d1712000406d4115957e2df458340a589121204600403380f2286c05280810066178c53c8a73148e27b2019ca73014a297c53c803302171bf453b403380661b4c4f6403386a600cc38f4107986e09a2082c3c318b9029653780a5020d036e2118a7a814b02941c68025084614fc53d83d1076a33dc23981c1037e03f453840a580f2029451880db014a04140858af313fe178c37e8a5e8217041405286d313fd041608580db95de02965398a79020e029406d8105022a042c6258a08822b178c3698a5f18961bf458d4105994a1b6436786db174e01d41c68319038a108c01c8c690a2600042dd858506760cf41e4849908f6197437640db94f2041459380db192e07040648b00820b04145238a0a814b29bc5398107014a042e5238a78814b29e44f68021020a199453d80a517b5041e03c8a1a820b0e3407cc021084502960df80a481e7071406f40d18bda0db2065c92f070e00b463f407980f2305c0658a7280f301e407c80d1019629cc37e80dd8da629da068c38d01a20e9436d8ba7172a032c0828a5f172e06fc1c3802d14e61b34079847318d229f404380dc820b) (ReplayFast.packedGroup 6 0x30c42d58c50811300745f88027011202564d9803b01a102265f88a5e810b2fc401d401d94ee007450d4079955e1c6c55a407383b61c34418406b862a076c4a7406380022c1202ec38f089610440108a02803b0e3c012844080070074001803780022c4a00ecc7d003a000c53b803700e60d3422589b508c22aca01bc01d000629dc029844b006e285c230805c806f0eac36e86610dc2195c1e181a102b201740268461006e2d0a02ec1a102b224ca01bc395125611cc1f684c2803b31f459e801d0006028401b401d967a000c53b844b0342056400e8b2880b7131c5e84037834205644164003806e291c53b805d006e000c5f88a5f178e1b6436a86e1178a1b6c5d3800108a20e3c608892f172e31ec60b86cd0d760f0c0df8019015211cc24a80630182016c28b8a830b3e08c423185d1046a096413e864b161e17bc0ee842b01d22b1202ecc7d006f000c53b803700d60e3c22583a70db62e9c22281bf00ba0e0c366847308fe145c2e886bb065a2f7420d406b8a0a01e452f800100d6281203cc47307060e3c22281bf0342000422583a712121b6c5d385170ba201e45098a1108c20eca03cc001177224cc2308b16806f00dc039800280b70e545fa8416806f2cf40018a77071e068422583a70db61b845d38bc5006e2ee44f64037982211140df802f070624cc45781ff03f611840ee8b0300b61aec14981b3035e02242898b2a803b11844994003800601e40514003803a00dc53b838f000201e452f8451178e104436d80030cea31bc0788ac080f3007401b803f069e02745b68085012a041c5ad80791749028e0008a36803b29dc01b801d143501e61b48344803b0714000801d08962c5c23083c31106252a00ecb3d003900de0518001006e28dc0508b3d034201e44164037814602840e2883114ee0e3c01b844b074e104436d80030cea076c4fe8cff18de27ea052cbf91709028e0518a3f014629dc1c780f91419028e53b80a3000228dc052834d013620f2052c1a100f2118422589328147112c23081c5129604140ed4037871e03e2015c1a507ed00761a7803f00562c941b4834517a20ec400e80a3075e00dc44340a3969203d200dc4610bce006a04accb506d200ac1a78335010a2cfa01bc5730af100d601a803705761a4a044c39b093e151c2a2865f0682040c00f4073805e027c5ff406b9772038a008c3c5077a0042033c0ed066501961a684a307361af40f7404587360114047404780d6312c023806b00ce01940398523088901ce017840f05e90196033860908c6019c0218609008e1c1403285f101790196033800100861824023806b00e601942f4840f0b5a31946048b4080cb01cc0218609008e01942f485ad18120684596813d105901ce03380430c12011c382806b02aa01cc2f4840f0b5a077c632851b073e053a039c0650135019e021844f00e617c4304804700ca02242f680c30622019c57040898086113c4208609008e1c1403585e90b5a05340a4850302ae0ec4311404780d6028c227860900860254231806b008e010c035844f00ca025430480b5014a343c04440a59356055406940958c12274403980950c1624a44e740a389f62962032c06b184a019430480a308c6113c05289cf0b4a29e2052c5e90c1216b2051c04300d60194227860908c6182403980950bde029c13280a5022d01960358c2500ca17c422780a2816b01ac1c086090086335c5ba8c790b6a16b416b81df027e0cbc11c82370ae6002c1ae83d508da0d2a039c60913a6343c38280728147182402180a3016a1c1405ec84b02a2226c2f4840f0b5a270c1f689e4816b010c051806b0702182405e8169016902f666b882b18f102d642581551355028e30480a302c6029204ac6090129019605a81cd00c9029630488410422025605e8073828a1212032c06b00e6113c1c086090086036409085e900ca16b4604814b0c12059c0aa8095014a2c040a38291052a046c4bb4065870218240b381210bd2252c4e980650a0625f4469829502bd019630485ad00c904861c0812081b301ac6128a7880e701cc03583810c12010c0ea8167089e118c06c4117834619c42448526812b18240a98094816b3094035407380860592035c06b00e6182404680e508b202d2035c06b011a2b5a072c07301ca0234304840b062202fc04e883881cb0234039806b008628b45758adf15ce0bc468c407383ae01ca06cc1d50bda0ea41c286090826029c0bf80bc814718240b689d305c21c145a3848501ca0872035c0a300d603640f9844f011a182405ac463016a030a035c06b0be2023406c80a3089e18240218463071218240b689d305ca059c0ec8a6080d7023406c80a3008607cc304816f06222b94172883900d6027a033c06715c9036605181f3011a113c304846301b1028e0518117172a28720b7c4630169045e0eb80a3011a0734304844f008628942f88385022d02d61c280b481870c4405f89a68147023406180a30be20e141c7844f0c12010c1d386db0cce12940df811782ce2532051c38f089e02342058ad3074e1b8c0948a870226028c08b8b8501ad030e0218a95150a00940218a6d0e02181a04ac16712a9023653b8095089e0e3c06185f117e2102c0468a7314e20b941d386db0dc21b24373861f0ba227b401181d3060502360468a6e818702540218bf1071e))) (q (q (ReplayFast.packedGroup 6 0x146426084bb016220a441d8399034d00c61c2804300020fe422e8b9b0db6329400acceb153d002e005803d0145002e00280fb143500261bf86c7069a002c19886ff00c9001653789ed141e29cc0028a1b0216012c010839b06fe29dc225838f176206fc23581e70a02023c0db803107861b341fd8019002a0584004813680970dfc34040418bca157402d400594e6042c002804100960dfc1cc8ceb1562329409986db0cce2ef45d58a6b0226017c57f404b808229f402f804a808300f451e8ca50db62e9c27983f900a900361a6837f073204cc03683310316003409c8c04807b33ac51d40058216010450d8a770042007c01e8099000a29b422584071762296c0e382a51519001601e802100ea112c65286dd0cc21b6c5d386d909e600c41e18055096a0fcc5c580050e8e2f0c3a5403d94fa329436d8ba7004226840df804b09e6112c17e850700620f0c59e803d00aa3174204856118d60b5c4d58a7e8097008402589a080ab0dfc1e186cd0cd6106a01ec6cd06c211cc2e8803c808301540e48a2f00ba026459e80410896115c574404180620f0c36684b5008215842318840808307242f382ff05660ad427e8275045e08b424684670081017659e83c30d9a31745ba8c6b0ac22ac45528ab318162aaa02ac05d003e0184010805515fe33442548111158501865118055839a13ec1c083c300aa006416a80ff094d017639480a4807b00f41d5405b89f627d202ac0311992002444980c4807b1bec28740338c12154c001401b803a291c00e801b0066158c02985e508c20d82019c01b00a600cc00ec01d14dd007e1c7896a803b006c02d8063003e007402e805b0036018c02a801e803b006c01e805b00c6007c1a8801d0ac9007e00d8bf1007a016c03180530ac611842f2838519d6323400f80611469007e01f801e80c32ab444580df15f2044455f405b80d62fc450d401d803a01561a8805b00aa1334030406b803601bc085807300ba006c037807300d6042a039c06f021600fc01e801b00a6007c0128a7d025e2682037c03d0036158c2b2806f06a2007401e802517e2020c691406f80020094622807d0cd224c42748001004a3114091853e80d733ac02a405d819a135c02d401d803a017202ac351007e00a4076819b00b6313c26683b10359007e1c285e508c203340e8846f18ba0c0438582b501aa02cc014801e807b29cc00d8bf10086042c38d8053007a31741da8a7b08ee286c0e28054807b010c041803d179e28ea01ec03d1435019e0e089a080c30e6448e405d923a133402dc02900cd014e2b480430acd00f60e28366803700f40858053003633ac046403d8216014c1c08ba5008603b401e8c570732016a029c05318fa042a029cbf114de29ec5398a1b003607145eb402b88aa169436f8be280372fc4015801b00a633ac0008aa080a700ac029801b94de00ac37e801b165228fc0008aa1038a2a5c0128cdf134201e200dc05d00560184511845f060200dc076815b024e04941cc8c5518ba006c1da8a8311f606fc5e68b0880c3286c076845f0602056c09381250052018401f839918aa179c62e801b1676193c1e28b830b6610e403782370696131407389cb13920f9444b4061838a00045478ce118b9017601586fd00ba2acc02e80011606070c030806b1495018602e8b03038600ac5be80ed00fe19a44988a9714ba00940278111064e0fac42a405d80561bf4015845f01da01745198a8715fe07140ed806080bb00ac02e8a3b03822df40ed80731592044445a407388be03b4030c94b164221aa02ec02b03860174030806b83b6251c1a8806b08ee28d2030c061038604440ed88b480c32df451481c308be03b420f81db129621ac1f58bcd022901760008a2100562df40008a5702460444079405387f21c82015c003187600aa01ec0ed007900ae015800318fa01ea01ec38118b20d3c65a8ba518ae00fc1df848116960d2405b823f020100ae0158a1f0056000c0218673147e28e422583a30db61b242f28461082e0c9464e402b94e6000c021802b163e11844b5803c80a3118401e402b80060e3c2258d1b074606fc36d85eb0bda179410f4003800629ba00ec36906e611ba001c003003a2c24015805d00a2014a015c003003a2c340158003003a29dc02e846100020e1c0398a9500c22952039c045160900ae02e814100060074586805d070e000c028801d13e2018c022846107fe24bc0168b7b01420524015835f0219017600e800300ba28d2030c3f500ee112c4018b8a80bb000c00e8a7700ba01460288027136601445f8801d0006018409580d71146298c543810f14a901860428051803a000c53b80a900a20274039883104fe018407b83ff181e042413c89af104620dc05680ab02620adc16d826f13e62c3c35b85dd0afa1c94106884880c304ac06b882680a300040448051014e2c342308c5d0bce0c0400d85930c9e30bc15880b904be056c16f8bd50da216cc1fe846f06d20a6c5824051811200040538b0d08c231742f383010036164c32785fb00a22eec2d9871b160901460ae815b124e0144075806103d902a60e28a34814f33fc044c1db002e112c4a584611619007653d8089003a29fc029801d011229dc0008a7508c20e1c1c78317008a27b40118a7d07a2112c1da880115162e2a050c46107fe08a45c281490286) (ReplayFast.packedGroup 5 0xbc0058005001a2ee40f981a10706007c00485070046032c2808045010e0b5c02982a90005007e0048507001a002c00281f30ac6007c0068009001600140f9850703422ee418a80e7126d007e0058005001a2ee40f981a1005e002428385630046007c001860905ae0aa200fc00d00160014004850703e6158c00f86fd013d008e53c800d801a2cf408540098002008c0048a048047002401b8b95008600040048b15004628bc004800b000a000451b8391000207cc08e8a428047002c0008b05001327b453d8b95001229ea00fc1f317723362004c009001a286c1c08043001600140f9809b17720684416856719d6179400f8a43037e04bc53b80e10092294c237840714bd002659e80090046002c5844023819200360058a728013002c006804300122c22006c00d0016001400f8a1b03e60084097853e801b002c002800d19d605d44d18b38801727b400581f30046027c01c892f1436297c015c457038a013a011c04b0062002c01c802b00a2008c5cb81bf06c629e2011c0310016012c0f98039005629f40288033005a008c02d83d0805b0ed452283b9076e00b402dc38f14ed00b6011831719e211d453b844b074a1b843738bc50db22e5c0df802d14a629fc68584f50a121c0c4d9869100b629c2028ca7d00a2286a02dc2e5018e07f430f818705920782028c1f3004622242118cdf0cce0e3c55186db006604b2015c001006200ac53e80ef00a101561c3808e80a3002c01c80231436108c0e282ef179a174468e4039809629ea018c9ed0062012c011839107a20ed465286db174e29ec65e83f307fe0c5c01c807714a500c602a8051006101561c8804b0016286c01180da80a327ac01283910096108c504404b972a010c0258a0b009627a402885ed004a32941b789a080a3012c4f5803100962804012806680972e5450d800b008629f40f98023194a268436d81bf0bd617b4097403193da002e0058a6e80570e741cc8a9e8017002c0e58b97001700140058a1b0a16010c00f802b0062012c5368bc708a21b6c5d98667037e32e42f581130bda2a32025c50b0086007c65286db1a0a199c0df8cb90bd617b401eca5f022629c2018c043003e299c5538ca50db6341433381bf197217ac08985ed15f900ae2858043003e34141d281bf0db6199c2f58cb914ee142c2f685d1010212e4021801f00620c8c1af803d156a2a34148802a807b142c021801f00621c142f681bf14fe29c42f8816a8063157402840158ab603942068a2680170014005850b0102000402180310132005425c85e1070a010c1fc802306460e441578ca51a0a1b6c0df8b9b0bd62de41af8d09107e)) (q (ReplayFast.packedGroup 4 0x8c47f400d8006025c0068007070a000c0ca80ed005231446278019039a30fc1028056804711245da83028043001c157853f08e606fc27d8118803f001c0018027017604d427d81d30276115c18880bf08c6267a009cb95000d003e0038385000a000c00e855b03321a8404b81cd16fa30e402b819703ca078c0078058800f29ec00f8013000e00ac00b401f800e005c07d8a6e8027001c00b8a5f000a000c009801c802f0014539401194ae26cc66e8a88800f001c50d8a0f0022000c00d802701290046001801b14bd003600280710005001e1fc8007073a015450d4007800e002c50d8a7d0006009c4d9838707f20034085839900d2004452f8003007e13cc1c8802714e20b8c0e18457074224245ec86db08ee06145d38b9706662f240d880908023042c5768acf1a1a0e642798391070e0fe422b83a10446242436d8af708e611dc5d3845b023e00445e4400d870e00140068017003e2a1c22b83ab0db62e9c289820b0ba2324454b401f800a298a006c00515dd002e00180931435001e0018005000e0072004c00300362b3a002c00114ea31f4001c9ed001600140048003038a008444486690cce198436d802303121a5c5b98a49194a013412780348007286c0858003001600345498005031200240f9850703420c5407389228007) (q (ReplayFast.packedGroup 3 0x2e0058005883e001c1c2800d000a000c531801d0ab601040238a96801f001c0858ceb14ed002e057800c8003003c009800b14360e4422b83a30dc604a40008003001a0d4400f40018006009c000813515022a6401d80108027001c6758001000e2e54510400f800e000c007801b172a2862007c00d000e0014001808b14320054003800d0006022c0078a18801b0034003804314f900361c8800d002e004c01281f30041004e0098a1a801b29bc00680170006001c04581350722115c39886db0d92286c012844d176e033c25481bf076a11cc07e803c801b002400b8a5f001600940018097000e03b400681d50bda) (ReplayFast.packedGroup 1 0x7008629f400380010722003c0018451002e009450384a914a6044c0708a708007003c0018001000a002c00d80dd0011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18484 : (runProg 6 (evenMask 217) (s18484,get4 s18484 0) p18484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h36 h38 h44 h56 h71 h74 h78 h82 h85 h104 h108 h110
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6113 u7 7) u18 18) u71 71) u82 82)
  have u89 := (R (R (R (R Z6114 u7 7) u18 18) u71 71) u82 82)
  have u59 := (R (R (R (R Z6115 u7 7) u18 18) u71 71) u82 82)
  have u123 := (R (R (R (R Z6116 u7 7) u18 18) u71 71) u82 82)
  have u40 := (R (R (R (R (R Z7087 u7 7) u18 18) u71 71) u82 82) u104 104)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s18484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4657 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1232,(R (R Z6795 u18 18) u82 82),Z1232,Z1232⟩,(R u101 Z2313 101),(R Z3259 u123 123)⟩,⟨⟨(R Z272 u38 38),Z5000,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1501,(R (R Z7109 u7 7) u71 71),Z1501,Z1501⟩,Z2573,Z3470⟩,⟨⟨Z644,Z5285,Z644,Z644⟩,⟨Z1648,(R (R Z7520 u18 18) u82 82),Z1648,Z1648⟩,(R u101 (R u85 Z2742 85) 101),Z3816⟩,⟨⟨(R u91 Z982 91),Z5636,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1937 101),(R u57 Z2948 57),(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4732,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1252,(R (R Z6892 u7 7) u71 71),Z1252,Z1252⟩,Z2388,(R Z3290 u56 56)⟩,⟨⟨(R Z405 u104 104),(R Z5066 u78 78),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1530,(R (R Z7144 u7 7) u71 71),Z1530,Z1530⟩,Z2623,Z3568⟩,⟨⟨Z753,(R Z5374 u36 36),Z753,Z753⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7561 u18 18) u82 82),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2795,Z3875⟩,⟨⟨(R Z1038 u82 82),(R Z5711 u36 36),(R Z1038 u82 82),(R Z1038 u82 82)⟩,(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R u121 Z2982 121),(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4885 u8 8) u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6982,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2431,Z3307⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R Z5122 u78 78),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨(R u27 Z1564 27),(R (R Z7311 u18 18) u82 82),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2662,Z3616⟩,⟨⟨(R Z802 u8 8),(R Z5413 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1801,Z7792,Z1801,Z1801⟩,Z2853,(R Z4004 u8 8)⟩,⟨⟨Z1109,Z5799,Z1109,Z1109⟩,(R u110 Z2160 110),(R u121 Z3136 121),Z4512⟩⟩,⟨⟨⟨Z184,Z4925,Z184,Z184⟩,⟨(R u91 Z1425 91),(R (R Z7071 u7 7) u71 71),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u110 Z2477 110),Z3353⟩,⟨⟨Z565,(R (R Z5188 u56 56) u78 78),Z565,Z565⟩,⟨Z1606,Z7432,Z1606,Z1606⟩,Z2692,Z3694⟩,⟨⟨(R Z829 u78 78),Z5526,(R Z829 u78 78),(R Z829 u78 78)⟩,(R u37 Z1878 37),(R Z2906 u104 104),Z4080⟩,⟨⟨(R (R Z1174 u7 7) u21 21),(R Z5863 u56 56),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,(R u44 Z2227 44),(R u110 Z3194 110),(R (R Z4576 u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4668,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1236,(R (R Z6803 u18 18) u82 82),Z1236,Z1236⟩,(R u110 Z2358 110),Z3264⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z5021,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1508,(R (R Z7119 u7 7) u71 71),Z1508,Z1508⟩,Z2584,Z3509⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z5321,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1652,(R (R Z7528 u18 18) u82 82),Z1652,Z1652⟩,Z2758,Z3835⟩,⟨⟨Z1008,Z5675,Z1008,Z1008⟩,(R u101 Z1941 101),(R u57 Z2953 57),Z4244⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4789 u8 8) u36 36),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R Z6918 u18 18) u82 82),(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R (R Z1331 u10 10) u18 18) u25 25)⟩,Z2404,Z3295⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5075 u78 78),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1539,(R (R Z7166 u7 7) u71 71),Z1539,Z1539⟩,Z2632,Z3574⟩,⟨⟨Z763,Z5383,Z763,Z763⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7565 u18 18) u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2802,Z3881⟩,⟨⟨(R u85 Z1069 85),(R Z5747 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),Z3089,Z4428⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4899 u8 8) u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1397 27),Z7006,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2435,Z3311⟩,⟨⟨Z512,(R (R (R Z5153 u36 36) u56 56) u78 78),Z512,Z512⟩,⟨(R u27 Z1571 27),Z7359,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2678,Z3633⟩,⟨⟨Z811,(R Z5472 u36 36),Z811,Z811⟩,Z1815,Z2857,(R Z4016 u8 8)⟩,⟨⟨(R u85 Z1123 85),(R Z5824 u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u44 Z2172 44),(R u121 Z3144 121),Z4528⟩⟩,⟨⟨⟨Z188,Z4940,Z188,Z188⟩,⟨(R u91 Z1429 91),(R (R Z7078 u7 7) u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2519 121),Z3375⟩,⟨⟨(R u74 Z593 74),Z5201,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1626,Z7480,Z1626,Z1626⟩,Z2696,Z3756⟩,⟨⟨Z936,(R Z5543 u36 36),Z936,Z936⟩,(R u101 Z1889 101),(R Z2911 u104 104),Z4096⟩,⟨⟨Z1181,(R (R Z6713 u7 7) u71 71),Z1181,Z1181⟩,(R u44 Z2235 44),(R u110 Z3201 110),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4696 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1241,Z6854,Z1241,Z1241⟩,(R u110 Z2369 110),Z3270⟩,⟨⟨Z390,Z5033,Z390,Z390⟩,⟨Z1514,(R (R Z7132 u7 7) u71 71),Z1514,Z1514⟩,(R Z2591 u82 82),Z3538⟩,⟨⟨Z679,Z5340,Z679,Z679⟩,⟨Z1656,(R (R Z7535 u18 18) u82 82),Z1656,Z1656⟩,(R (R Z2776 u38 38) u56 56),Z3859⟩,⟨⟨Z1021,(R Z5689 u56 56),Z1021,Z1021⟩,(R u40 (R u37 Z1961 37) 40),(R u121 Z2974 121),Z4288⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4809 u8 8) u56 56),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z6947 u18 18) u82 82),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2415,Z3299⟩,⟨⟨(R u74 Z489 74),(R Z5086 u78 78),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1549 u78 78),(R (R Z7170 u7 7) u71 71),(R Z1549 u78 78),(R Z1549 u78 78)⟩,(R Z2642 u123 123),Z3589⟩,⟨⟨(R Z775 u71 71),Z5394,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1760,Z7736,Z1760,Z1760⟩,Z2806,Z3891⟩,⟨⟨(R u85 Z1075 85),(R Z5762 u36 36),(R u85 Z1075 85),(R u85 Z1075 85)⟩,(R u121 Z2106 121),(R (R Z3101 u108 108) u123 123),Z4460⟩⟩,⟨⟨⟨Z172,(R Z4914 u78 78),Z172,Z172⟩,⟨(R u27 Z1401 27),Z7033,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u40 Z2444 40),Z3315⟩,⟨⟨(R u91 Z544 91),(R Z5171 u78 78),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1585 91),(R (R Z7400 u18 18) u82 82),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2683,Z3644⟩,⟨⟨Z821,Z5496,Z821,Z821⟩,Z1854,Z2889,(R Z4028 u8 8)⟩,⟨⟨(R u85 Z1130 85),(R Z5848 u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2211,Z3158,Z4544⟩⟩,⟨⟨⟨Z192,Z4979,Z192,Z192⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R (R (R Z7084 u7 7) u18 18) u71 71) u82 82),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2537,Z3437⟩,⟨⟨(R u74 Z605 74),Z5244,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1634,(R (R Z7503 u18 18) u82 82),Z1634,Z1634⟩,Z2700,Z3784⟩,⟨⟨(R u91 Z964 91),Z5593,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1894 101),(R u121 Z2932 121),Z4120⟩,⟨⟨(R Z1199 u71 71),(R (R Z6738 u7 7) u71 71),(R Z1199 u71 71),(R Z1199 u71 71)⟩,(R u44 (R Z2244 u36 36) 44),Z3219,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4716 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1246,(R (R Z6886 u7 7) u71 71),Z1246,Z1246⟩,(R u110 (R Z2379 u78 78) 110),Z3277⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z5049,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1520,(R (R Z7140 u7 7) u71 71),Z1520,Z1520⟩,Z2606,Z3550⟩,⟨⟨Z728,(R Z5359 u56 56),Z728,Z728⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7557 u18 18) u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2781,Z3864⟩,⟨⟨Z1034,Z5699,Z1034,Z1034⟩,(R u101 Z1995 101),(R u121 Z2978 121),(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4855 u8 8) u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1381 91),(R (R Z6954 u18 18) u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2427,Z3303⟩,⟨⟨(R u74 Z501 74),(R Z5102 u78 78),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1554 27),Z7303,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2647,Z3602⟩,⟨⟨Z780,(R Z5408 u56 56),Z780,Z780⟩,⟨(R Z1786 u36 36),Z7766,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2839,(R Z3988 u8 8)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R Z5775 u36 36) u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u44 Z2131 44),(R u57 Z3106 57),Z4488⟩⟩,⟨⟨⟨Z179,(R Z4919 u78 78),Z179,Z179⟩,⟨(R u91 Z1421 91),(R (R Z7064 u7 7) u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u40 Z2455 40),Z3337⟩,⟨⟨(R u91 Z555 91),(R Z5178 u78 78),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1592 91),(R (R Z7407 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2687,Z3689⟩,⟨⟨(R Z825 u78 78),Z5509,(R Z825 u78 78),(R Z825 u78 78)⟩,(R Z1867 u104 104),Z2896,(R Z4044 u8 8)⟩,⟨⟨Z1141,Z5854,Z1141,Z1141⟩,(R (R Z2221 u108 108) u123 123),(R Z3181 u46 46),(R Z4560 u36 36)⟩⟩,⟨⟨⟨Z247,Z4994,Z247,Z247⟩,⟨(R u85 Z1481 85),(R (R (R (R Z7091 u7 7) u18 18) u71 71) u82 82),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R Z2563 u18 18),Z3456⟩,⟨⟨Z621,Z5255,Z621,Z621⟩,⟨Z1642,(R (R Z7512 u18 18) u82 82),Z1642,Z1642⟩,(R u101 Z2734 101),Z3799⟩,⟨⟨(R u91 Z973 91),(R Z5616 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1899 101),(R u121 Z2942 121),(R Z4164 u78 78)⟩,⟨⟨Z1212,(R (R Z6747 u7 7) u71 71),Z1212,Z1212⟩,(R u110 (R u101 Z2304 101) 110),Z3245,Z4644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4659 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1233,(R (R Z6796 u18 18) u82 82),Z1233,Z1233⟩,(R u101 Z2316 101),(R Z3260 u123 123)⟩,⟨⟨Z285,(R Z5013 u36 36),Z285,Z285⟩,⟨Z1503,(R (R Z7114 u7 7) u71 71),Z1503,Z1503⟩,Z2578,Z3472⟩,⟨⟨Z663,(R Z5294 u56 56),Z663,Z663⟩,⟨Z1649,(R (R Z7521 u18 18) u82 82),Z1649,Z1649⟩,(R u101 (R u85 Z2745 85) 101),Z3823⟩,⟨⟨Z985,Z5650,Z985,Z985⟩,(R u101 Z1938 101),(R u57 Z2950 57),Z4212⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4764 u8 8) u56 56) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1253,(R (R Z6898 u7 7) u71 71),Z1253,Z1253⟩,Z2389,Z3291⟩,⟨⟨Z406,(R (R Z5069 u56 56) u78 78),Z406,Z406⟩,⟨Z1531,(R (R Z7163 u7 7) u71 71),Z1531,Z1531⟩,Z2626,Z3569⟩,⟨⟨Z754,(R Z5376 u36 36),Z754,Z754⟩,⟨Z1712,(R (R Z7562 u18 18) u82 82),Z1712,Z1712⟩,Z2797,Z3876⟩,⟨⟨(R Z1039 u82 82),(R Z5714 u36 36),(R Z1039 u82 82),(R Z1039 u82 82)⟩,(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),Z3052,Z4396⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4891 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1394,Z6988,Z1394,Z1394⟩,Z2432,Z3308⟩,⟨⟨(R u74 Z509 74),(R Z5124 u78 78),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1565 27),(R (R Z7317 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2673 u36 36) u56 56),Z3617⟩,⟨⟨Z808,Z5451,Z808,Z808⟩,⟨Z1812,Z7850,Z1812,Z1812⟩,Z2854,(R Z4008 u8 8)⟩,⟨⟨Z1110,(R Z5813 u56 56),Z1110,Z1110⟩,(R u110 (R u74 Z2161 74) 110),(R u121 Z3138 121),(R Z4516 u36 36)⟩⟩,⟨⟨⟨Z185,Z4930,Z185,Z185⟩,⟨(R u91 Z1426 91),(R (R Z7072 u7 7) u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R Z2486 u104 104) u108 108),Z3359⟩,⟨⟨(R u44 Z583 44),(R (R Z5189 u56 56) u78 78),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1620,Z7440,Z1620,Z1620⟩,Z2693,Z3696⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5527,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 Z1880 37),(R Z2908 u104 104),(R Z4084 u36 36)⟩,⟨⟨(R u85 Z1175 85),(R Z5869 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u44 Z2229 44),(R u110 Z3196 110),(R Z4580 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1237,(R (R Z6804 u18 18) u82 82),Z1237,Z1237⟩,(R u110 Z2361 110),Z3265⟩,⟨⟨(R Z296 u69 69),Z5022,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1509,(R (R Z7124 u7 7) u71 71),Z1509,Z1509⟩,Z2588,Z3510⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z5322,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1653,(R (R Z7529 u18 18) u82 82),Z1653,Z1653⟩,Z2760,Z3841⟩,⟨⟨Z1009,Z5680,Z1009,Z1009⟩,Z1958,(R u57 Z2955 57),Z4252⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4793 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1332 u10 10) u18 18) u25 25),Z6928,(R (R (R Z1332 u10 10) u18 18) u25 25),(R (R (R Z1332 u10 10) u18 18) u25 25)⟩,Z2406,Z3296⟩,⟨⟨(R u65 Z443 65),(R Z5076 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1541,(R (R Z7167 u7 7) u71 71),Z1541,Z1541⟩,Z2633,Z3575⟩,⟨⟨(R Z772 u71 71),(R Z5386 u56 56),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1737 u38 38),(R (R Z7566 u18 18) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2803,Z3882⟩,⟨⟨(R u85 Z1070 85),(R Z5748 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),Z3096,(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4900 u8 8) u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1398 27),Z7008,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u44 (R u40 Z2440 40) 44),Z3312⟩,⟨⟨(R u27 Z518 27),(R (R Z5156 u36 36) u78 78),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1572 27),Z7361,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2679,Z3635⟩,⟨⟨Z812,(R Z5490 u56 56),Z812,Z812⟩,Z1817,Z2858,(R Z4019 u8 8)⟩,⟨⟨(R u85 Z1124 85),(R Z5839 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u44 Z2175 44),(R u121 Z3149 121),Z4532⟩⟩,⟨⟨⟨Z189,(R Z4962 u56 56),Z189,Z189⟩,⟨(R u91 Z1430 91),(R (R Z7079 u7 7) u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2523 121),Z3378⟩,⟨⟨Z596,Z5228,Z596,Z596⟩,⟨Z1628,Z7481,Z1628,Z1628⟩,Z2697,Z3763⟩,⟨⟨(R u27 Z941 27),(R Z5548 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1890 101),(R u57 Z2923 57),(R Z4108 u56 56)⟩,⟨⟨Z1183,(R (R Z6717 u18 18) u82 82),Z1183,Z1183⟩,(R u44 Z2236 44),(R u110 Z3203 110),Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4700,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1242,Z6855,Z1242,Z1242⟩,(R u110 Z2376 110),Z3271⟩,⟨⟨Z391,Z5039,Z391,Z391⟩,⟨Z1516,(R (R Z7133 u7 7) u71 71),Z1516,Z1516⟩,(R Z2592 u82 82),Z3539⟩,⟨⟨Z685,(R Z5348 u56 56),Z685,Z685⟩,⟨Z1657,(R (R Z7536 u18 18) u82 82),Z1657,Z1657⟩,(R (R Z2777 u38 38) u56 56),Z3860⟩,⟨⟨Z1022,Z5690,Z1022,Z1022⟩,(R u37 Z1969 37),(R u121 Z2975 121),(R Z4300 u56 56)⟩⟩,⟨⟨⟨Z88,(R Z4831 u8 8),Z88,Z88⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6948 u18 18) u82 82),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2416,Z3300⟩,⟨⟨(R u74 Z495 74),(R Z5097 u78 78),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1550 u78 78),(R (R Z7171 u7 7) u71 71),(R Z1550 u78 78),(R Z1550 u78 78)⟩,(R Z2644 u123 123),Z3593⟩,⟨⟨(R Z776 u71 71),(R Z5399 u56 56),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1761,Z7761,Z1761,Z1761⟩,Z2824,(R Z3976 u8 8)⟩,⟨⟨(R u85 Z1077 85),(R Z5765 u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,Z2112,(R (R Z3102 u108 108) u123 123),Z4464⟩⟩,⟨⟨⟨Z175,(R Z4916 u78 78),Z175,Z175⟩,⟨(R u27 Z1402 27),(R (R (R (R Z7054 u7 7) u18 18) u71 71) u82 82),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2445,Z3316⟩,⟨⟨(R u91 Z548 91),(R (R Z5174 u56 56) u78 78),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1586 91),(R (R Z7401 u18 18) u82 82),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2684,Z3645⟩,⟨⟨Z822,(R Z5503 u56 56),Z822,Z822⟩,Z1860,Z2890,(R Z4032 u8 8)⟩,⟨⟨(R u85 Z1131 85),(R Z5849 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R (R Z2217 u108 108) u123 123),Z3173,Z4548⟩⟩,⟨⟨⟨Z193,Z4984,Z193,Z193⟩,⟨(R Z1470 u25 25),(R (R (R (R Z7085 u7 7) u18 18) u71 71) u82 82),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2541,Z3441⟩,⟨⟨Z608,Z5249,Z608,Z608⟩,⟨Z1636,(R (R Z7507 u18 18) u82 82),Z1636,Z1636⟩,(R u37 Z2703 37),Z3787⟩,⟨⟨(R u91 Z967 91),Z5595,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1895 101),(R u121 Z2933 121),(R Z4148 u78 78)⟩,⟨⟨Z1201,(R (R Z6739 u7 7) u71 71),Z1201,Z1201⟩,Z2276,(R Z3233 u59 59),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4720 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1247,(R (R (R (R Z6887 u7 7) u18 18) u71 71) u82 82),Z1247,Z1247⟩,(R u110 (R Z2380 u78 78) 110),Z3280⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z5053 u56 56),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1522,(R (R Z7141 u7 7) u71 71),Z1522,Z1522⟩,(R Z2616 u59 59),Z3563⟩,⟨⟨Z747,Z5361,Z747,Z747⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7558 u18 18) u82 82),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2784,Z3866⟩,⟨⟨Z1035,Z5700,Z1035,Z1035⟩,(R u101 Z1996 101),(R u121 Z2979 121),Z4344⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4863 u8 8) u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1387 91),(R (R Z6956 u18 18) u82 82),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2428,Z3304⟩,⟨⟨(R u74 Z505 74),(R Z5112 u78 78),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u27 Z1558 27),(R (R Z7308 u18 18) u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2649,Z3613⟩,⟨⟨Z789,Z5410,Z789,Z789⟩,⟨(R Z1787 u36 36),Z7788,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2840,(R Z3992 u8 8)⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R Z5783 u36 36) u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u110 Z2148 110),(R u57 Z3111 57),(R Z4500 u56 56)⟩⟩,⟨⟨⟨Z180,Z4921,Z180,Z180⟩,⟨(R u91 Z1422 91),(R (R Z7066 u7 7) u71 71),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u110 Z2464 110),Z3339⟩,⟨⟨(R u91 Z557 91),(R Z5180 u78 78),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1596 91),(R (R Z7408 u18 18) u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2688,Z3690⟩,⟨⟨(R Z826 u78 78),Z5514,(R Z826 u78 78),(R Z826 u78 78)⟩,(R Z1868 u108 108),Z2898,(R Z4048 u8 8)⟩,⟨⟨(R Z1147 u82 82),Z5855,(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R Z2222 u123 123),(R u110 Z3187 110),(R Z4564 u36 36)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4995,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1482 85),(R (R (R (R Z7092 u7 7) u18 18) u71 71) u82 82),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R Z2565 u18 18),Z3460⟩,⟨⟨Z622,(R Z5269 u36 36),Z622,Z622⟩,⟨Z1644,(R (R Z7513 u18 18) u82 82),Z1644,Z1644⟩,(R u101 (R u85 Z2736 85) 101),Z3811⟩,⟨⟨(R u91 Z977 91),Z5633,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1901 101),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4176 u56 56) u78 78)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R Z6765 u18 18) u82 82),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u110 (R u101 Z2307 101) 110),Z3246,Z4648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4660 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1234,(R (R Z6797 u18 18) u82 82),Z1234,Z1234⟩,(R u101 Z2317 101),(R Z3262 u123 123)⟩,⟨⟨Z289,(R Z5014 u36 36),Z289,Z289⟩,⟨Z1506,(R (R Z7116 u7 7) u71 71),Z1506,Z1506⟩,Z2579,Z3475⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z5295,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨Z1650,(R (R Z7522 u18 18) u82 82),Z1650,Z1650⟩,(R u101 (R u85 Z2746 85) 101),Z3830⟩,⟨⟨Z989,(R Z5659 u56 56),Z989,Z989⟩,(R u110 (R u101 Z1939 101) 110),(R u57 Z2951 57),(R Z4216 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4765 u8 8) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,(R (R Z6899 u7 7) u71 71),Z1307,Z1307⟩,Z2392,Z3292⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5070 u78 78),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1533,(R (R Z7164 u7 7) u71 71),Z1533,Z1533⟩,Z2627,Z3570⟩,⟨⟨Z757,(R (R Z5378 u36 36) u56 56),Z757,Z757⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7563 u18 18) u82 82),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2800,Z3879⟩,⟨⟨Z1040,(R Z5716 u36 36),Z1040,Z1040⟩,(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R u44 Z3069 44),Z4412⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4895 u8 8),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u27 Z1395 27),Z6998,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2433,Z3309⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R Z5135 u78 78),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨(R u27 Z1566 27),Z7344,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2676,Z3619⟩,⟨⟨Z809,(R Z5460 u56 56),Z809,Z809⟩,Z1813,Z2855,(R (R Z4012 u8 8) u36 36)⟩,⟨⟨Z1111,(R Z5819 u56 56),Z1111,Z1111⟩,(R u110 (R u74 Z2162 74) 110),(R u121 Z3142 121),Z4520⟩⟩,⟨⟨⟨Z186,Z4932,Z186,Z186⟩,⟨(R u91 Z1427 91),(R (R Z7073 u7 7) u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u57 Z2490 57),Z3372⟩,⟨⟨(R Z586 u10 10),(R Z5190 u78 78),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1621,Z7442,Z1621,Z1621⟩,Z2694,Z3727⟩,⟨⟨(R u65 Z872 65),Z5529,(R u65 Z872 65),(R u65 Z872 65)⟩,(R u37 Z1881 37),(R Z2909 u104 104),Z4088⟩,⟨⟨(R u85 Z1176 85),(R Z5870 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u44 Z2230 44),(R u110 Z3198 110),(R Z4584 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4680 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1238,(R (R Z6805 u18 18) u82 82),Z1238,Z1238⟩,(R u110 Z2366 110),Z3267⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z5026,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1510,(R (R Z7126 u7 7) u71 71),Z1510,Z1510⟩,(R Z2589 u82 82),Z3512⟩,⟨⟨Z673,(R Z5323 u56 56),Z673,Z673⟩,⟨Z1654,(R (R Z7530 u18 18) u82 82),Z1654,Z1654⟩,Z2771,Z3854⟩,⟨⟨(R Z1011 u18 18),Z5684,(R Z1011 u18 18),(R Z1011 u18 18)⟩,(R u40 (R u37 Z1959 37) 40),(R u57 Z2956 57),Z4272⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4795 u8 8) u56 56),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u74 Z1345 74),Z6941,(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2411,Z3297⟩,⟨⟨(R u65 Z450 65),(R Z5083 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1544,(R (R Z7168 u7 7) u71 71),Z1544,Z1544⟩,Z2639,Z3577⟩,⟨⟨Z773,Z5387,Z773,Z773⟩,⟨Z1752,Z7683,Z1752,Z1752⟩,Z2804,Z3886⟩,⟨⟨(R u85 Z1072 85),(R Z5749 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R u57 Z2067 57),(R (R Z3099 u108 108) u123 123),Z4444⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4907 u78 78),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1399 27),Z7029,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u44 Z2442 44),Z3313⟩,⟨⟨(R u27 Z522 27),(R Z5162 u78 78),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1580 91),Z7365,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2680,Z3641⟩,⟨⟨Z813,Z5494,Z813,Z813⟩,Z1847,Z2886,(R Z4020 u8 8)⟩,⟨⟨(R u85 Z1125 85),Z5841,(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z2207,(R u121 Z3150 121),Z4536⟩⟩,⟨⟨⟨Z190,Z4967,Z190,Z190⟩,⟨Z1447,(R (R Z7080 u7 7) u71 71),Z1447,Z1447⟩,(R u121 Z2525 121),Z3380⟩,⟨⟨(R u74 Z602 74),Z5235,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1629,(R (R Z7501 u18 18) u82 82),Z1629,Z1629⟩,Z2698,Z3775⟩,⟨⟨(R u27 Z945 27),Z5589,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1891 101),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4112⟩,⟨⟨(R u85 Z1187 85),(R (R (R (R Z6734 u7 7) u18 18) u71 71) u82 82),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u44 Z2239 44),(R u110 Z3204 110),(R Z4608 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4704,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1244,Z6874,Z1244,Z1244⟩,(R u110 (R Z2377 u78 78) 110),Z3274⟩,⟨⟨Z393,Z5040,Z393,Z393⟩,⟨Z1517,(R (R Z7135 u7 7) u71 71),Z1517,Z1517⟩,(R Z2593 u82 82),Z3540⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z5356,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨Z1658,(R (R Z7537 u18 18) u82 82),Z1658,Z1658⟩,(R Z2778 u38 38),Z3861⟩,⟨⟨Z1032,Z5691,Z1032,Z1032⟩,(R u37 Z1970 37),(R u121 Z2976 121),Z4304⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4842 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1379 91),(R (R Z6949 u18 18) u82 82),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2418,Z3301⟩,⟨⟨(R u74 Z499 74),(R (R Z5098 u56 56) u78 78),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1552 u78 78),(R (R Z7172 u7 7) u71 71),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R Z2645 u123 123),Z3595⟩,⟨⟨Z777,Z5400,Z777,Z777⟩,⟨Z1762,Z7762,Z1762,Z1762⟩,Z2834,(R (R Z3980 u8 8) u78 78)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z5770 u36 36) u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2117,(R (R Z3103 u108 108) u123 123),Z4472⟩⟩,⟨⟨⟨Z176,(R (R Z4917 u56 56) u78 78),Z176,Z176⟩,⟨(R u27 Z1403 27),(R (R Z7058 u7 7) u71 71),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u44 (R u40 Z2452 40) 44),Z3322⟩,⟨⟨(R u91 Z550 91),(R Z5176 u78 78),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1590 91),(R (R Z7402 u18 18) u82 82),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2685,Z3661⟩,⟨⟨Z823,(R Z5505 u56 56),Z823,Z823⟩,(R (R Z1865 u104 104) u108 108),Z2892,(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z1136,Z5850,Z1136,Z1136⟩,(R (R Z2219 u108 108) u123 123),(R Z3179 u46 46),Z4552⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4989,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1475 85),(R (R (R (R Z7086 u7 7) u18 18) u71 71) u82 82),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2547,Z3443⟩,⟨⟨(R Z616 u108 108),Z5251,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1640,(R (R Z7509 u18 18) u82 82),Z1640,Z1640⟩,(R u37 Z2708 37),Z3789⟩,⟨⟨(R u91 Z970 91),Z5596,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1896 101),(R u121 Z2939 121),(R (R Z4152 u36 36) u78 78)⟩,⟨⟨Z1202,(R (R Z6744 u7 7) u71 71),Z1202,Z1202⟩,(R u37 Z2291 37),(R Z3234 u59 59),(R Z4636 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4724,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1249,(R (R Z6889 u7 7) u71 71),Z1249,Z1249⟩,(R u110 (R Z2381 u78 78) 110),Z3283⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z5060 u78 78),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1527,(R (R Z7142 u7 7) u71 71),Z1527,Z1527⟩,(R Z2618 u59 59),Z3564⟩,⟨⟨(R Z749 u7 7),(R Z5363 u36 36),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7559 u18 18) u82 82),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2790,Z3868⟩,⟨⟨(R Z1036 u82 82),Z5705,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u101 Z1998 101),(R u121 Z2980 121),(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1388 91),(R (R Z6957 u18 18) u82 82),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2429,Z3305⟩,⟨⟨(R (R u74 Z506 74) u78 78),(R Z5120 u78 78),(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨(R u27 Z1559 27),(R (R Z7309 u18 18) u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2651,Z3614⟩,⟨⟨Z793,Z5411,Z793,Z793⟩,⟨(R Z1788 u36 36),Z7789,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2841,(R Z3996 u8 8)⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z5789,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u110 (R u74 Z2150 74) 110),(R u57 Z3112 57),Z4504⟩⟩,⟨⟨⟨Z181,Z4923,Z181,Z181⟩,⟨(R u91 Z1423 91),(R (R Z7067 u7 7) u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u110 Z2465 110),Z3341⟩,⟨⟨(R u91 Z558 91),(R Z5184 u78 78),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1597 91),(R (R Z7409 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2690,Z3691⟩,⟨⟨(R Z827 u78 78),Z5523,(R Z827 u78 78),(R Z827 u78 78)⟩,(R (R Z1869 u104 104) u108 108),Z2900,(R Z4052 u78 78)⟩,⟨⟨Z1148,Z5856,Z1148,Z1148⟩,(R u44 Z2224 44),(R u110 Z3192 110),(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4997,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1496 u89 89),(R (R (R (R Z7093 u7 7) u18 18) u71 71) u82 82),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2568,Z3463⟩,⟨⟨Z628,(R Z5270 u36 36),Z628,Z628⟩,⟨Z1646,(R (R Z7517 u18 18) u82 82),Z1646,Z1646⟩,(R u101 Z2738 101),Z3813⟩,⟨⟨(R u91 Z979 91),(R Z5634 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 (R Z1904 u69 69) 101),Z2946,(R Z4180 u78 78)⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R Z6779 u18 18) u82 82),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u110 (R u101 Z2310 101) 110),Z3251,Z4652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4664,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1235,(R (R Z6802 u18 18) u82 82),Z1235,Z1235⟩,(R u110 Z2356 110),(R Z3263 u123 123)⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z5018 u36 36),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1507,(R (R Z7118 u7 7) u71 71),Z1507,Z1507⟩,Z2581,Z3508⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z5296,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨Z1651,(R (R Z7526 u18 18) u82 82),Z1651,Z1651⟩,Z2753,Z3833⟩,⟨⟨Z995,(R Z5665 u36 36),Z995,Z995⟩,(R u110 (R u101 Z1940 101) 110),(R u57 Z2952 57),Z4228⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4780 u8 8) u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z6900 u7 7) u71 71),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2401,Z3294⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5072 u78 78),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1537,(R (R Z7165 u7 7) u71 71),Z1537,Z1537⟩,Z2630,Z3572⟩,⟨⟨Z760,Z5382,Z760,Z760⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7564 u18 18) u82 82),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2801,Z3880⟩,⟨⟨(R Z1041 u82 82),(R Z5734 u56 56),(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R Z3074 u59 59),Z4416⟩⟩,⟨⟨⟨Z141,(R (R Z4898 u8 8) u56 56),Z141,Z141⟩,⟨(R u27 Z1396 27),Z7004,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2434,Z3310⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R (R Z5144 u56 56) u78 78),(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨(R u27 Z1570 27),Z7349,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2677,Z3620⟩,⟨⟨Z810,(R (R Z5469 u36 36) u56 56),Z810,Z810⟩,Z1814,Z2856,(R Z4015 u8 8)⟩,⟨⟨Z1115,Z5820,Z1115,Z1115⟩,Z2170,(R u121 Z3143 121),Z4524⟩⟩,⟨⟨⟨Z187,Z4934,Z187,Z187⟩,⟨(R u91 Z1428 91),(R (R Z7077 u7 7) u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z2516 121),Z3373⟩,⟨⟨(R u74 Z592 74),Z5196,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1622,Z7448,Z1622,Z1622⟩,Z2695,Z3750⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5542 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R u37 Z1888 37) u38 38),(R Z2910 u104 104),Z4092⟩,⟨⟨(R u85 Z1178 85),(R Z5871 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u44 Z2233 44),(R u110 Z3200 110),(R Z4588 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4688,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1239,Z6852,Z1239,Z1239⟩,(R u110 Z2367 110),Z3268⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z5029,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1513,(R (R Z7128 u7 7) u71 71),Z1513,Z1513⟩,(R Z2590 u82 82),Z3515⟩,⟨⟨Z674,Z5328,Z674,Z674⟩,⟨Z1655,(R (R Z7534 u18 18) u82 82),Z1655,Z1655⟩,(R (R Z2774 u38 38) u56 56),Z3858⟩,⟨⟨(R Z1013 u18 18),Z5688,(R Z1013 u18 18),(R Z1013 u18 18)⟩,(R u40 (R u37 Z1960 37) 40),(R u121 Z2973 121),(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4796 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u74 Z1352 74),Z6942,(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2414,Z3298⟩,⟨⟨(R u74 Z488 74),(R (R Z5084 u56 56) u78 78),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1547 u78 78),(R (R Z7169 u7 7) u71 71),(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R Z2641 u123 123),Z3579⟩,⟨⟨(R Z774 u71 71),Z5390,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1759,Z7694,Z1759,Z1759⟩,Z2805,Z3890⟩,⟨⟨(R u85 Z1073 85),(R Z5761 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u121 Z2093 121),(R Z3100 u123 123),(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4908 u78 78),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1400 27),Z7030,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u40 Z2443 40),Z3314⟩,⟨⟨(R u27 Z531 27),(R Z5165 u78 78),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1584 91),(R (R Z7399 u18 18) u82 82),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2681,Z3642⟩,⟨⟨Z820,(R Z5495 u56 56),Z820,Z820⟩,Z1848,Z2887,(R Z4024 u8 8)⟩,⟨⟨(R u85 Z1129 85),(R Z5847 u56 56),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2209,Z3155,(R Z4540 u56 56)⟩⟩,⟨⟨⟨Z191,Z4977,Z191,Z191⟩,⟨(R (R Z1468 u21 21) u25 25),(R (R (R (R Z7083 u7 7) u18 18) u71 71) u82 82),(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,(R u121 Z2529 121),Z3433⟩,⟨⟨(R u74 Z603 74),Z5240,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1631,(R (R Z7502 u18 18) u82 82),Z1631,Z1631⟩,Z2699,Z3776⟩,⟨⟨(R u27 Z954 27),Z5591,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1892 101),(R u121 Z2931 121),Z4116⟩,⟨⟨(R u85 Z1189 85),(R (R Z6737 u7 7) u71 71),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u44 Z2242 44),Z3211,Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4712 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1245,Z6882,Z1245,Z1245⟩,(R u110 (R Z2378 u78 78) 110),Z3276⟩,⟨⟨Z396,(R Z5043 u56 56),Z396,Z396⟩,⟨Z1519,(R (R Z7136 u7 7) u71 71),Z1519,Z1519⟩,Z2600,Z3546⟩,⟨⟨Z724,Z5358,Z724,Z724⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7538 u18 18) u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R Z2779 u38 38) u56 56),Z3862⟩,⟨⟨Z1033,Z5693,Z1033,Z1033⟩,(R u37 Z1972 37),(R u121 Z2977 121),Z4308⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4845 u8 8) u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1380 91),(R (R Z6950 u18 18) u82 82),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2425,Z3302⟩,⟨⟨(R u74 Z500 74),(R Z5099 u78 78),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1553,(R (R Z7293 u18 18) u82 82),Z1553,Z1553⟩,(R Z2646 u123 123),Z3596⟩,⟨⟨Z778,(R Z5404 u56 56),Z778,Z778⟩,⟨Z1763,Z7765,Z1763,Z1763⟩,Z2837,(R Z3984 u8 8)⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z5771 u36 36),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u44 Z2119 44),Z3105,Z4484⟩⟩,⟨⟨⟨Z178,(R Z4918 u78 78),Z178,Z178⟩,⟨(R u27 Z1404 27),(R (R Z7059 u7 7) u71 71),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u44 (R u40 Z2453 40) 44),Z3326⟩,⟨⟨(R u91 Z554 91),(R Z5177 u78 78),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1591 91),(R (R Z7406 u18 18) u82 82),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2686,Z3663⟩,⟨⟨(R Z824 u78 78),Z5506,(R Z824 u78 78),(R Z824 u78 78)⟩,(R (R Z1866 u104 104) u108 108),Z2894,(R Z4040 u8 8)⟩,⟨⟨Z1137,(R Z5853 u56 56),Z1137,Z1137⟩,(R (R Z2220 u108 108) u123 123),Z3180,(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4992 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1476,(R (R (R (R Z7090 u7 7) u18 18) u71 71) u82 82),Z1476,Z1476⟩,Z2553,Z3454⟩,⟨⟨Z618,Z5253,Z618,Z618⟩,⟨Z1641,(R (R Z7511 u18 18) u82 82),Z1641,Z1641⟩,(R u101 Z2729 101),Z3792⟩,⟨⟨(R u91 Z971 91),(R Z5604 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1898 101),(R u121 Z2940 121),(R Z4160 u78 78)⟩,⟨⟨Z1206,(R (R Z6745 u7 7) u71 71),Z1206,Z1206⟩,(R u37 Z2296 37),Z3240,Z4640⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4728,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1250,(R (R Z6891 u7 7) u71 71),Z1250,Z1250⟩,Z2382,(R Z3288 u56 56)⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z5065 u78 78),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1528,(R (R Z7143 u7 7) u71 71),Z1528,Z1528⟩,Z2621,Z3566⟩,⟨⟨Z751,(R Z5369 u56 56),Z751,Z751⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7560 u18 18) u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2792,Z3874⟩,⟨⟨(R Z1037 u82 82),(R Z5710 u36 36),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R (R Z2009 u71 71) u104 104),(R u121 Z2981 121),Z4380⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4865 u8 8) u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1390 91),(R (R Z6958 u18 18) u82 82),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2430,Z3306⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R Z5121 u78 78),(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨(R u27 Z1560 27),(R (R Z7310 u18 18) u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2656,Z3615⟩,⟨⟨(R Z801 u8 8),(R Z5412 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1799,Z7790,Z1799,Z1799⟩,Z2850,(R Z4000 u8 8)⟩,⟨⟨Z1095,Z5793,Z1095,Z1095⟩,(R u74 Z2152 74),(R u121 Z3132 121),Z4508⟩⟩,⟨⟨⟨Z182,Z4924,Z182,Z182⟩,⟨(R u91 Z1424 91),(R (R (R (R Z7068 u7 7) u18 18) u71 71) u82 82),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2471,Z3352⟩,⟨⟨Z560,(R (R Z5187 u56 56) u78 78),Z560,Z560⟩,⟨(R u91 Z1598 91),Z7429,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2691,Z3692⟩,⟨⟨Z828,Z5525,Z828,Z828⟩,(R (R Z1870 u104 104) u108 108),Z2903,Z4076⟩,⟨⟨(R Z1170 u21 21),(R Z5857 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u44 Z2226 44),Z3193,(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4999,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1500,(R (R (R (R Z7094 u7 7) u18 18) u71 71) u82 82),Z1500,Z1500⟩,Z2570,Z3465⟩,⟨⟨Z640,(R Z5274 u36 36),Z640,Z640⟩,⟨Z1647,(R (R Z7519 u18 18) u82 82),Z1647,Z1647⟩,(R u101 Z2740 101),Z3814⟩,⟨⟨(R u91 Z980 91),Z5635,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u110 (R u101 Z1936 101) 110),(R u57 Z2947 57),(R Z4184 u78 78)⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R (R Z6794 u18 18) u82 82),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u110 (R u101 Z2311 101) 110),(R Z3258 u123 123),Z4656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18484 ok18484)
