import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s32606 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16913031292) (lf 8560280138883256778800) (lf 90119)) (node (lf 6789194545579406164104) (lf 8855401009271242670104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 745551) (lf 9372026976508780085344) (lf 745551) (lf 745551)) (node (lf 62129856946281) (lf 8559928838321111941132) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2952896522) (lf 125358553464843) (lf 2952896522) (lf 2952896522)) (node (lf 26941189365801) (lf 8412499016312405999656) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853203) (lf 1112511163147206668) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 1044912086746726412) (lf 2023655) (lf 2023655))) (node (node (lf 102815008792731) (lf 102265856147496) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 1035937877001551916) (lf 3825639449) (lf 3825639449)) (node (lf 70925010313249) (lf 1044931878560006192) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023825007) (lf 738675003700281370) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 53330676293657) (lf 125359358771296) (lf 53330676293657) (lf 53330676293657)) (node (lf 103915996946589) (lf 1135017070146060352) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108608659625) (lf 8191047997842755108872) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522861) (lf 1153024867290284064) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9463472261) (lf 1135014318951071772) (lf 8560280145480326545468) (lf 9463472261)) (node (lf 128655344124066) (lf 8486258964412544385052) (lf 128655344124066) (lf 128655344124066)) (node (lf 1966280) (lf 630578718045208584) (lf 1966280) (lf 1966280)) (node (lf 141303419347121) (lf 792710503452639244) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10604372102) (lf 1135032463510175844) (lf 10604372102) (lf 10604372102)) (node (lf 106114751783081) (lf 9150449844055423057960) (lf 106114751783081) (lf 106114751783081)) (node (lf 68176164134940) (lf 1112492471583473678) (lf 68176164134940) (lf 68176164134940)) (node (lf 2056315) (lf 792711602964267022) (lf 2056315) (lf 2056315))) (node (node (lf 4093878299) (lf 125355869110316) (lf 4093878299) (lf 4093878299)) (node (lf 16711622809) (lf 9371981911925203976236) (lf 16711622809) (lf 16711622809)) (node (lf 59930430971941) (lf 1062970470351863900) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841345) (lf 6936768489915630878746) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 450384154677518370) (lf 139654620758136) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 8523341855) (lf 9372062987713613070400) (lf 8523341855) (lf 8523341855)) (node (lf 9150666052579048063144) (lf 6936714436824497684488) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522881) (lf 1062977062656868384) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 878307492130979886) (lf 9445723866517553774662) (lf 11208302727)) (node (lf 15906250925) (lf 1117002669220626460) (lf 15906250925) (lf 15906250925)) (node (lf 1761367) (lf 1062924286098300936) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 9445471633052583362572) (lf 2023603) (lf 2023603))) (node (node (lf 3489890328) (lf 95667712540696) (lf 3489890328) (lf 3489890328)) (node (lf 1482805) (lf 9298167911833444024360) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 98418102239264) (lf 1826911) (lf 1826911)) (node (lf 70926889492573) (lf 738668411596603406) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506572230797) (lf 102266661453876) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 1008916279371497518) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099008067021611172) (lf 140754065293422) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926084087873) (lf 8707854079378573721626) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 8412526040113757855876) (lf 7895963151853741735960) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96716463925156082222497824) (lf 1080990367828803686) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 62129722662957) (lf 7305757404690416893960) (lf 62129722662957) (lf 62129722662957)) (node (lf 3449251) (lf 8560136017098110894116) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261111943) (lf 1008913531800387648) (lf 1062971565232980062) (lf 110512261111943)) (node (lf 130304812884109) (lf 6346436652957855711262) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120885273) (lf 76973800161292) (lf 8120885273) (lf 8120885273)) (node (lf 16712114405) (lf 8117459182130410602508) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214797321) (lf 105563585773596) (lf 2214797321) (lf 2214797321)) (node (lf 1515687) (lf 6862999537914772619308) (lf 1515687) (lf 1515687)) (node (lf 122610245099679) (lf 806241101328810020) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224719069) (lf 8707754993589701623822) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105014032031887) (lf 139650862661696) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570745373) (lf 116561655791668) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129454243941) (lf 6051171642093026263048) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304224555201) (lf 90167335747616) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 89464347826474012186542088) (lf 900825488791437336) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1859779) (lf 1135032464651026532) (lf 1859779) (lf 1859779)) (node (lf 139104127590573) (lf 999873891449683976) (lf 139104127590573) (lf 139104127590573)) (node (lf 13087637548) (lf 9445777891021384646692) (lf 13087637548) (lf 13087637548))))) (node (node (node (node (lf 18692905713670) (lf 109961363521547) (lf 8560289146082511536176) (lf 18692905713670)) (node (lf 8560118009301034123400) (lf 8855464059666025971736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925315) (lf 8855473108646722584676) (lf 1925315) (lf 1925315)) (node (lf 62129856913457) (lf 693631310576697356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11543879812) (lf 1008923977362178134) (lf 11543879812) (lf 11543879812)) (node (lf 62125695688745) (lf 7084360464600666636328) (lf 62125695688745) (lf 62125695688745)) (node (lf 16846151899) (lf 1112516660705427468) (lf 16846151899) (lf 16846151899)) (node (lf 8658034793) (lf 1152998479011627020) (lf 8658034793) (lf 8658034793))) (node (node (lf 120407194820755) (lf 123156577386536) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120705081) (lf 1080980470345105452) (lf 8120705081) (lf 8120705081)) (node (lf 17248821471) (lf 1112510066856788028) (lf 17248821471) (lf 17248821471)) (node (lf 115457138711704186634616894) (lf 990876586591125530) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 432380750814494744) (lf 139653010145376) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 7084401006900703232156) (lf 8412724209487914467392) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136904835915977) (lf 9445426594857286320136) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424565) (lf 1062958370958917664) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 878307491728326696) (lf 8560289152679581302844) (lf 1105927)) (node (lf 59926672416805) (lf 6862963500321660567580) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430150867) (lf 806222407751811080) (lf 14430150867) (lf 14430150867)) (node (lf 16175145137) (lf 999876089398689804) (lf 16175145137) (lf 16175145137))) (node (node (lf 1204243) (lf 1135033563021803622) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 1026930677478359080) (lf 132504104607917) (lf 132504104607917)) (node (lf 139103053766869) (lf 1044933529370951694) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114833147) (lf 999877188910317582) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569883) (lf 138550008840236) (lf 51131384569883) (lf 51131384569883)) (node (lf 11585104751533025091634) (lf 9372062976718496792620) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 130307766132963) (lf 122057804071006) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023743073) (lf 8560081968405024210970) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 125905424130211) (lf 6641530511643681980440) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114341567) (lf 125358554284132) (lf 17114341567) (lf 17114341567)) (node (lf 9150666052578913616040) (lf 8560027915313891016712) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391845) (lf 1153051255569743904) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13355835527) (lf 878307492533633076) (lf 9445777909713082318918) (lf 13355835527)) (node (lf 12684992653) (lf 1135023664799907868) (lf 12684992653) (lf 12684992653)) (node (lf 6376054807) (lf 98415418392584) (lf 6376054807) (lf 6376054807)) (node (lf 1859795) (lf 8191147079233580695564) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 13423018008) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337380) (lf 9150611973642008690728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364451415) (lf 135802302988320) (lf 69825364451415) (lf 69825364451415)) (node (lf 68726792364093) (lf 8117360104038119899150) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 120956816408716) (lf 105565599039546) (lf 120956816408716) (lf 120956816408716)) (node (lf 33539064438813) (lf 1117002670428586030) (lf 33539064438813) (lf 33539064438813)) (node (lf 61029942616103) (lf 6051162634893771505672) (lf 61029942616103) (lf 61029942616103)) (node (lf 141304359002305) (lf 999883787054333978) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11745435815) (lf 8855193843688383250456) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171377) (lf 1144046260170244208) (lf 106115557171377) (lf 106115557171377)) (node (lf 504463088763568172) (lf 8707709954294892953608) (lf 504463088763568172) (lf 504463088763568172)) (node (lf 3391869) (lf 8707755005684329529380) (lf 3391869) (lf 3391869)))) (node (node (node (lf 110512261243017) (lf 1116999922857476160) (lf 9445795942803289505896) (lf 110512261243017)) (node (lf 61026049777679) (lf 9371954882630858309662) (lf 61026049777679) (lf 61026049777679)) (node (lf 65977140822040) (lf 1112485874379390988) (lf 65977140822040) (lf 65977140822040)) (node (lf 16980549845) (lf 891789699415851020) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825410057) (lf 125354795368476) (lf 3825410057) (lf 3825410057)) (node (lf 1466535) (lf 9150395803058917769260) (lf 1466535) (lf 1466535)) (node (lf 1008928926708973726) (lf 1044925280483172388) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224522429) (lf 8707854072781503954958) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122608365592719) (lf 16107765872) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472891) (lf 9150611980239078457396) (lf 139101174472891) (lf 139101174472891)) (node (lf 62129454243881) (lf 8117206978352254140424) (lf 62129454243881) (lf 62129454243881)) (node (lf 9482770506747171700960) (lf 990888681219162144) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 128104447402149) (lf 116561655562264) (lf 128104447402149) (lf 128104447402149)) (node (lf 56080328089606) (lf 1144046260975550576) (lf 56080328089606) (lf 56080328089606)) (node (lf 1135037413930598572) (lf 9445777875628221857800) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 13087801408) (lf 8117414165925346115632) (lf 13087801408) (lf 13087801408))))) (node (node (node (node (lf 1597573) (lf 1080971123154092056) (lf 9445777897618454413360) (lf 1597573)) (node (lf 15772016813) (lf 9372026936926361485336) (lf 15772016813) (lf 15772016813)) (node (lf 7449731143) (lf 9298276031209849946212) (lf 7449731143) (lf 7449731143)) (node (lf 70926084186161) (lf 7305604284502109274124) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 25840603750407) (lf 1035951072684589152) (lf 25840603750407) (lf 25840603750407)) (node (lf 62126769446957) (lf 8412553059507934543912) (lf 62126769446957) (lf 62126769446957)) (node (lf 9224371956933029675162) (lf 1153057303689166860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 6936669404126758780942) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 981886983818403986) (lf 136350717116456) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622761) (lf 8412724198492798189612) (lf 12416622761) (lf 12416622761)) (node (lf 7181492323) (lf 1044943977214443590) (lf 7181492323) (lf 7181492323)) (node (lf 1153061709118619838) (lf 84669777575962) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1351843) (lf 139653278580836) (lf 1351843) (lf 1351843)) (node (lf 9298010295745849426076) (lf 9371954901322555981888) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 132506789388457) (lf 891787497707929608) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 1044956066809085984) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 1080971124227833896) (lf 8707908141265799938108) (lf 4764803079)) (node (lf 33538124849165) (lf 954858788983521308) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 135798813097992) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 1152998479010988044) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 1144046259834699888) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564880040) (lf 1144024267790204968) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 123709890928797) (lf 98416625713178) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816747) (lf 1152999578522615822) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537319477261) (lf 105564793733166) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 9150395804158429397038) (lf 138001394393243) (lf 138001394393243)) (node (lf 130307766132901) (lf 1062977067421630568) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889590881) (lf 8117414153830718210074) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125906229469349) (lf 7895909108658213191704) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 1080981571735781462) (lf 12819226783) (lf 12819226783)) (node (lf 15906726115) (lf 6936768480020026228744) (lf 15906726115) (lf 15906726115)) (node (lf 3457393) (lf 8117360116132747804708) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 1080971125033140276) (lf 8560289170271767347292) (lf 1122313)) (node (lf 97318390243469) (lf 9298167905236374257692) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 639588116323221516) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 9445525676248111906828) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 125354526933016) (lf 10671546515) (lf 10671546515)) (node (lf 846777897163571364) (lf 9371981909726180720680) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 4649011904371877330974) (lf 127555362160672) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 114852565098911132447113276) (lf 792711607125147662) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302559) (lf 14228652096) (lf 1302559) (lf 1302559)) (node (lf 35738221977629) (lf 7084387492795500675124) (lf 35738221977629) (lf 35738221977629)) (node (lf 128108608643271) (lf 8117197971152999383048) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358904033) (lf 1062934181837635610) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15503581351) (lf 954857689203441688) (lf 15503581351) (lf 15503581351)) (node (lf 869299194305118384) (lf 1080981572541087830) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 132507057873125) (lf 8707754990291166740488) (lf 132507057873125) (lf 132507057873125)) (node (lf 3383707) (lf 8707854084876131860516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7379454317793297612932) (lf 14228717763) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819243183) (lf 8264916056523206393896) (lf 12819243183) (lf 12819243183)) (node (lf 6376104027) (lf 1112497969007476748) (lf 6376104027) (lf 6376104027)) (node (lf 16443416757) (lf 8707854071681992327180) (lf 16443416757) (lf 16443416757))) (node (node (lf 101165338640520) (lf 139648446742556) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023615) (lf 954868685662060588) (lf 2023615) (lf 2023615)) (node (lf 6510338141) (lf 1153019921904435236) (lf 6510338141) (lf 6510338141)) (node (lf 139104127525053) (lf 999877189984567310) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 999903581552459918) (lf 14363033686) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 103916399599773) (lf 9150449853951027707962) (lf 103916399599773) (lf 103916399599773)) (node (lf 66527500738601) (lf 639585921259388936) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482761497348356702400) (lf 96764405612576) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 97318121808009) (lf 1144024266716463128) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035937878814244998) (lf 8855464093750886432854) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826572574767) (lf 5682236762817187397644) (lf 69826572574767) (lf 69826572574767)) (node (lf 14362894422) (lf 846773494351364144) (lf 14362894422) (lf 14362894422))))) (node (node (node (node (lf 1335443) (lf 1026927927893983260) (lf 8707755018878469062716) (lf 1335443)) (node (lf 102266259734690) (lf 6862945485923151052828) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449731087) (lf 9372026979807314968678) (lf 7449731087) (lf 7449731087)) (node (lf 141303419347177) (lf 8707556834106585333772) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 351306061715726346) (lf 1144037463741677664) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 504438345926295596) (lf 8265006128515753967656) (lf 504438345926295596) (lf 504438345926295596)) (node (lf 68176164135002) (lf 1112479277443743758) (lf 68176164135002) (lf 68176164135002)) (node (lf 9445854497302812360888) (lf 8707556835206096961550) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143888236557) (lf 13423181868) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 9150611975841031946284) (lf 12953526425) (lf 12953526425)) (node (lf 15504007331) (lf 1153030368271532102) (lf 15504007331) (lf 15504007331)) (node (lf 2105473) (lf 8191093043734633545754) (lf 2105473) (lf 2105473))) (node (node (lf 24741763391523) (lf 136355548954736) (lf 24741763391523) (lf 24741763391523)) (node (lf 4362592287) (lf 9150666030031676768320) (lf 4362592287) (lf 4362592287)) (node (lf 136905372803273) (lf 1062924286098145288) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522875) (lf 1044957166320730144) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764917767) (lf 878307491996762156) (lf 9445795918614033694780) (lf 4764917767)) (node (lf 90673421238059478307602444) (lf 9297996768450533867548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 134155184283858) (lf 1112497968739041288) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007219) (lf 8117306059743079727116) (lf 2007219) (lf 2007219))) (node (node (lf 28589181566994) (lf 85772107743256) (lf 28589181566994) (lf 28589181566994)) (node (lf 1482931) (lf 1080980470076669992) (lf 1482931) (lf 1482931)) (node (lf 1008927827197329564) (lf 1062947928685772826) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846119099) (lf 8117306060842591354894) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241361933) (lf 125356003328046) (lf 6241361933) (lf 6241361933)) (node (lf 1548349) (lf 9297996778346138517550) (lf 1548349) (lf 1548349)) (node (lf 9003074085041039229092) (lf 129754385465452) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889394241) (lf 9445579727140221845530) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8412526040113757855906) (lf 6641584554839210524696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221944865) (lf 1035953272043389028) (lf 35738221944865) (lf 35738221944865)) (node (lf 2056427) (lf 8560081958509419560968) (lf 2056427) (lf 2056427)) (node (lf 3539315) (lf 792723701753053220) (lf 3539315) (lf 3539315)))) (node (node (node (lf 21991843241990) (lf 1080971125435793466) (lf 1062970465721352284) (lf 21991843241990)) (node (lf 130304007577741) (lf 9150666010240467468316) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568553853078) (lf 806229005090111500) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566565) (lf 8560136003903971360780) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642887) (lf 138548666662936) (lf 14429642887) (lf 14429642887)) (node (lf 1098981675319574692) (lf 9298275998224501112872) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123710025195679) (lf 12013387808) (lf 123710025195679) (lf 123710025195679)) (node (lf 139105067180253) (lf 8707709957593427836942) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52229017165839) (lf 126456722931776) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311901) (lf 8412580087702768582708) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076843046387410583718) (lf 630578722004631560) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224751841) (lf 990882084149297184) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 57727649128485) (lf 8855220865286147522584) (lf 57727649128485) (lf 57727649128485)) (node (lf 1153027620231119024) (lf 1117015867118256224) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307900350637) (lf 8707854069482969071624) (lf 130307900350637) (lf 130307900350637)) (node (lf 13087473688) (lf 999889284612472868) (lf 13087473688) (lf 13087473688)))) (node (node (node (lf 122891) (lf 138551888470140) (lf 122891) (lf 122891)) (node (lf 11745419407) (lf 9297933724652820332584) (lf 11745419407) (lf 11745419407)) (node (lf 8255168603) (lf 1112510063635562508) (lf 8255168603) (lf 8255168603)) (node (lf 974951) (lf 8707863078881247084556) (lf 974951) (lf 974951))) (node (node (lf 50029859676187) (lf 139648580960286) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653869361316282518) (lf 9298023798844391161900) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338081) (lf 990890336124108848) (lf 6510338081) (lf 6510338081)) (node (lf 9445872513899808129212) (lf 9445777878926756741134) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 35736342749209) (lf 16644735096) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472885) (lf 9298185936127558189114) (lf 139101174472885) (lf 139101174472885)) (node (lf 540493534982881320) (lf 6493947543058389352456) (lf 540493534982881320) (lf 540493534982881320)) (node (lf 3375401) (lf 999902477677985824) (lf 3375401) (lf 3375401))) (node (node (lf 128104447385737) (lf 1080980469002928152) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512009) (lf 9150612004428334268512) (lf 13490512009) (lf 13490512009)) (node (lf 4132570630350539702318) (lf 6936615359831718608908) (lf 4132570630350539702318) (lf 4132570630350539702318)) (node (lf 15436636262) (lf 8560181059691454447664) (lf 15436636262) (lf 15436636262)))))) (node (node (node (node (node (lf 155655) (lf 17047249022) (lf 8707854091473201627184) (lf 155655)) (node (lf 8560118009301034123428) (lf 8855446045267516456984) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 876635) (lf 9298276029010826690656) (lf 876635) (lf 876635)) (node (lf 70926084202605) (lf 8707502790911056789516) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 24191134965770) (lf 131955624009840) (lf 24191134965770) (lf 24191134965770)) (node (lf 35737416622125) (lf 9150368779262130241576) (lf 35737416622125) (lf 35737416622125)) (node (lf 16846135515) (lf 1044912086343639052) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 9445777877827245113356) (lf 2023639) (lf 2023639))) (node (node (lf 120407194837147) (lf 105564391079976) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 1144024268058640428) (lf 8120639541) (lf 8120639541)) (node (lf 8657838113) (lf 1062947930162167856) (lf 8657838113) (lf 8657838113)) (node (lf 70927023726687) (lf 792718200034033690) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 288248520107065368) (lf 126458870415456) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 139100905971885) (lf 1144024269400817728) (lf 139100905971885) (lf 139100905971885)) (node (lf 136905372803303) (lf 8559982879317617229832) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440943) (lf 990900775847247904) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11074084997) (lf 1080971123556745246) (lf 8707854098070271393852) (lf 11074084997)) (node (lf 1417261) (lf 8855193845887406506012) (lf 1417261) (lf 1417261)) (node (lf 1966304) (lf 806221308240166920) (lf 1966304) (lf 1966304)) (node (lf 16175177905) (lf 846753699786391564) (lf 16175177905) (lf 16175177905))) (node (node (lf 11678113926) (lf 1144039662764933220) (lf 11678113926) (lf 11678113926)) (node (lf 132503030849705) (lf 9298023796645367906344) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709890978005) (lf 891811142040076302) (lf 123709890978005) (lf 123709890978005)) (node (lf 8523849851) (lf 846754799298019342) (lf 8523849851) (lf 8523849851))) (node (node (lf 6241361947) (lf 126455380754476) (lf 6241361947) (lf 6241361947)) (node (lf 9150449853405299277976) (lf 9298239971626505338924) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7047258149) (lf 1112518865097424988) (lf 7047258149) (lf 7047258149)) (node (lf 70927023808625) (lf 7305703371390492999706) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 450388552992464930) (lf 139654889193596) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 12953575611) (lf 9372081002112122585152) (lf 12953575611) (lf 12953575611)) (node (lf 8855486620552901755048) (lf 7305649318299359805448) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3547567) (lf 127550731649056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 1080971124630487086) (lf 8707863110767084290118) (lf 13355786375)) (node (lf 12684992677) (lf 1008922875233304604) (lf 12684992677) (lf 12684992677)) (node (lf 6376054867) (lf 1062947927477813256) (lf 6376054867) (lf 6376054867)) (node (lf 2056419) (lf 6936768482219049484300) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (node (lf 3825639461) (lf 9371954888128416448552) (lf 3825639461) (lf 3825639461)) (node (lf 53332690034719) (lf 96765009592352) (lf 53332690034719) (lf 53332690034719)) (node (lf 70926889492541) (lf 9445471634152094990350) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121508719730843) (lf 105565196386356) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504365) (lf 1026930677881012270) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 5239505895649074839560) (lf 1892455) (lf 1892455)) (node (lf 4759827490548327645248) (lf 990876587799576602) (lf 4759827490548327645248) (lf 4759827490548327645248))) (node (node (lf 3154452519) (lf 8264898033328603856920) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241712) (lf 1117019164847833190) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68727060930605) (lf 8117414143935113560072) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473785) (lf 8707709969688055742500) (lf 3473785) (lf 3473785)))) (node (node (node (lf 92919001325701) (lf 1026927930309902400) (lf 9445795937305731367006) (lf 92919001325701)) (node (lf 8707709976289488437388) (lf 7084324430306089467934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120967193) (lf 135799081533452) (lf 8120967193) (lf 8120967193)) (node (lf 16712114389) (lf 8191246158425383026700) (lf 16712114389) (lf 16712114389))) (node (node (lf 270361) (lf 13423050780) (lf 270361) (lf 270361)) (node (lf 1515671) (lf 7084360466799689891884) (lf 1515671) (lf 1515671)) (node (lf 140202699612319) (lf 846775147242684452) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224719037) (lf 891790798927478798) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122606218076303) (lf 1736904) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187765) (lf 1026930678283665460) (lf 106115557187765) (lf 106115557187765)) (node (lf 66527500755045) (lf 6493893499862860808200) (lf 66527500755045) (lf 66527500755045)) (node (lf 141303956250817) (lf 1153011673150554144) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 89464347826477860678582280) (lf 954868684319883288) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630279) (lf 1080990368634110054) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 9445732839631948070920) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 13087653934) (lf 1062939679395774500) (lf 13087653934) (lf 13087653934))))) (node (node (node (node (lf 1106053) (lf 116561320017944) (lf 8707863098672456384560) (lf 1106053)) (node (lf 8560118009301034107016) (lf 9150611964845915668504) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1925339) (lf 9150621013826612281444) (lf 1925339) (lf 1925339)) (node (lf 70926084202545) (lf 6051225687487578062860) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 11544002701) (lf 1080981571400237142) (lf 11544002701) (lf 11544002701)) (node (lf 62126769446959) (lf 8412526037910170271784) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967070875) (lf 1062947927746248716) (lf 14967070875) (lf 14967070875)) (node (lf 8121032761) (lf 693632410088325134) (lf 8121032761) (lf 8121032761))) (node (node (lf 120409073901723) (lf 125355600674856) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639529) (lf 1117009267364134956) (lf 8120639529) (lf 8120639529)) (node (lf 17248821469) (lf 1044938479656304700) (lf 17248821469) (lf 17248821469)) (node (lf 141304358985951) (lf 999883785980084250) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 432380750814478360) (lf 126459138850916) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 9298023808194401697964) (lf 8855446067257749012544) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108608430249) (lf 738665108095631368) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473717) (lf 108859033698336) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1006706695) (lf 1008913530189774888) (lf 8707863105269526151228) (lf 1006706695)) (node (lf 33538393350157) (lf 7084324429206577840156) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916691) (lf 74770213502984) (lf 14295916691) (lf 14295916691)) (node (lf 17248952497) (lf 1044912086343483404) (lf 17248952497) (lf 17248952497))) (node (node (lf 188435) (lf 1144040762276560998) (lf 188435) (lf 188435)) (node (lf 864788446912544936) (lf 1035937876733116456) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510733455517) (lf 1062947927880466446) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599019) (lf 1044913185855111182) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214830093) (lf 139649520484396) (lf 2214830093) (lf 2214830093)) (node (lf 12819341499) (lf 9372080991117006307372) (lf 12819341499) (lf 12819341499)) (node (lf 128108474425509) (lf 135804585099358) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023743041) (lf 8707655920994969059354) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 99517413531813) (lf 7084252369413516525592) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325103) (lf 136353670561912) (lf 12819325103) (lf 12819325103)) (node (lf 1925227) (lf 8707601867903835865096) (lf 1925227) (lf 1925227)) (node (lf 3457381) (lf 140746079191072) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13355901063) (lf 1008913530995081268) (lf 1062958371093446726) (lf 13355901063)) (node (lf 15906349229) (lf 9371909845535072895004) (lf 15906349229) (lf 15906349229)) (node (lf 5839052823) (lf 135798813736968) (lf 5839052823) (lf 5839052823)) (node (lf 1859763) (lf 8560081960708442816524) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 14228324376) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447589) (lf 9371972902526925963304) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364451359) (lf 135802974158880) (lf 69825364451359) (lf 69825364451359)) (node (lf 114852675792889672658419804) (lf 8191147080333092323342) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 120958896808090) (lf 14228602938) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723570860077) (lf 9150620984139798331438) (lf 68723570860077) (lf 68723570860077)) (node (lf 61029808365639) (lf 6493884492663606050824) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304358969585) (lf 9445732849527552720922) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15503532199) (lf 9297915701458217795608) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728441) (lf 1144050658216755320) (lf 141300197728441) (lf 141300197728441)) (node (lf 558507933760831532) (lf 846751504118808584) (lf 558507933760831532) (lf 558507933760831532)) (node (lf 3416479) (lf 9445624768634053771300) (lf 3416479) (lf 3416479)))) (node (node (node (lf 756688309476966532) (lf 1135014321366990912) (lf 1153049056546504808) (lf 756688309476966532)) (node (lf 61027123585039) (lf 6641602578033813061672) (lf 61027123585039) (lf 61027123585039)) (node (lf 8053768216) (lf 846775145632071692) (lf 8053768216) (lf 8053768216)) (node (lf 16980549813) (lf 9445624755439914237964) (lf 16980549813) (lf 16980549813))) (node (node (lf 101165338640520) (lf 131951865233436) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466519) (lf 9297969755648862617644) (lf 1466519) (lf 1466519)) (node (lf 1144037465621479582) (lf 1044925281490239524) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139104664527069) (lf 990869990729809934) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 855771350710796430) (lf 16644636792) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399665325) (lf 9298185932829023305780) (lf 103916399665325) (lf 103916399665325)) (node (lf 66527500754985) (lf 8190993954647226564616) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482770506747171700928) (lf 999895880608120864) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 128104984289447) (lf 963880281621315608) (lf 128104984289447) (lf 128104984289447)) (node (lf 127008023044231) (lf 8486511197877514797142) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135039063399366828) (lf 1062924286232985608) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 1638411) (lf 8191201142220318539824) (lf 1638411) (lf 1638411))))) (node (node (node (node (lf 1204359) (lf 1116999920173121560) (lf 1062946276465541168) (lf 1204359)) (node (lf 15772115117) (lf 9372062965723380514840) (lf 15772115117) (lf 15772115117)) (node (lf 5302181903) (lf 9372063007504822370404) (lf 5302181903) (lf 5302181903)) (node (lf 70926084153393) (lf 8117261023746805940236) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 207182076540174342) (lf 1080987068958376032) (lf 207182076540174342) (lf 207182076540174342)) (node (lf 62126769446953) (lf 8855274917277769089064) (lf 62126769446953) (lf 62126769446953)) (node (lf 1810525) (lf 98415820406798) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 8117261024846317568014) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 981886983952621714) (lf 138549740404776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622745) (lf 8486511174787770613804) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 1062958375723958342) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099733975230) (lf 1153006175592382490) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368227) (lf 131956831289446) (lf 1368227) (lf 1368227)) (node (lf 9298023808193998979228) (lf 9298185939426093072448) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 136904835899593) (lf 990866690986475528) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522871) (lf 1062970465587003424) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1543626759) (lf 1116999921246863400) (lf 1044938475025793084) (lf 1543626759)) (node (lf 59927477723173) (lf 6862999529118679597084) (lf 59927477723173) (lf 59927477723173)) (node (lf 8043744303020015894674) (lf 806234502379896840) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 6493992581253686394892) (lf 2056437) (lf 2056437))) (node (node (lf 945853788618670227) (lf 1135043458626453624) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1080969475564863656) (lf 963886879764824104) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103322218653) (lf 135800021057562) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816731) (lf 6493992582353198022670) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129505521677) (lf 13423198254) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325083) (lf 9297969756748374245422) (lf 12819325083) (lf 12819325083)) (node (lf 134705812644005) (lf 127555362209896) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889590849) (lf 8191201130125690634266) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125905424130181) (lf 8264843990133075312664) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325167) (lf 1144031966519083094) (lf 17114325167) (lf 17114325167)) (node (lf 16846266603) (lf 7305703361494888349704) (lf 16846266603) (lf 16846266603)) (node (lf 3482023) (lf 8191147092427720228900) (lf 3482023) (lf 3482023)))) (node (node (node (lf 21991843241990) (lf 1116999922052169780) (lf 999920070938050652) (lf 21991843241990)) (node (lf 130304007577765) (lf 9371954881531346681884) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568553951430) (lf 806222408020246540) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389599349) (lf 7305757406889440149516) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 126454038577176) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 9150666016837537234984) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 4649011904371608895518) (lf 135805256138784) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 141304224768237) (lf 7305757407988951777294) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 18144022454287) (lf 117660629778496) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311925) (lf 8264979113515059462196) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108608413863) (lf 8190984947447971807240) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358904001) (lf 792723697592205344) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15503515783) (lf 8264916047727113371672) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545776) (lf 1117010369560117334) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104396091627) (lf 9445624753240890982408) (lf 139104396091627) (lf 139104396091627)) (node (lf 3441023) (lf 9445723847825856102436) (lf 3441023) (lf 3441023)))) (node (node (node (lf 900812294652502150) (lf 123158725681248) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879702671) (lf 8412490009113151242280) (lf 11879702671) (lf 11879702671)) (node (lf 6241869907) (lf 990868890009886732) (lf 6241869907) (lf 6241869907)) (node (lf 9298276040562678857908) (lf 990868891218182156) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 101165338640520) (lf 105563719991326) (lf 101165338640520) (lf 101165338640520)) (node (lf 1368215) (lf 8412580083304722071596) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 1153057305299779620) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131228) (lf 9445732842930482954254) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581552427150) (lf 15034122336) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100906021021) (lf 9298023806540972556346) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642281) (lf 9445372551661757775880) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 1153018270220419104) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289445) (lf 963886878691082264) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486466154191170060422) (lf 8855473100950141190230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438291503) (lf 639588115048153100) (lf 69826438291503) (lf 69826438291503)) (node (lf 15033171979) (lf 9445579739234849751088) (lf 15033171979) (lf 15033171979))))) (node (node (node (node (lf 1597587) (lf 1035935127148740636) (lf 891816087694917692) (lf 1597587)) (node (lf 128654538801314) (lf 7084306414808068325404) (lf 128654538801314) (lf 128654538801314)) (node (lf 16175079625) (lf 9298276037806919712880) (lf 16175079625) (lf 16175079625)) (node (lf 16175177961) (lf 693631315811188748) (lf 16175177961) (lf 16175177961))) (node (node (lf 2877899257575230226438) (lf 1035953271707844708) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 504438345926295592) (lf 8412580081105698816040) (lf 504438345926295592) (lf 504438345926295592)) (node (lf 52782799994908) (lf 806241099852414990) (lf 52782799994908) (lf 52782799994908)) (node (lf 1153058410315284664) (lf 693632415322816526) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537319477275) (lf 14228488236) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711688377) (lf 9298185928430976794668) (lf 16711688377) (lf 16711688377)) (node (lf 8634112179769926238370) (lf 1153057307581481030) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841401) (lf 8560027925209495666714) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 29140078370853) (lf 138554572243056) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 9298239982621621616704) (lf 8523358271) (lf 8523358271)) (node (lf 136905372803241) (lf 74774172925960) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375425) (lf 1062971565098647584) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 1026927928967725100) (lf 1153024867290693692) (lf 4765048839)) (node (lf 11879686309) (lf 9298023790048298139676) (lf 11879686309) (lf 11879686309)) (node (lf 16376307922) (lf 1112511162878771208) (lf 16376307922) (lf 16376307922)) (node (lf 2056439) (lf 8191093036038052151308) (lf 2056439) (lf 2056439))) (node (node (lf 1879244818) (lf 86871619387416) (lf 1879244818) (lf 1879244818)) (node (lf 1532083) (lf 8412724196293774934056) (lf 1532083) (lf 1532083)) (node (lf 1135030266232520860) (lf 98417296834592) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9372081034554964132026) (lf 8191093037137563779086) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6241624093) (lf 126455514972206) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026805) (lf 8486367060699206123566) (lf 35738222026805) (lf 35738222026805)) (node (lf 1062977070778040484) (lf 135805524623468) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926621089889) (lf 8191246166121964421146) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 8412490009117514285188) (lf 6862945483724127797272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567473) (lf 1080989268317175908) (lf 70922862567473) (lf 70922862567473)) (node (lf 1941613) (lf 8707655911099364409352) (lf 1941613) (lf 1941613)) (node (lf 3375481) (lf 9445525689442251440164) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2684551177) (lf 1116999922454822970) (lf 1153042459476738140) (lf 2684551177)) (node (lf 103915460010125) (lf 9298275991627431346204) (lf 103915460010125) (lf 103915460010125)) (node (lf 9076798001593970114710) (lf 1112473779751305228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 8707709956493916209164) (lf 8389566517) (lf 8389566517))) (node (node (lf 7895918115861830975622) (lf 139648178307096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123072213014) (lf 9372080988917983051816) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862871) (lf 16576790560) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180221) (lf 846754802653691918) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52228882915343) (lf 131954281152576) (lf 52228882915343) (lf 52228882915343)) (node (lf 33538661785629) (lf 9150449850652492824628) (lf 33538661785629) (lf 33538661785629)) (node (lf 1108013067185733798) (lf 9445363544462503018504) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 141304224751809) (lf 999889283538255904) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 57728185999397) (lf 954862087250018328) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620096901296) (lf 1035953272848695396) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 139104396091621) (lf 990866692194926600) (lf 139104396091621) (lf 139104396091621)) (node (lf 13087506460) (lf 9445732855025110859812) (lf 13087506460) (lf 13087506460)))) (node (node (node (lf 221195) (lf 139651400097918) (lf 221195) (lf 221195)) (node (lf 12819226767) (lf 9371720700947792756776) (lf 12819226767) (lf 12819226767)) (node (lf 6376087579) (lf 999876089398845452) (lf 6376087579) (lf 6376087579)) (node (lf 974935) (lf 999876090472939532) (lf 974935) (lf 974935))) (node (node (lf 3320549056651515281418) (lf 94569274638376) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 1515577) (lf 9371810775139363586092) (lf 1515577) (lf 1515577)) (node (lf 70925010329633) (lf 999897535378866224) (lf 70925010329633) (lf 70925010329633)) (node (lf 9335178535360133824700) (lf 1062927584767868942) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 35736342732825) (lf 17047388286) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557073053) (lf 116561655889984) (lf 106115557073053) (lf 106115557073053)) (node (lf 540493534982864936) (lf 6936669400828223897608) (lf 540493534982864936) (lf 540493534982864936)) (node (lf 3424553) (lf 1044938474622779424) (lf 3424553) (lf 3424553))) (node (node (lf 128105521225897) (lf 1117009266021957656) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595147913) (lf 9298185957018279116896) (lf 128106595147913) (lf 128106595147913)) (node (lf 4649083970763082022958) (lf 7305550241306580729868) (lf 4649083970763082022958) (lf 4649083970763082022958)) (node (lf 16107044875) (lf 8707755012281399296048) (lf 16107044875) (lf 16107044875)))))) (node (node (node (node (node (lf 286727) (lf 878287699444989976) (lf 990888682427482160) (lf 286727)) (node (lf 8560081976655523119240) (lf 9150593950447406153752) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 58280156708874) (lf 9372063005305799114848) (lf 58280156708874) (lf 58280156708874)) (node (lf 62129856946225) (lf 639588120282644492) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95118293049477) (lf 136353670520952) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695688749) (lf 9297942731852075089960) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832853147) (lf 1044933529236733964) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 1062926485256241164) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 13423149096) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543145) (lf 963886880033259564) (lf 4362543145) (lf 4362543145)) (node (lf 15101321437) (lf 98418102747184) (lf 15101321437) (lf 15101321437)) (node (lf 70927023726655) (lf 846761396367786010) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 432363708182921240) (lf 136354475212896) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 139100905971869) (lf 1026937276158738496) (lf 139100905971869) (lf 139100905971869)) (node (lf 132506789404873) (lf 8707556831907562078216) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375413) (lf 999907975236206624) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 1116999920575774750) (lf 990895279497248828) (lf 11074117765)) (node (lf 33538393350181) (lf 9150341751067296202780) (lf 33538393350181) (lf 33538393350181)) (node (lf 16107962568) (lf 630578722608611336) (lf 16107962568) (lf 16107962568)) (node (lf 17248952553) (lf 891789696731185164) (lf 17248952553) (lf 17248952553))) (node (node (lf 11678236815) (lf 1080990367493259366) (lf 11678236815) (lf 11678236815)) (node (lf 132504104607919) (lf 9371810772940340330536) (lf 132504104607919) (lf 132504104607919)) (node (lf 139103322218715) (lf 990890333842407438) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 891790796242812942) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025421) (lf 131952938975276) (lf 33537051025421) (lf 33537051025421)) (node (lf 1531963) (lf 9372026947921477763116) (lf 1531963) (lf 1531963)) (node (lf 7315693605) (lf 1153057309057876060) (lf 7315693605) (lf 7315693605)) (node (lf 70927023808609) (lf 8117360110635189665818) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 450388552992489509) (lf 5829873772398985314328) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 12953575599) (lf 117661972889686) (lf 12953575599) (lf 12953575599)) (node (lf 9150634525732254580904) (lf 8117306057544056471560) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490139) (lf 1153049056546455584) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10134610055) (lf 1116999921649516590) (lf 9445732873716808532038) (lf 10134610055)) (node (lf 11611185293) (lf 1035944472997576732) (lf 11611185293) (lf 11611185293)) (node (lf 5839151175) (lf 1062924286836965384) (lf 5839151175) (lf 5839151175)) (node (lf 2056403) (lf 7305703363693911605260) (lf 2056403) (lf 2056403))) (node (node (lf 2080579607) (lf 102264782405656) (lf 2080579607) (lf 2080579607)) (node (lf 4094074917) (lf 8486529186987256873000) (lf 4094074917) (lf 4094074917)) (node (lf 69825498701911) (lf 135801497583648) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889361469) (lf 6936768483318561112078) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719730829) (lf 14228553780) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064504349) (lf 1035937877135769646) (lf 33539064504349) (lf 33539064504349)) (node (lf 61029942616163) (lf 5682227753418909384712) (lf 61029942616163) (lf 61029942616163)) (node (lf 141304359002361) (lf 8560289133987883630618) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6912548903) (lf 8412471985918548705304) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288241696) (lf 1144040762612105318) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68726792429613) (lf 8191201120230085984264) (lf 68726792429613) (lf 68726792429613)) (node (lf 3539321) (lf 8117459195324550135844) (lf 3539321) (lf 3539321)))) (node (node (node (lf 110511187370117) (lf 1035935129564659776) (lf 1153043558988365918) (lf 110511187370117)) (node (lf 1433647) (lf 963880282023968798) (lf 1433647) (lf 1433647)) (node (lf 8053850198) (lf 806234502648332300) (lf 8053850198) (lf 8053850198)) (node (lf 16712114357) (lf 8560181039900245147660) (lf 16712114357) (lf 16712114357))) (node (node (lf 204809) (lf 14228357148) (lf 204809) (lf 204809)) (node (lf 2023609) (lf 900818893063749676) (lf 2023609) (lf 2023609)) (node (lf 140202699579551) (lf 891811143516471332) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653533) (lf 8191345238716696985614) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122608365592731) (lf 15302459492) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187757) (lf 8412724202890844700724) (lf 106115557187757) (lf 106115557187757)) (node (lf 57731273498665) (lf 6936615357632695353352) (lf 57731273498665) (lf 57731273498665)) (node (lf 141303956119745) (lf 846773490995822624) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 97318121824421) (lf 8265006119719660945432) (lf 97318121824421) (lf 97318121824421)) (node (lf 56080865017927) (lf 1117019165653139558) (lf 56080865017927) (lf 56080865017927)) (node (lf 1080994218402152620) (lf 8707908112678497615880) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 13087703092) (lf 9445795905419894161444) (lf 13087703092) (lf 13087703092))))) (node (node (node (node (lf 1204357) (lf 963877532842246168) (lf 8707908134668730171440) (lf 1204357)) (node (lf 11745468579) (lf 8855473066865280729112) (lf 11745468579) (lf 11745468579)) (node (lf 15705260226) (lf 9150666049822886068324) (lf 15705260226) (lf 15705260226)) (node (lf 70926084186217) (lf 6493947545257412608012) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 94568470126724) (lf 1117010368419266646) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737416605737) (lf 9297969753449839362088) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569883) (lf 98415686828044) (lf 14698569883) (lf 14698569883)) (node (lf 113643749955258445950943288) (lf 6051225688587089690638) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 981871590655615122) (lf 126455112319016) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639513) (lf 1144030865128407084) (lf 8120639513) (lf 8120639513)) (node (lf 140752589668572) (lf 103366106398780) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358756543) (lf 1044919782924877850) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1335331) (lf 131956697071716) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697948) (lf 9150593972437638709312) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136905372803301) (lf 792708304429383688) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359031) (lf 1153030364848504864) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 1026927928699289640) (lf 999902478752006204) (lf 1543577607)) (node (lf 59927477755949) (lf 954857689471877148) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698602707) (lf 98415417753608) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011597586608) (lf 1062926485121400844) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 221203) (lf 1117024662070427760) (lf 221203) (lf 221203)) (node (lf 1080961229026328744) (lf 1080973873006903336) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 139103053766813) (lf 98415821045774) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 1062927584633028622) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093911069) (lf 98967723868206) (lf 4093911069) (lf 4093911069)) (node (lf 12685107355) (lf 6862999539014284247086) (lf 12685107355) (lf 12685107355)) (node (lf 130307497681061) (lf 1153043562411065438) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023611969) (lf 792718204194914330) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 95119098552453) (lf 900805697581842456) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325087) (lf 1026938376207237206) (lf 12819325087) (lf 12819325087)) (node (lf 7449976939) (lf 738665113061720072) (lf 7449976939) (lf 7449976939)) (node (lf 3424615) (lf 6936768495413189017636) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13356032135) (lf 1026927929504596020) (lf 9445795924111591833670) (lf 13356032135)) (node (lf 15906218125) (lf 8486511165991677591580) (lf 15906218125) (lf 15906218125)) (node (lf 122609976631495) (lf 1153019920025387016) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 8707655913298387664908) (lf 1728691) (lf 1728691))) (node (node (lf 10268893319) (lf 117657945423896) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025317) (lf 8855473075661373751336) (lf 134702591025317) (lf 134702591025317)) (node (lf 4649011904371877396558) (lf 135804450734112) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 114852675792889672658419772) (lf 8560081961807954444302) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990895282651873420) (lf 138550948364346) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570860061) (lf 9298194936729743179822) (lf 68723570860061) (lf 68723570860061)) (node (lf 61029808136231) (lf 6936606350433440595976) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304358969569) (lf 8707908122574102265882) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 15503515811) (lf 9371702677753190219800) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728433) (lf 1008923978503028822) (lf 141300197728433) (lf 141300197728433)) (node (lf 558506284292014124) (lf 9445579717244617195528) (lf 558506284292014124) (lf 558506284292014124)) (node (lf 3539325) (lf 8191345250811324891172) (lf 3539325) (lf 3539325)))) (node (node (node (lf 900803497552822404) (lf 1144021520621748288) (lf 1153051255569760364) (lf 900803497552822404)) (node (lf 11142112670088899641358) (lf 7084324435803647606824) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8053850136) (lf 1112492471449255948) (lf 8053850136) (lf 8053850136)) (node (lf 16443547861) (lf 8191345237617185357836) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268885128) (lf 136349911810076) (lf 10268885128) (lf 10268885128)) (node (lf 1564839) (lf 7084387488397454164012) (lf 1564839) (lf 1564839)) (node (lf 1144036915530088606) (lf 1062947929356861476) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139104664527037) (lf 9445723835731228196878) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999886538786652302) (lf 16913072252) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 103916399665309) (lf 9371972909123995729972) (lf 103916399665309) (lf 103916399665309)) (node (lf 66528037642341) (lf 8559928836122088685576) (lf 66528037642341) (lf 66528037642341)) (node (lf 9482770506747171569856) (lf 1044931877552914464) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 128104447402121) (lf 1026930676404617240) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035945575462789314) (lf 8855446079352376918102) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 69826572574823) (lf 9445795890026731372552) (lf 69826572574823) (lf 69826572574823)) (node (lf 1638595) (lf 8560136023695180660784) (lf 1638595) (lf 1638595))))) (node (node (node (node (lf 1335431) (lf 878300893853155356) (lf 9445795912016963928112) (lf 1335431)) (node (lf 15772016803) (lf 9372080980121890029592) (lf 15772016803) (lf 15772016803)) (node (lf 7449862223) (lf 9372081021903331885156) (lf 7449862223) (lf 7449862223)) (node (lf 13577380161132323209264) (lf 8191048000041778364428) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 351297264616030214) (lf 1117015865977405536) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 4132358929828213522472) (lf 9297996775047603634216) (lf 4132358929828213522472) (lf 4132358929828213522472)) (node (lf 68725987057755) (lf 135799215751182) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185273) (lf 8191048001141289992206) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 139649252048936) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 8855446056262632734764) (lf 16711622837) (lf 16711622837)) (node (lf 15772459235) (lf 108863664537670) (lf 15772459235) (lf 15772459235)) (node (lf 1153061708849987774) (lf 6493992588950267789338) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1859747) (lf 136354877866086) (lf 1859747) (lf 1859747)) (node (lf 4362592315) (lf 9150620994035402981440) (lf 4362592315) (lf 4362592315)) (node (lf 136904835899561) (lf 999873890375434248) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359035) (lf 120953661784096) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 1135014319756378152) (lf 9445777904215524180028) (lf 2617368583)) (node (lf 59926403915789) (lf 7084360458003596869660) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184283858) (lf 806241099449761800) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007267) (lf 6936714439023520940044) (lf 2007267) (lf 2007267))) (node (node (lf 1946361875) (lf 1144050657881211000) (lf 1946361875) (lf 1946361875)) (node (lf 434227) (lf 1008922876038610984) (lf 434227) (lf 434227)) (node (lf 139103053717661) (lf 806234503587856410) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816699) (lf 6936714440123032567822) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384602653) (lf 14228504622) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845856923) (lf 7084387489496965791790) (lf 16845856923) (lf 16845856923)) (node (lf 134706081079461) (lf 1153049059969204328) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889525345) (lf 8707709964190497603610) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 125906229502117) (lf 9150287705672744402968) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 1080987069293920352) (lf 17114325151) (lf 17114325151)) (node (lf 1941739) (lf 8117360100739585015816) (lf 1941739) (lf 1941739)) (node (lf 3391859) (lf 8560081973902582349860) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1610686470) (lf 1144021519816441908) (lf 8707908158857985982556) (lf 1610686470)) (node (lf 103915728511117) (lf 8855473069064303984668) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108007568553951382) (lf 639588120886624268) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131109) (lf 8117414146134136815628) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546503) (lf 131951596797976) (lf 10671546503) (lf 10671546503)) (node (lf 1098981675520925874) (lf 9298239969427482083368) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123710025195735) (lf 129754385448992) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224768221) (lf 8117414147233648443406) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52229017165851) (lf 123158187999296) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221912093) (lf 9297996781644673400884) (lf 35738221912093) (lf 35738221912093)) (node (lf 1108013067185963206) (lf 8559919828922833928200) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 141304358772929) (lf 846766893925957664) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1384489) (lf 8412490000317058220056) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 1026943874570682464) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507057873069) (lf 8191345235418162102280) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473791) (lf 8560289139485441769508) (lf 3473791) (lf 3473791)))) (node (node (node (lf 900812294652502148) (lf 131954818703472) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318524477583) (lf 8855211866882985787432) (lf 97318524477583) (lf 97318524477583)) (node (lf 8255152219) (lf 990890333708189708) (lf 8255152219) (lf 8255152219)) (node (lf 991351) (lf 9445723834631716569100) (lf 991351) (lf 991351))) (node (node (lf 12349284488) (lf 13423067166) (lf 12349284488) (lf 12349284488)) (node (lf 2023591) (lf 8855301941074556616748) (lf 2023591) (lf 2023591)) (node (lf 53332690051105) (lf 846775148047990832) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513900345131196) (lf 8707908115977032499214) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 35736342749213) (lf 15302557796) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138605) (lf 9371810782835944980538) (lf 106115557138605) (lf 106115557138605)) (node (lf 540493534982881380) (lf 693629111553441800) (lf 540493534982881380) (lf 540493534982881380)) (node (lf 3383707) (lf 891816085010481184) (lf 3383707) (lf 3383707))) (node (node (lf 101716168319113) (lf 1008922874964869144) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575395639430) (lf 9372026971011221946454) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 4649083970763082219598) (lf 6051171644292049518604) (lf 4649083970763082219598) (lf 4649083970763082219598)) (node (lf 15033983072) (lf 8117459201921619902512) (lf 15033983072) (lf 15033983072))))) (node (node (node (node (lf 1597603) (lf 1080971123422527516) (lf 9445624781828193304636) (lf 1597603)) (node (lf 128655344124076) (lf 954855490448588828) (lf 128655344124076) (lf 128655344124076)) (node (lf 16107962568) (lf 9372063014101892137072) (lf 16107962568) (lf 16107962568)) (node (lf 132507057856689) (lf 9445426597056309575692) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 96217938911367) (lf 1080989267981631588) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524526761) (lf 8486367057400671240232) (lf 97318524526761) (lf 97318524526761)) (node (lf 558499136593936412) (lf 1112485874513608718) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 1121531563521933496) (lf 9445426598155821203470) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129505521691) (lf 117659287601196) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 9371972904725949218860) (lf 12416524441) (lf 12416524441)) (node (lf 1876069) (lf 1044956071842349148) (lf 1876069) (lf 1876069)) (node (lf 70927023841393) (lf 8707601877799440515098) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 55528357437477) (lf 139654083887216) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 9372026958916594040896) (lf 8523341883) (lf 8523341883)) (node (lf 132506789159081) (lf 1152996279987732488) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408193) (lf 122053173428256) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 1080971124496269356) (lf 8560280150977884684358) (lf 9597689991)) (node (lf 12685025453) (lf 9371810766343270563868) (lf 12685025453) (lf 12685025453)) (node (lf 134155184283858) (lf 1044933528968298504) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023651) (lf 8560027917512914272268) (lf 2023651) (lf 2023651))) (node (node (lf 3489857554) (lf 92369177608216) (lf 3489857554) (lf 3489857554)) (node (lf 1466531) (lf 8855446054063609479208) (lf 1466531) (lf 1466531)) (node (lf 1135028616763703452) (lf 135800692178976) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2072701) (lf 8560027918612425900046) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 136351119769646) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026797) (lf 9298023799943902789678) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099005867797004452) (lf 1153051258992459884) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926621089857) (lf 9445624763136495632410) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 8412526037914533249156) (lf 7084306412609045069848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567457) (lf 1117018065336205412) (lf 70922862567457) (lf 70922862567457)) (node (lf 68726792478765) (lf 792708308590264328) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408249) (lf 8117414159328276348964) (lf 3408249) (lf 3408249)))) (node (node (node (lf 92919001325703) (lf 1144021520219095098) (lf 8707908159957497610334) (lf 92919001325703)) (node (lf 130304812884133) (lf 9372062967922403770396) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120967255) (lf 76969236758540) (lf 8120967255) (lf 8120967255)) (node (lf 7852564533) (lf 846753703142064140) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 86871887822876) (lf 1253401) (lf 1253401)) (node (lf 1515699) (lf 900815594528817196) (lf 1515699) (lf 1515699)) (node (lf 123710025162911) (lf 140749501890592) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067049149) (lf 9445579720543152078862) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86441664369572614550798358) (lf 136352327729216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570810925) (lf 9298023803242437673012) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108012517094375590) (lf 5682236760618164142088) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304224686305) (lf 1044925280483049504) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 57727112224777) (lf 8855247886883911794712) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 1080989269122482276) (lf 1630403) (lf 1630403)) (node (lf 132507057823917) (lf 9445723832432693313544) (lf 132507057823917) (lf 132507057823917)) (node (lf 13087522846) (lf 8707908128071660404772) (lf 13087522846) (lf 13087522846)))) (node (node (node (lf 1155085) (lf 117661972848726) (lf 1155085) (lf 1155085)) (node (lf 855780697969049742) (lf 6641611585233067819048) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 104576584825608357357961242) (lf 999897532962947084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2040055) (lf 9445732841830971326476) (lf 2040055) (lf 2040055))) (node (node (lf 3320675157441081655306) (lf 95668786282536) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 4362543157) (lf 116561655726124) (lf 4362543157) (lf 4362543157)) (node (lf 8657838173) (lf 1044931877552939056) (lf 8657838173) (lf 8657838173)) (node (lf 9445872510601273245884) (lf 9445795893325266255886) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 53328528777241) (lf 131955757547606) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472877) (lf 1008916280579457088) (lf 139101174472877) (lf 139101174472877)) (node (lf 132506789404901) (lf 7305604282303086018568) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457321) (lf 1062952873400696864) (lf 3457321) (lf 3457321))) (node (node (lf 128104984289417) (lf 1135023664531472408) (lf 128104984289417) (lf 128104984289417)) (node (lf 15638012041) (lf 9150621011627589025888) (lf 15638012041) (lf 15638012041)) (node (lf 4649083970762813587502) (lf 8117206980551277395980) (lf 4649083970762813587502) (lf 4649083970762813587502)) (node (lf 16107724912) (lf 9445624775231123537968) (lf 16107724912) (lf 16107724912)))))) (node (node (node (node (node (lf 286739) (lf 878307490654584856) (lf 9445723854422925869104) (lf 286739)) (node (lf 8560118005452542083208) (lf 9371954879332323426328) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1794243) (lf 9372081019704308629600) (lf 1794243) (lf 1794243)) (node (lf 70926084202601) (lf 9445372553860781031436) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10470137988) (lf 138552693776508) (lf 10470137988) (lf 10470137988)) (node (lf 35737416622121) (lf 6862999535715749363752) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070931) (lf 1044912087350706188) (lf 14967070931) (lf 14967070931)) (node (lf 8121131113) (lf 9445795892225754628108) (lf 8121131113) (lf 8121131113))) (node (node (lf 102815008776339) (lf 14228455464) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543129) (lf 1008922876307046444) (lf 4362543129) (lf 4362543129)) (node (lf 141302345490653) (lf 891816092325429308) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634747966) (lf 891797393312579610) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3542063110672340975640) (lf 138553498501216) (lf 3542063110672340975640) (lf 3542063110672340975640)) (node (lf 139100905906333) (lf 9371909865326282195008) (lf 139100905906333) (lf 139100905906333)) (node (lf 132506789404841) (lf 693629116787933192) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391797) (lf 1044943972181000224) (lf 3391797) (lf 3391797)))) (node (node (node (lf 90169349832837) (lf 878296496611885096) (lf 9445723861019995635772) (lf 90169349832837)) (node (lf 26941055082509) (lf 6641602571436743295004) (lf 26941055082509) (lf 26941055082509)) (node (lf 49483795292178) (lf 1112466082901360648) (lf 49483795292178) (lf 49483795292178)) (node (lf 141303419314353) (lf 990868890009731084) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 95668115988614) (lf 1117019164512288870) (lf 95668115988614) (lf 95668115988614)) (node (lf 132503030833321) (lf 116561655693352) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709890977949) (lf 1112510063769780238) (lf 123709890977949) (lf 123709890977949)) (node (lf 8523833403) (lf 990869989521358862) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129237069837) (lf 136350985551916) (lf 51129237069837) (lf 51129237069837)) (node (lf 11584834534455804051482) (lf 9298276000423524368428) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 107598678076773038304280612) (lf 1112518865231642718) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023808577) (lf 8191147086930162090010) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 95119098552483) (lf 6420169582758764707864) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575583) (lf 123159531028576) (lf 12953575583) (lf 12953575583)) (node (lf 9150666052579047833768) (lf 8191093033839028895752) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3514795) (lf 129749754937376) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 1135014320159031342) (lf 8707908146763358076998) (lf 11208351879)) (node (lf 15906218149) (lf 1117009266290393116) (lf 15906218149) (lf 15906218149)) (node (lf 6376054855) (lf 1112518859460280328) (lf 6376054855) (lf 6376054855)) (node (lf 2056371) (lf 8117360102938608271372) (lf 2056371) (lf 2056371))) (node (node (lf 5838725143) (lf 105563317338136) (lf 5838725143) (lf 5838725143)) (node (lf 7852171301) (lf 8855464068462118993960) (lf 7852171301) (lf 7852171301)) (node (lf 69825498701855) (lf 103366105989152) (lf 69825498701855) (lf 69825498701855)) (node (lf 68727329366077) (lf 7305703364793423233038) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103364630364300) (lf 138550545711156) (lf 103364630364300) (lf 103364630364300)) (node (lf 68723570860085) (lf 1080973873409556526) (lf 68723570860085) (lf 68723570860085)) (node (lf 61029942616135) (lf 630578716770140168) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002353) (lf 8707863086577828479002) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6912598055) (lf 8486258962213521129496) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744817) (lf 1117024662405972080) (lf 141300197744817) (lf 141300197744817)) (node (lf 558507933760831588) (lf 8560136001704948105224) (lf 558507933760831588) (lf 558507933760831588)) (node (lf 3375485) (lf 8560181053094384680996) (lf 3375485) (lf 3375485)))) (node (node (node (lf 110512261111941) (lf 1080971125838446656) (lf 1062977062791118952) (lf 110512261111941)) (node (lf 61026184060943) (lf 1008916278297755678) (lf 61026184060943) (lf 61026184060943)) (node (lf 6443155480) (lf 806241099718197260) (lf 6443155480) (lf 6443155480)) (node (lf 16980549861) (lf 8707754992490189996044) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797321) (lf 123155772080156) (lf 2214797321) (lf 2214797321)) (node (lf 1564851) (lf 8412526040109193527340) (lf 1564851) (lf 1564851)) (node (lf 1144037465621479638) (lf 990890335318802468) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224653501) (lf 8560280120191559106574) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122606218043535) (lf 15436677222) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187741) (lf 9298167918430513791028) (lf 106115557187741) (lf 106115557187741)) (node (lf 66528037642343) (lf 7305550239107557474312) (lf 66528037642343) (lf 66528037642343)) (node (lf 141303419248833) (lf 891809487940616224) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 92919941079177) (lf 9371810764144247308312) (lf 92919941079177) (lf 92919941079177)) (node (lf 47284235067398) (lf 1117024663211278448) (lf 47284235067398) (lf 47284235067398)) (node (lf 1135039063399415980) (lf 1044909887723470856) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 13087752250) (lf 7305757426680649449520) (lf 13087752250) (lf 13087752250))))) (node (node (node (node (lf 1335429) (lf 1008913529116033048) (lf 1044931877956026416) (lf 1335429)) (node (lf 12550791341) (lf 9150666008041444212760) (lf 12550791341) (lf 12550791341)) (node (lf 6375989319) (lf 9372026978707803340900) (lf 6375989319) (lf 6375989319)) (node (lf 62129722695729) (lf 6936669403027247153164) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 1026943873429831776) (lf 1171471) (lf 1171471)) (node (lf 62125695672361) (lf 7084387486198430908456) (lf 62125695672361) (lf 62125695672361)) (node (lf 16846119067) (lf 1153019920293822476) (lf 16846119067) (lf 16846119067)) (node (lf 141303956283625) (lf 6493947546356924235790) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 981886983952629915) (lf 131952670539816) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526453) (lf 8412679162496524402732) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 1112510067527876678) (lf 6913040483) (lf 6913040483)) (node (lf 1153061709118619870) (lf 1062934181702795290) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 11208532131) (lf 136354743648356) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401632412) (lf 9298167925027583557696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 132506789388489) (lf 846751500763136008) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408183) (lf 999920069864292384) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617319431) (lf 1035935127954047016) (lf 9445732868219250393148) (lf 2617319431)) (node (lf 59926672416781) (lf 8855211860285916020764) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 74774776905736) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 76973196181516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 1135039060579942512) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564880044) (lf 1117002670025932840) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103322218709) (lf 1153019920428040206) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 78072707809294) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241394717) (lf 102266258800686) (lf 6241394717) (lf 6241394717)) (node (lf 16845873339) (lf 7084360467899201519662) (lf 16845873339) (lf 16845873339)) (node (lf 134706081112293) (lf 1153057309192093790) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590897) (lf 9445525683944693301274) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 125905692598437) (lf 954848893110288408) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 1035945575461994582) (lf 17114325179) (lf 17114325179)) (node (lf 8255299691) (lf 9445471630853560107016) (lf 8255299691) (lf 8255299691)) (node (lf 3441009) (lf 7305703376888051138596) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7305658333200028598407) (lf 1035935128759353396) (lf 1153030364848832582) (lf 7305658333200028598407)) (node (lf 103915728511141) (lf 9150593952646429409308) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609976631447) (lf 1153057303420731400) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 792710507613519884) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429659287) (lf 123155503644696) (lf 14429659287) (lf 14429659287)) (node (lf 134702859460773) (lf 9150620980841263448104) (lf 134702859460773) (lf 134702859460773)) (node (lf 3542202753600629358622) (lf 135804584968224) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 114852675792889672658288700) (lf 8707655914397899292686) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120958896808076) (lf 13423345728) (lf 120958896808076) (lf 120958896808076)) (node (lf 35738221977645) (lf 9298276001523035996206) (lf 35738221977645) (lf 35738221977645)) (node (lf 108203214782563847118798886) (lf 7305541231908302716936) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969537) (lf 1044919783328120858) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11745419399) (lf 900814493674995736) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695665) (lf 1026938377012543574) (lf 141300197695665) (lf 141300197695665)) (node (lf 558507933760782380) (lf 8117459179931387346952) (lf 558507933760782380) (lf 558507933760782380)) (node (lf 3359103) (lf 8560280132286187012132) (lf 3359103) (lf 3359103)))) (node (node (node (lf 900812293645844612) (lf 14228717579) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11879702695) (lf 900814494748737576) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 891811141905858572) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 8560280119092047478796) (lf 16443547829) (lf 16443547829))) (node (node (lf 12349284502) (lf 138548935098396) (lf 12349284502) (lf 12349284502)) (node (lf 1564823) (lf 9297996777246626889772) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 98417297440804) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 8707863079980758712334) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 999903581552459926) (lf 17047289982) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100906021045) (lf 8265006138411358617658) (lf 139100906021045) (lf 139100906021045)) (node (lf 62129454227497) (lf 8707502788712033533960) (lf 62129454227497) (lf 62129454227497)) (node (lf 9482770504547611443392) (lf 1062946276330831904) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 101716705222821) (lf 1080973871933161496) (lf 101716705222821) (lf 101716705222821)) (node (lf 963880284776317062) (lf 9371954913417183887446) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129856897071) (lf 1152996279988371464) (lf 62129856897071) (lf 62129856897071)) (node (lf 1736899) (lf 8707709976285125509168) (lf 1736899) (lf 1736899))))) (node (node (node (node (lf 1597575) (lf 1008913529384468508) (lf 8191246184813662093372) (lf 1597575)) (node (lf 15772115119) (lf 6641584557038233780252) (lf 15772115119) (lf 15772115119)) (node (lf 6375989263) (lf 9150666050922397696102) (lf 6375989263) (lf 6375989263)) (node (lf 13577380161132188991536) (lf 8559982881516640485388) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 351306060709052422) (lf 1135030264486920288) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 504430099387744296) (lf 900825489865179176) (lf 504430099387744296) (lf 504430099387744296)) (node (lf 68725718605853) (lf 806234502782550030) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284712) (lf 8559982882616152113166) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214830107) (lf 105564659515436) (lf 2214830107) (lf 2214830107)) (node (lf 12953526441) (lf 8486529189186280128556) (lf 12953526441) (lf 12953526441)) (node (lf 15772475619) (lf 135802974486598) (lf 15772475619) (lf 15772475619)) (node (lf 1148555360443547838) (lf 8117306067439661121562) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 9371981922920320254016) (lf 4362592303) (lf 4362592303)) (node (lf 128108474212521) (lf 1044909887320227848) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391803) (lf 1153042459476590624) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 1144021519011135528) (lf 1062952873535307836) (lf 4764852231)) (node (lf 59927477723149) (lf 7084387479601361141788) (lf 59927477723149) (lf 59927477723149)) (node (lf 14765695186) (lf 846775145363636232) (lf 14765695186) (lf 14765695186)) (node (lf 2007251) (lf 7305649320498383061004) (lf 2007251) (lf 2007251))) (node (node (lf 3557007385) (lf 1144052856904466556) (lf 3557007385) (lf 3557007385)) (node (lf 483379) (lf 1026937274548125736) (lf 483379) (lf 483379)) (node (lf 1135030266232520916) (lf 806241100657721370) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250171) (lf 7305649321597894688782) (lf 16846250171) (lf 16846250171))) (node (node (lf 4093878285) (lf 123156980039726) (lf 4093878285) (lf 4093878285)) (node (lf 9224227824150620029082) (lf 9150422825756193669166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099008067021611234) (lf 1153057309863182440) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889525313) (lf 846761399723458586) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6641602578041397330052) (lf 900806797093486616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 1117015866312949856) (lf 1581121) (lf 1581121)) (node (lf 1925347) (lf 8191147077034557440008) (lf 1925347) (lf 1925347)) (node (lf 3506547) (lf 8707655926492527198244) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2684428294) (lf 878307492936286266) (lf 1044956067211837532) (lf 2684428294)) (node (lf 130304812916909) (lf 9150620974244193681436) (lf 130304812916909) (lf 130304812916909)) (node (lf 1108003719927611542) (lf 1112467182681440268) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131061) (lf 8191201122429109239820) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429708439) (lf 136349643374616) (lf 14429708439) (lf 14429708439)) (node (lf 1098979476296319140) (lf 9372026945722454507560) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862875) (lf 135805524607008) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768189) (lf 8560136005003482988558) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 34636831121423) (lf 125357211287616) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311917) (lf 8265006135112823734324) (lf 68723839311917) (lf 68723839311917)) (node (lf 1108013067185963174) (lf 8707493781512778776584) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 141304224751857) (lf 891802890870751264) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 26940786647049) (lf 900815593186639896) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620231151792) (lf 1035951073825439840) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 139104127639781) (lf 8560280116893024223240) (lf 139104127639781) (lf 139104127639781)) (node (lf 3539327) (lf 8707863092075386617892) (lf 3539327) (lf 3539327)))) (node (node (node (lf 106507) (lf 136352865214584) (lf 106507) (lf 106507)) (node (lf 105015240155279) (lf 9150359772062875484200) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241869851) (lf 990868891822161932) (lf 6241869851) (lf 6241869851)) (node (lf 1040503) (lf 8560289126291302236172) (lf 1040503) (lf 1040503))) (node (node (lf 1269787) (lf 123155906297886) (lf 1269787) (lf 1269787)) (node (lf 2023575) (lf 9150449846254446313516) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 891811144321777712) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513900345000124) (lf 1044913186258354190) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 53328528793629) (lf 16107864176) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557138589) (lf 9298167921729048674362) (lf 106115557138589) (lf 106115557138589)) (node (lf 504460889471877160) (lf 6051225685288554807304) (lf 504460889471877160) (lf 504460889471877160)) (node (lf 3440927) (lf 990895278289027104) (lf 3440927) (lf 3440927))) (node (node (lf 128105521160357) (lf 1026937273474383896) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638012103) (lf 8855464099248444571744) (lf 15638012103) (lf 15638012103)) (node (lf 4649083970763082219566) (lf 6493893502061884063756) (lf 4649083970763082219566) (lf 4649083970763082219566)) (node (lf 15302418532) (lf 8191246178216592326704) (lf 15302418532) (lf 15302418532))))) (node (node (node (node (lf 873787397950718084) (lf 1116999920441557020) (lf 8191345264005464424508) (lf 873787397950718084)) (node (lf 128655344107682) (lf 8264898035527627112476) (lf 128655344107682) (lf 128655344107682)) (node (lf 1835208) (lf 9372081028500401651824) (lf 1835208) (lf 1835208)) (node (lf 17248952557) (lf 738667307118886924) (lf 17248952557) (lf 17248952557))) (node (node (lf 95668115988614) (lf 1117018065000661092) (lf 95668115988614) (lf 95668115988614)) (node (lf 132503030849709) (lf 8855301938875533361192) (lf 132503030849709) (lf 132503030849709)) (node (lf 68175962783772) (lf 846775145766289422) (lf 68175962783772) (lf 68175962783772)) (node (lf 1153058410315186360) (lf 738668406630514702) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1946378253) (lf 123156845821996) (lf 1946378253) (lf 1946378253)) (node (lf 16711622825) (lf 9150620983040286703660) (lf 16711622825) (lf 16711622825)) (node (lf 7315726437) (lf 1112516666074136668) (lf 7315726437) (lf 7315726437)) (node (lf 70927023841377) (lf 738675008666370074) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 55528894308389) (lf 138555109113976) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 9298276011418640646208) (lf 8523341871) (lf 8523341871)) (node (lf 136904835670185) (lf 6493992579054663139336) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440961) (lf 1153043558988234784) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 1135014320024813612) (lf 8707854103567829532742) (lf 10134560903)) (node (lf 11879686285) (lf 116561655595036) (lf 11879686285) (lf 11879686285)) (node (lf 16376365269) (lf 1112516660436992008) (lf 16376365269) (lf 16376365269)) (node (lf 2023635) (lf 8707601870102859120652) (lf 2023635) (lf 2023635))) (node (node (lf 3489890322) (lf 94568200896536) (lf 3489890322) (lf 3489890322)) (node (lf 1466515) (lf 9150593959243499175976) (lf 1466515) (lf 1466515)) (node (lf 1135030266232471708) (lf 96760446189600) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727732019261) (lf 8707601871202370748430) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 103914386186381) (lf 139649654702126) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 116561655742510) (lf 35738222026781) (lf 35738222026781)) (node (lf 1099008066820260004) (lf 140749501890670) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926620958785) (lf 8560280126788628873242) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8412526040113556504708) (lf 954855490180153368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862469153) (lf 1144039663100477540) (lf 70922862469153) (lf 70922862469153)) (node (lf 68727060930661) (lf 9445525674049088651272) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424633) (lf 8191201135623248773156) (lf 3424633) (lf 3424633)))) (node (node (node (lf 110511187370119) (lf 109964250579008) (lf 9445777922907221852254) (lf 110511187370119)) (node (lf 130303739076749) (lf 9372080982320913285148) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510272537) (lf 98415686189068) (lf 6510272537) (lf 6510272537)) (node (lf 16980582645) (lf 9445579719443640451084) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677910025) (lf 94568469331996) (lf 1677910025) (lf 1677910025)) (node (lf 1564857) (lf 8412499018511429255212) (lf 1564857) (lf 1564857)) (node (lf 140202833862815) (lf 140754065293344) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719085) (lf 8117459183229922230286) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 87421577519247) (lf 138551351017536) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810909) (lf 9371810779537410097204) (lf 68723570810909) (lf 68723570810909)) (node (lf 1908841) (lf 639585916024897544) (lf 1908841) (lf 1908841)) (node (lf 141304224686273) (lf 1062939679260966944) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 57727649128457) (lf 9150395792063801491480) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728707) (lf 1117018066141511780) (lf 1728707) (lf 1728707)) (node (lf 139104396091565) (lf 8707863076682223829000) (lf 139104396091565) (lf 139104396091565)) (node (lf 13087604776) (lf 1044925280886259748) (lf 13087604776) (lf 13087604776)))) (node (node (node (lf 1879154698) (lf 123159530987616) (lf 1879154698) (lf 1879154698)) (node (lf 1450033) (lf 7084333443002902364200) (lf 1450033) (lf 1450033)) (node (lf 14967087323) (lf 999876091076919308) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 8707908114877520871436) (lf 2089207) (lf 2089207))) (node (node (lf 87421711769747) (lf 98967321215016) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639465) (lf 1026930677746794540) (lf 3825639465) (lf 3825639465)) (node (lf 6510321697) (lf 1044933531652653104) (lf 6510321697) (lf 6510321697)) (node (lf 2089087) (lf 1152999578523254798) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293661) (lf 139652339056726) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472861) (lf 1080973874617516096) (lf 139101174472861) (lf 139101174472861)) (node (lf 128108608659657) (lf 8117261021547782684680) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522857) (lf 103361475477536) (lf 3522857) (lf 3522857))) (node (node (lf 128105521160329) (lf 1144030863786229784) (lf 128105521160329) (lf 128105521160329)) (node (lf 127556839325832) (lf 9150666047623862812768) (lf 127556839325832) (lf 127556839325832)) (node (lf 1974385) (lf 8190993956846249820172) (lf 1974385) (lf 1974385)) (node (lf 16644595832) (lf 8191345257408394657840) (lf 16644595832) (lf 16644595832)))))))
set_option maxRecDepth 524288 in
private def p32606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a042aa50738d0241ca2abc6810aad156e340855a87e70f741f943ef87ba0fba28dc3e10a35114e341845288b71a0c22d44558d06115222cc68308b11906320912aa1ab091c86a45418b2a15028f3c049210d479603b811f0105478e11d90d2a3c31a242bd51df805601d28eec23b0375476e3818c1ca37b120c8de512d804644b213ac27505f1476611d81b8a3af1c0c2fd51d5888e0f9a8e9c23501014746357821ea39b00fc8e651cf847e022a03fc07700fd473602082f8a39716b42fd51c98a8e15d28e3c021010d01d6072805480e701cc0058074a38b199c37a51c38a16108a8e0c6c909391ed607384ff03151e3e16d862f0f6a1e3a0e0c1f705f106e60e0800f037146fe0af82f8a37b1204327479385b61e8c3c951bb862e0f428dcc2f9008e09e405351a98b52169c289855c9e63122c0b191a89c1f3cc47118e0f023a3952798d1b9023204cc79851b99eee049c78251b7877e46d6360895ea3670f7c20651b18062463a8d7d17512a946b623f84b8a35708b404051a9821a2b6e00980a095b32b64560872515b5469e108840ca34b08ac04051a384f60be28d0c683008a11628cfc6891ced464e1d3919302e50cde15d83ad066d46768ce8131023604d4709519da33a04f40948e08a33b389c0928f08a3371b244af519992c22554392895ca32f140424e519585760cda8c9c2e307a1464636186c91dd9115e3418456a31f039c02a518d842610328c5c191043d1eb63e087aca31310a4327518783be424a8c2c0a72307004c0895181802a06ea8bfd1630c9d45f628e85c8a2f710dc4bb517989fe126a8bbc0cb223145d64ad841b129d45ce073805aa2e30c641e882ef01e145be17783d0a2db03948b5c1df00b545a607180baa2cf039402d5165832206f28b1c3e10b6e10328b0c5b90b6e193a8afc625083944063419100a2bb03848adc0ad0175456627e8498a2af122c087513d804a44f28aac3e10c9d454e0c88218a2a30ee414c4a95832206da546ca9506762a328a7c31907a14536279849ca29700340885149848a431a8a3c025032244ea8a2c5090845450e01e80a2a28308b41158e66a27f0054051513d848a023289dc245036d44e623f84eaa26f19a437a5135807a0282899c48b021944c6341867f09d944be341867f09cd44b60c8801ea2570ba43258556a253148c0ee85768dc70cb408746d78dae1b8c32751278cc642da892c32f0d75448e1219121832206ea88fc22f0101447615f82bd003d446e03b812b00fd4466037806d063a03ba3a8c40b09d1135e359867f0ea2135c387511781a611523c6c67f075e1e32389c67f0e25445618f82088be31a8c33b871d0be21c1a889c2b906260b52888ce21024e3da2887c3a907a542fe33e90be8d3f19f418d85990d3d43ce33e869e8f9f43cc3e750918cfa4242886c3212121441e2cd9106a21704cc792510985c60b7c0b547d18fa21f3a883c67d063e1a62882c47b02b603ea881c2ef07b142fe2cf90bea20310a422b47a18f421e8c3e647898f821e223cac7d10f2943ae2c890eaa1ff161c87d50fd824e35d287dc1cb0ab143e6294864ea18719f42ca86988eef19ac16b415d82ba0b6c8618776a1ef19fc354870ea1eb0ae41bc830f0cd60b52879c7d10f751df63d9877ca1e3177c37c47bf8f821efa16cc2b905b143be3be87b30f851e1e15c830f05a905c63c387bc82db05b41778170a1db048c70450eb8cce176c29b90e98c861bca3b9c7730f413cfe79f8e6f02323e42873c67d0cca0c5434c50e58a2615623c3c7cb0f0d1e3635a87128eeb1dd43c682da8ef71f043bd50e383a2156a3d8c7b30f61438632382f8a1bf19bc16b43c18f360f0286ec67f07661c5237bc2570ded436e15d867f0d6a193a169c2b905a50b5e15c82d6a1b31a94194c2b70651435e3548710a1ab16d4869c191043542de214843a8dfb121408642d185720b4237cc6fd0c661be250dca1b15120d1454745418cfa1984859453b8cfa42da1edc681039a14642ab40f58a7618d42a040ed81ea0b8c07643d787b60b7c1eb50d1954a2a643928aa098032e44600873d1809433e18e80f305e6081a60dcb9918361c8460e50cd961e117458843cf8cda14da1e3c3cf078e0be2865c51f0aed432612f90c7804a0222862c31b0d3d430e3e0879087e30f741f850c18cfa42fe18f869e887f147c3068c0c886f10dc31b843ea17b18cc3228434a1770944044420b8396156a102c20505c2082a859c31f0d3927ee85989faa1730c8434f50b786421a7285acab508ba2aca859c9f513e711744f950b183a2144c2ab50af8cc21a5a856c227010142ae30790a98a3e1722853c30f07a94296333864ea147077402b50a18b6a103284fc1950c9d427612685e4a137188c211509984ce025a040c0770101425e30d85e4a12b075c849c03100ad424632f869aa11f003c846c24d0111025e03c8096a117148c0d05089847e0222843c2730145421600a800f210707f403747b58f961ed2840c6050b9141fe16d87850fa21e3283ec1f100dd41ee01b8096a0f307e403741a9835206cc00f507783a2157283ad075182e15bc56750758ac215945694b5986060c245ac50738396155a838c5610a1e149a837c1fb03d60be24efc04b07e9153e17e833b078506b6287854e834f10240d381ad003d0c1e17e830713bd) (ReplayFast.packedGroup 6 0x8d47d65349a6923fbc1188fb6a69308ac1138fc2a68f089471f491d923e247422e8926a68b38f42928e7ea6871b8433684bea683198c34e533f806e104c04d533d8ab22ee299dc1df03b236aa99cc22f045208b471a52bf8cae4afa99bc7bf0f5d4cd632d86cc94ab15ac52a53338f2a1f1a5e1c5730ad22f0a5ecc40b011a003c10f4bd3846638ca5e6c481087527ee2c4869c8cf327ec33c8bd308be2f6233cc67908c22f32998c4471c914cbe0a884e8a65b1b24250532b825e4a42994c477023a45e2993c23701014c9601b83e8a647008495553218e06134298fc14504aa022a98ed1ef017e0d1c24f531b8d92127a90bc477242d4c6612693178b6a087a98ac1110032087a989c03107cd4c46070811722b54c3e1968110a61b06dc0dd858d21cd4c2e38a870f05be4c26319869aa60f167c859530583a2155a981c59504051aae35586ad08194c060058015037d4bfe29085c8a5fb0e8c8ca52fb8092028a97cc6a30e0d4bde390839b07894bd6318863f08750cde080833697732ee45578aab0ac62aa25dcd2f50ae215ac5dc52f5978615945de52f38c3610728a6c47122994bc61da8716a5df12cc04552ed8282022a85dc02521754bae3a884e7076a1c423bec77d0f154ba623f84e8a5cf102c2f252e5881612e2971c48502214b86093847709354b7e33e85a0a5bb047c03f52db8816178a96cc0e501754b5e2a982f8a59b19bc96652d583ae06840028056a5a71abc8ca52d182ce0282953c489254d4b3e01b841301294b360da82d2a597114488c52c984ce0262963c0212111426620c9098a58b050404352c38d824b0628084a0a57f0c0c33a52bd815a45a2952c22925494aee07092b7a56e02ea95cc4bb097219a4355864ea56f000c02a5225815a489295ac6b525670ebc38852b182a247a2957c16322694ab63d486cca55709640444439885210e2954c03124a14a9e2dc840ca2ef45dc036528180564a02952c52521014a8e22384cea543035c22c50818b5a420294fc03d210d4a7623f90a0a5371054202529988f605542674275814209d40515297826601fa8d1c27923454a560b3816905f109d61d88274a52710bc22b529189ea488a947c00301754a3623f84b6a5171134219528985be05ba912c15524494a1e022804705f146fe0b091be81f711dc0a980faa50b00540de5283809a0be2940c41702b2025293fc5b5048218742f2527d806e104c0a98094a4f716b42f785c8a3bb06448ee5279a1ea06da93bc1dd212549d6073913aa4e7086c10f81c924e30eac13e526f83ae483a936c25f004a0232935c259011549a60ca851aa49b19949265267888e497a5d7c547175d499618b8202a4c709bc10d5261882e056c04c525f8822151c1f2525d8b6616c432751db8d12476a92ad0d50322087c1d5827d05c2072492a525b8bce103435e846f093d496633782d8a3db106401b91eca4af065429e5255836e06ec29a82d4a4a746f432785b30819494620891eca49f09042f2524d862a1a6a925c0190375492620c921f012d491e90f907aa48b120c2429194a48716d4120821aa483088c040523f891a193a91ec5e323671bac36c91bd2366193a903c11f240d48ee2da85e4a47300848465237862219c416a52358ee21dbc3548716a4670ebc35a8716a1f314bc87c52318a26155a917c42908a948b60108088a443465431986430d5e48842f3522b8c3a14f28fdc41923f548a60ef8056a4431874910522784e64352912c47b01f5488e238849aa41b11c490652218a7a17a290fc26521a948761d591948af315e40ce8574a43713f42505219885602ca90bc0ad024603ea90ac6b9066d484e17c80d581a2035400f45bd8b7a127a908c01300d9483e01580e500a54836278849aa417010c00f520983ae015a903c0ad01f547ce03d91f2a40b473403552038a4a1722900c5ad23e547fe03c91fd8b5a10128fdc02b213147e609c807ea3ef1e5c3ce51f584e602923ebc04904ca029a3ccc7990fad47ce23b8404a3e304e404151ef88ee02b407e51ed8a8e0fa28f5c1d500ad47a60158094a27700ac02a512b8056025a882c049014d27ce01b91d48f97099c83d47a382b61e8c00180948f9316b413385fa8f8300dc1f347b9809202823dbc04307ba44b23d9c11500fd1e9e012913a8f4701ec882468d8ce210ea33cc46313e506b633c81ac864f0adc19346758cea1a32384c6770e111c1e33b870681fb01ec07e40fb80f603ea04cc07901310b2615a82c8812701e4049409b80f2026a04ac0790129153e1ca854e810701dc04147998f461e623c0c7a30f011dfe3d1877e85b71f0416d447d8f4e11f23d5c7b30f551ea63e587c88f4b1f2c3d447978f961e5a317c7b90c5d1e463db862e88fb1e9423e42db8f220b6a83dc41300f241ea886c67d22191a7e3b1869e8be30e7c2f850fb8d0243ea87fc68121fd445e2179116a1af19fc86b50c3863e430a871c68121c5439634090e4a17319f485c50af8cfa42ba862c67d218942ce33e90b2a1631a04858420b8d02082a1fac3dd07e90fb61ee83ec93bf0f744ef470f8cfe1c3a183c309060d1c5e33f87168e2319fc388443387be10ca34ec67d0d391a6633e86988d2f19f434b47158cfe1c52059c2bf01651a6e33e869a85ab0ae416a45598d02156283bc68120ed1576340855c8aab)) (q (ReplayFast.packedGroup 6 0x16f620185bc8f9318143e4508387fa420a0b8c30302e127ce397942c8827104c4f9534b845e4d2aa41c62b238540be123902ea10b0ff48424f8184963e020d6c56103594ede01193b6a64b104c9924709873a1c229cdc243273527ee33189faa903048c8f7541586ee50529d3c5b5274d49a62db9268a69b0c4c9a6547f819e440288bc683222d430e33090c2a8fb188c2f3547b9342258439989a2a8f30b540dc547787ba1032a3ac04307f240d2a39c3f7275151c62429456a8df49342d053ada75a193aa36c3f9084151ae1fc9038a8d30f7494e5467877e0a62a32c3a504f9518e18783d8a8c318dc34d545f8de217a2a2ec6050bf149260159248a8b707e4039545988e2133aa2bc3dd2141515633785368b03144c2c09072a8a7187c2f3510d8eb24432a27c03100a950fe242814309794af611e832b04e208627c0c5b50656087272fc261011107b67c081ed1cbd4a6e27c8447081e133a83ec505084540e63118420a06b008c83e502f804607e40c885310375409e0a788dea03b18a479cc3fd0841168e34d86350cc215742d14edd86421a6a6e6c5470aed07b6a1f8dcd238e04540f68f39257a3e020f6d29b0282409ca2790391f0204548178edd287e373491681ed044640d49c5901d082613fc071851f264a11b424d8567080617229c5c02100860fe49c55451819e0fbaa27d43f2472373294dd29b205f50fc6e691c7287e37347c092af205e04540a09291204d50ce08a9432a89b148c485543fa87e3e02a25c02923a948a60159228a8931294206543fa87e397e88d8e5ea88f10348aac3df22a950fea1f944581c20144a21c0ed119550fea1f8f392883045c95e543f886e46360a08485010e022c0068011231a0442912c117244950f6070812f256d4a6e94d8edca877118c46854398cc61a5a4b3c54712cd50de238840f080950d601891d4a867039495b54318b6a086a90ac10b24294a6e8ef91c71b9940ee21484529fe711c494d41ed80420ff40f68073286601b20f6c02121123fcc01083fd27423b7481d943500de07b40ff9430a86b00a484c5433805200841fe93a11dba40ec0fe90991fe550c681d8ff31dba099c499827d05de03baa13c39d0d4e0ca43cc870682e3509c0b892bea3ab103c8ea542f819e03baa15c6a328564bda8cec6590d4a16fc3664e0fa33a383a889c671222506b60e385ef0359436618586748f2b1e5486c53078cc64c1aa16c6530ae619d21e2c3090ca60d0435283c528571e8436654298b364302a13c65705910b4e33582d2a84b1d6c18d9090a8471a2473f54218cbe1a5aa0fc7a90f791c263538708a83b19c485b54198cca5062a0dc0ad017d506618a869ca82f0c5433282d2a82b19c43c354138dce179aa08c6f10bcd503e1ee83df26d150363fa801ea21f0c6c3a7910ea81704ac0415409863203baa03c6630a7550160e8827ca80710dc4b95401a172430403953ffa17e42e403553fd86f60f5a9fdc47125454fe60998082a7ef008c16581f5036d4fd614b830505314fce0a293dca7e3050404653ef890a4c3a9f6c6e90c594fae377864ea7c711fc9f146e3890a050c37153e985f2468c1958218805f16648cc402d805a00ba9f3c049003d4f9616581f7036d4f8e28284eaa7c3092404553dd804a4f729efc02504b602223dac3b90f694f7612d808ca7b70c4c168537f81c24dfa9ecc0e303094f5e021806ea7ab163c07a53d38812007a555c54715554e9611f93a4a7a31be44b653cf92d642e446453cd8e0625ba8c0c00b23014f2e00a83db07e14e662089398a793140c4c253c7804647729e2c3f92787010c1f853c18a2615529dfc219277b006408853bb8282471a9dcc31105a14ede0f3818f036d4ed612e85b527354ece29a852d0c9d4ec605182650bf54ebe196821ca75b0f7c9d5c48d08191f0620987c0a753186c21053a7848e462a9d2c2730112002c0515221847e16d4044800f0436087c1389220a747098404553a1807a45dc89a539f80424e761248088a65f04c404147c1806e1f0404a8441265d428e01590a2a7370644196821ea73300c41f453978a0a107a9cac1dd00b54e4e214939181ae11529c7c5310bd54e362be90b0a71701b41f780cf22314e26099849ca70f039c4f45385816210ca9c1c5090c3e10729c0c4ef09314dfe0eb805aa6fb0f240f782b2a507012c941537b82c6044a513c2c5044a289a9bcc68917554dde7be911b1cb54dd609b812b1ef900be017877487cf10441f35373a2ca098a9b8c50309ee3e6a4d4c2c513514dbe08c807ea6db01241f7536b86320f529b4c0cf08ad4d9e17782df01e51e963d287bca50b002c9425365a50a01aa9b1c59d04094d8620987c0a6bf0914044535d826e4d6e1188082819303240594bc3895e19a43794aed89be2b8e1da8714945728ac75e851f1d7d28ae29185251de90d6e1f8845686ab115433c434986aa0d6c1a48b50945328a45708a27067628aa570ca29067e0d145714aaf97862abc2b38aaa945328a4570835115d94cc69a48e4c95df4cc47224aeba6b62be4575833b15dd4d6e9ad8aed068e2b8a9adc34106a62b829acc0cd0192007a651c02b0062328a896c40722591e8e20b87a2a6af076416281a4a6ab14a48de5353805600dc6a7535181a6007a9a7c45507e94d3633882d697a72f4c721534b846e) (ReplayFast.packedGroup 6 0x2c432740f98792020c04991d301f10f2604982af846a01fc07cc12b1b15024e2dd8c930abe024c07c8081044609cc05280a3001600540148047008a47ac02b81d5055606dc1d393e50cde55a207ccc930126147c2af85bb01ea03e403f808104460f2413980a3055e0ab402394908793259420d898102fa05fc02a895700520a9405140f99926024c07c955501060f2409b8f7e879309cc11e80a3002a011c022821b19b2336c2d593e921520f242ff82ae81f308d48f38f5725523d82049d11b0126147c03f8081044608dc07c91df022a3a8c8f181e91d5e16ac2058e8b2afa049ca5686bd1d4e3aa428284ba8127446c132807f010208dcad4802b012644ac0a884191efe47e408f8f950dc63c42ad4c081046e088c03f81150a3e3a8c64a91f9023e09bc1388ea71d163abc19684852afa044435e80af071e4f941c853bd8d7a55f207cd1d32b52446c08a8e9f1eaa00ac07c832d275e086420593bc81f301dc7808f610b5a106404a80f9080956a68e9911b04ca3a7c89584191ec1564e1ff8420aa9714247c754cb87ee1082649cc9301014f9615c954a997b12140f986290372492c08883630565324e88d8237044632f464993e51ef609cc0f492dd1e194f9631481f32b25324e64991df1d55324e65e91df046e088c75191f91d4e01fc0c892bd1926325408a811f1d1607a4196848504de044400680af27ca0be265ec22323a63d7465d8cbd0c52477c74f8273055a532c051804520dd569e3748146ab4b047c78055a38e3605c2ad0c6ff23321c9c3968984ab3f10ec33c559d85760af4110559b83e6189c15955998d8655b2a4cc24f2931565e279958ca90b180ca4255958446564e13982acab2314942e6558f89ee111ca8b4fe18a4a147c7f0558d88e212625fdcbfb18221cfc5c9558b8d8255b22d2c53f0b49562613291d6ab0f191437955858cce1bcaac1c55124d14f1e0f893c6a67f099499f4c3d987e30f417c45bd8d8204e42de5581a50611441fa557f8b5a180c2e3557d8b5a18042e3557b8f6612eaabcc4191fbd16f62de85c6aaef04e4250557588e23712ab9c23b043d55c623f87c0aadf14942e7556d8c06172aab5c60329d555a631e8536aacf16b4854449780ee10142e684970105559691f8112aac70ff42125561827a2b822d4d5610cce16a2ab0c5a90b4e144c29f51978d82465aaafc4bb2abb0454041555b8c4a470aaacc485028612ea8afc50b22bd343ea5e8d0ea51b14149465557807a41e2aaac5ad0c0242a2aa9c51f0c02373298dc471263555468df91048b5f0efc0c544798b5e11e4202554f890a044a3e7c7cf0e0d55362dc821aaa970c3c17c5079804641e2aa4c2c502420302aa3c4772a4d55160728123017552b620a94acaa8700c403a55138c0a544aaa0c5ad0bf154fe1628121017d54de29282332a6d54f623b8123093554ee8008ff50a8e4012900c07b240154e611695378d92173aa9ac44710f954ce1c9820f071954c60e48202aa5f0e941e9552984660384162812d2a52068aa96c5ad1fe554ae1dc94daaa53001c05c55278b5a104420252d58a4a08a496a5525825e26baa91c12f22f1536e07194daaa43256c4ce951f87521c52a8ec7031791546e09784a0aa33055423d84d0aa2f0394233551580ea04b4a8a551181c2544402d5515800645a2a89c22d0d92172e2d685caaa230754890c025048a4482a87c19104860b2c0df550988225422a86c4f9088e542e0718466aa13151c28f86050b5a17242bb82810bf1541e0a89216aa0b16b4a6a5503874e0dec1e855018c9214daa7fc5250a3e3d72a7ed4411e5953ee1a98170a9f31494a7554f785be03baa7ac2b9057a06f29afc02126bd0e060d5831107020b42a79d4411e5553c615c82bd0c72192c29b81bca9df07d40f382f88ef31dd43bc81e0a9db032c17c5151845a4542a68c0d129a153ae2d685c8a9d307642bb47d7853205443eb54e782c61b8aa72c11d22b92b6e0b18adb0225536623b94d8a9c7001c05f54e1828244f2a6cc11d093507a60c894d8838307a40e054df815e044aa6ec141090a12f2a6dc12d0315536619682430431452e1248bd9865a04fc5ec914b0119535e3818b9c899f11c427a84cea95b01eca5654d58a4a08a42e447b7a22e1eda087c143021d534e1d383d0a9a30eb4083816ea99f00f4011911ca99b00f402483fea99709dc05283a7055d532608f812b02723c22925c00d2495531e15c82bd037d47ae01491eb2301531627083f4a98741dc1fb8556a5a3011496854c18816179a13ac04704e952fe13b80a4a97b1a0434194bb80920fd2a5cc139026e3ddaa5bcf7f027a3e52a5ac47708e23602927c5b5249d52ce09c8f90a963095ca0854af82664a42989c411262552b623d8404a95718749c7549983de5262a54c2bf05760442a53cf59024e3c02a52c5b50bc5528e0c8921ca47f123c91f521d843e487410d54a18b6a17a2a4fc40b0bd1527609e8082a9371a242365499859606e2a4bc6330c8614f2a4ac68301ae0be2a49c38b02020e4a96fc68125bd524618b8206a91f0754849548d8b6a087c9d39256a3af10548eb4c198a8e181c3818c18a917199c29e548987920acaa43c3fd27515216381899ca85b032c077542b8e4250aa570c237010503ee08e80fa878b1ccc1e2434986922b8297fc23525fd))) (q (q (ReplayFast.packedGroup 6 0x57e617482e7057a0aec13e8218abef0aec15c8943928625241a3895eabeb31240eb8ceea6330af415d9318abe70944a544b7780422dda62cc15105760afc6298c5902b2044c2458c7cabe3094ca544ae78b76192c31c82b9032e0b1411985250a7e2b9aaf7c2bd0576090498b55b1847652a60f895b0a41746c46374b77857a0afc1ee920a95b7122c56d4a3b94760d1c51b4b6f82862d5a5b3d11b198103ee05680fa96af1214a544b5385760ae45ab8b5316ee0cec5b34b5385760ae41a0835316a52d5e15d82b916ae2dbc1a38b8eabdb020463354ab84ae07cc29894ab070a06e2af5d215220957a62979252aaeb55d46e1532d826a4cb2af3c5170aad4efe11e93be859b0b3429981b8a6ab14bc9aa420b84164f041ed81baabcb0c6407955e3827e4e8aaf0c70313e1577e245816309d116a612785a8abbb047c78755db84e608f41968218abb30cb489f8218abaf08c48f855d5825a574e16280c0a32f11dc08e9196aba31b04abf4bd984aa2f62ae7c32d029d57362848e30aa531494a9453bf890a050c9df55cb886e232aae4c66b05b1571e3448574a6b7104438184f7088e134a092c12526b557060aa95c0ab8b13e42238beaab87301485c8a06ab8311ec94d55bf8a4256aaadec6450de902e609682c5017156ee0678458ab730b140d1548984ae5222adbd4411c3556d6291905498b7316c62c82f8a48709cc92155b38e062fd2a45c3e10812179ca4585e4ab63008c8864dcd8a463732491c547124556be9ed8072ab572c5c539856b163156a629181a49e8304cc7a04d3b9a7234ec17c534f8c9a19049a7557b8e062622a4dccd519ae0be25e0c12b17814fae86f838aa6eb032c0b752bd846a020a870c6e92ab11b7636e93ea978f18ec8704bc1828e237a557c509213503260648133023235fa556caaf178e2f042b58aaca4ff1af494650cd879e192421d41ef83de0202523d0cd1631291627e949a943b1a24281846c87932874522856b148d07bead4807f01264dd4049811f022a47e40958f931e1e088c0498fa708320f220f2c1ef03ca0be2927d24f026204f47c9524f9efa04cc811520f86ce044a2ded11b1f2104de2de80090102188c111924f00fe04ac09b811f1ef6526478651cd8e0623c287ec04307f20fba2dec0090126446c7d040098b7a0024295c3fd2071066617982e101dd02d6058811080ef03944f44009a39a14ac8fc800900fe04ac6c94009a3f216f403b802b231e020403f90fd0a62483c89d80b5001206647ac50fda4fe16f2295d1cd0b7a18748ef807f21fa14aa8e6c5bd239a01fc8fc812b1d4d473695e91cd00fd14ae095852aa39b04ac09b8ea2a06b446c7534969a98255ea2ded5ab010218a40fe822305660ff403983b7084a13bc06e809323f216f4095818a8b7b18a41fe896903fa0ab415983a500e60c642d3842519aa3e4c8e6850b0a0a40d42de8fa90e2a25b438e896e8793121437183c9277f0cb49df55ad865a044aad5c0932b56446c6cc55aba3be56a6049911b1d59567e8fc8dd8a93316d4a4c533f82a24cfa8e8d1d12439566ea3b83feaae31414ab855898482179aac0c623249d55a6282909a97df111c27b870317dd554e15382a30435168e21285a70a16168c8d454b18d8a1282a4cc32d0bce1bb4a4651ad8a0a46b27a0c1191e8152467c981271e1d4fbe369864ea6d718fc21a52bd8c3a43f62da94b0819343f46c940938102024c94f80c8a497115cacf40c9812603249258235046e446c7518f7b1eaa4af401b92511efd492e064809303fa492c011862907fa420c03985a7008200fc920936aa7af0c84077536ba21a0ab415983a5078e4daa9bed24d0d3619840de52bda8ea3dd2925c081019208d411b911b1ea910fe344843ea3d7142421245a78d0219f42d340c9819202028f1c3cd056544ae17b82e501dd443615c82bd036d3fce0b180a08b530f34acd40c981264a7c11180930b7616a42af80c90b52157c2dd80f50a3e08d4049911b1d3e44347f993c50a863d842d6957d0c0210642fa8bbb0aea18ac38d8f62a21b0fe47f9cff31ead42461fc93d69fe700dc9288f608b53088c04985bb0b523fcc064c1f100464f1c0c892bd27ee06dc15c82cf0a6e18f432483e10a2a48148e6801f273603227f9c1f1004618a41fe908326fa01cc01f80ee8b5308d42d48bf7a2363d722d4c0930b7618a41fe81fd00e610945fb910d0b513366258843697ef25a42e1896c8b7b42442d443c982a2099404c40bf8a165562049d11b01260f2405f91e704e636440518d9b092b00a492840bf817e020207cc14327dd02fe11b83c90a3e157c04985bb00ee357c6c78d9b0b5a55f420c86bd080a11bc05f80f923f2364a07cd163079e50fc9468d75295a365205fc093046e363c237851f1b3655f430085ad044601dc05f8d930b7a3fcc24a8d9d1b2a18ac2848bf6817f03e4a4c80930a3e366cabe86bd0c0216b40c892bd185a30c42af916319b202fc0ea81e520e6554c17c8d9113be560406b8d950dc652b46ba40bf8372492c16080bf015a35d40a1930e99b3045408f84bb1aea142c28281e91b3a56246ca43c98792020265ed07b0bde4c92649d24d037114ae09b8d8e8793446c0498d97012603e411182371b1e47e46c9807f185a30c408a811f1aea32f49cd8485065a14cc29585b90222) (ReplayFast.packedGroup 6 0x1242a51c62b2289511ea7f87d51f41032e065940389be05ba845c5690ac22a6a604c56915912b368458c09158e158c5664c098ae215ac604519da33a19d2845c5730ace15b456247d58a3e148c7af47078bda1c1a1f5d117003e0fac06c84588e0f1c1c30a87b10fa940560cf8032a02318ac31490f2a00f0bb416f82009ffb1b642e986eb288d3eee9b393749ee7005404e82209e5f0544ad64e518a0a10726dfc669216d10060f680bb815a048405d43e99ee6528c1f49007231a500a1f4ce511b7e3dcc097922d2716088c7fe8f2f07fa40448b4917901c613fc00380030802100c23683e90ad6158c2b3908b0b923eec12f90149e5f36fc8e3922d27fa3dcc0978493083e10dc27780e328822dec25080c11e5e0d4c09f81ec9b7f3dcca1e8dbe9ca347e472854a39ca2446c7b95403a8823cba9fac5b529454ec616295a8a6ef038406053378f5a1eba8ced3370c291e8639b834107861e848ce42d386220b4a7f0cfe120d14d262c1930496ab0ae418882f896a315fc918434f86ba0d2c5a8433d867a0d5c1a78b54a573372499c8fc71c854a4e0eb928f83be00ca91bc52500652e6e37f8b9a971f1c9c5c7503783a2530a1e2c39507891f2620c87c8a0630c6ca7d4329873a0ca2166c1f7059940b60c89572a0470ff4aab49f3861627ca80fc0d72691034e0699292a03310549d845fd882a17f27f7c40b25713f0e57690dd01493df697d961b271a1082029d28f00a53b660dd9237037d396e9e280211e72161c8484dc9a6ee3f0c6e491c7022a3df476c902309fe396c7f780e32656407c6e285092c4207b27e1ced9204650f47be4ed99db23df279ac0ad2a893b668c68f349cb740dc6e4901927ea396c85d8fc301ca479c76c802b205a01640ee9030a7eb479c0f753e18d122ef280cd0191b9240de94f81ef258e396a79ad4411e69406680c8031205a40c49289036a79f039c9e7502da05a3df2927c4f108cd40b631494cb23624062815d24f00fd40a67f9814aa03f124ca0150178a1237127f5c12f22d13efe02190789ef314a4af4415d849a17a206fc0df02b93cce12685b5011210340079215043d395e8e885e89b8b54c472b8dc527ea37141118fbf205255548164dc5aa62395c799901f245a3714a1e8f789f7f54c472b8f33203e3fac7df90170c361894816902b03da1b0486382232ad9405e79c8dc527c210827f5d02d1fd6405c952902aa02f3faca438dc50c36532c84a9016ac5f0efc0f64feb9fd654c472b8f791e66407c963943d1b8954c679991f9203d3cce7998f78a7eb093481553e187ee550c80b52c988324b229ecc62303dd3cce9ec94411e654f667bc918d2c5d4d2e06b8112a69313749175211801a48428c5c24323154d1611e82b2a63708bc04150e98c02151c2d684110bf13f7e132907a9fab10dc7ea4fdd87661c427eac0f51e362ea27e7c66721d214fa7e3d34b26913f0600a800f00dd3ed6113822f1fa1307e326845698370eac10f4b9fa8f62e6e5cf8c1b183e2e6a5cfc7230e561c745cf4c1f8e7a1c9c60f4b9b8e461c6c5cd4c1f8e66307a5c7c71b0e4a2e3a7aec2eb0c9a1152592caf516461c845924f1ba68a3af628f85231c7d38f6151953097ef13e49ec40339eba00cc7ea932b1f9e3af478d8bf7231a38f275ed4411eb936a627d870311ee2b8c4c44ceb83a2579a674c13b26351de60a791568123122ca3b403380662fdc71e4033806602443bc8f1b19d205147ae8fcf0492022401094e51b5133a69f080328ef304fc7984091806602448a58f1a81233af40488fde812b05149f04091812a054c7ae4033ac723f3c0198ebd0122002c0108ff31b523c6ca728f5c812302247e0963900663af47e78fdf274a09347da95131fb900d60b18adb041e0292019cfdf012a3f1c6748ceb0122025c01a802b006636a401092c701123ed4111824d1fba18143e493f5052e0e843bc40919fbe025413380911f6a4b1c6d4918f1eb902567e38099012a099c0158fb5258e36a2b1ccfdf08fe58e496281411e6200340458ebd021a05447e3823f25923ed2b1fc16309d558f621b88e4ac770224007921cac6f08bca0555798042397a7e3cfc72af23af27e3d6371f8e01247f996399eba510478d56358f72107c26e936c9f8f58d47e356379faa10547ef563588223f7ab19c3d7122d58c609f93dc8a33073428c8558ac5b4a7c09b54fb8ec6163434c542f8e6653ea9b5c319285d1df6164877d03c128de2c1869721e618d41708556946b16348574a338c624daa514c64d0c7210d21a4ca29069228dc519833d146928de1a78343146d58aeb15962d171a1cac602562fa236395ab16c7290e822e82b15c73d0e761c8c5c840cd8196033405056298e36257ab13d5a11311486606880ff2431589605183b1014152ceb1294b31c555896097812b1cdd0ca63538328ac47075c0d056218a0216bab0fc42f01a602ca8e7c141239d58761d483a30d75586e02483f0ac3307740ec8c34a7cf0af415f83dd27cd585e2918ce0ac2b099c69c56138bba4c5ab08c2bb274d56762da959cac1f0b14535560d8102322a62ccc5302a63162b05cb6f02d5582615d82b9147628d2b03c1030299581615e85b50576088417382e904f9580e1119316ac03092c98bc2bd05764c5aaffc3b90fd157f61a88a8690730ee441c55fb848a)) (q (ReplayFast.packedGroup 6 0x18942c683d30dea078432b8a7f165e2cd459d8b3d05fe196c550465785760ae453e83050efa2ccc59c8b4f169a0cec32b877e8efb0c1415d82b915062d2c59b8b31038a0d0432d877c95070aec15c8733285e07b41a08b2c94fb29f4541942f150907860f08287150e34341338c9e83c30b9c323871105760ae40f08ba116be2e8c5ba8b97154a0c2c3298aa1868e1dfe0e2877c83c32a844af81c305760ae40f08b5b16e20bfc32d83470ef9078632981e10e361dfc3e290d895430aec15c8a89151e2a8455183472b452d0e0278023048644320d3cd050a8e33da027c2dd05d2013c10182bb274e069a56ecb4515ba2d242ee85631685069e16e82e9009e082410182e704fa4c0403081a6abfb595c67f5301809e0b741748203260206bcafc5301809e0b7417482092c124f1498095fd2caf3414aaa8d02abfb57f4aaa965aabfb0ba417382dd05d634ec28f8964a60333fc6998ca90f963442027d6090c8e18e417382dd0b221674312861b2bfa013c6828d3f26020f4c37a8bf997f23432980c2432bf10fc61dd86c31679013eb0485910b3a189430d95fd009e0204afd8c66809f58242c8859d0c4a186cafe82b9009e0fc4980802921320b9c323863905ba090c1e994598dea5162027d6090b221674312861b2bfa07e417482e704fa0bac02781a7857a0aec15f95f9034e0882afec2e905ba08049e282e70c8e1c4413e82eb2cb257f469d8cef0a4a2592afed6572cb61494afe565b99561f2c68956599a0a338468185252caf262c49c85f3132159569018dc8ac13161c32055fd992e1f2c6724a8da54a325a50dc02329e9286667181d7186d285e2928ce0867f0aec15c833f151a286a19fc2bb0572285c19f95fc942f0aec15c8a1706762862721ce430d9d2a3619c82e705ba0f42543c2bb05722a3415d82b906820d4c54343458d8658245b9834516b9331e1dd83bf198d594ea48954eaca331345fc8c36ac9f09fc16e82e707a634d45fc8d0aac97008ca785467ac2a519aabdc2e905ce0b74175851f1879553e488890d0ac6242aa93d56f0d121af4606542795922aec5658725284d2e4e5c98b6b06762de2a48d29305d20b9c16e82eb187a076461954798d860eec5514a05804a53d24a6c41b1409251e4a3833b129951666578c9f17f30eecafb4b8997121ccc5fc4c0b981626629e8c3e1081214f429f861927a1507e1b1918a813f4a7c04f83d8a82f1aec8aa49158e362452915d22b0a7d4f462f3853ea79f0e9415283d8a1db53248768e13022e389a0c7c023031d43b609790ec9e833d04a48409f874e0e9404f52df8d024b7c5668d1ea67b37f473091ed1ce53ed67da8e71045238e279fc485090202ca0c7c1e7031d049e79f81271c2e04cc7864127824e3cfa13ac2f504e9049e08e81271c554cce6a58e4b03ba38ca981c4090bd10a263fe87e305121f7a04fc03d013d4ae63b083d6a0eb014407948ed91de23c438d88ec9fe3164ca0c41e18616070c0f04a5d8e621c7c52e4fed8abe4cf27f4c485096d297e1d3816e94a7024c73b4a518e4a297a527ca4f14a21c6c5294fe7ac5a3a0a52bc62b0845063e0c781ba94ab1994a3c94168d97507c36547698cfa19fc3b44a25944a29545108567144529562b98a54944b289452c856914ad305639287311829302e2b58992932b15a44ca4c098a3a302c6044fad862603ba684c14f2a9e051a609c0931b91304638d8ac2981b304c608871f17f1302e2b8856d1061302641988ad0ade227a566cacd20ea30346048c0a999b011c0514c6d999a318c63c813518d933367d68d09026233327d6c133027a33227b2c4470fe12926364813b14913b16762822b046e402a762ce49045a39e2721d333065136c627b957a806b00d47b24417863e4c0a01ac0352c9e3fa201ac0351d8a105c6d883f907fa3f9cb258fec9b6300d476292751b61105e7d68fe7082e594c6d84417882e37147d68fe700863fc420f84210a1218b472d90791c864ae49fc4ff187ba4e0ca39841f1fda4f3c6d8804307de13548504fad882e371401a8ec51f5a4e0c7f893a91b624f3c7f650298d8225b27d6cdc9082e371420f850903da1b0424993d0882f3eb46d880351d8a056427a841720523f9c02183ef08825162814c03508263b127f8d6511fe13eb601a92811d8900d601a932b1b893c86303868918391d4620584ed0ea20ecc2848710806b00d488d8e42806b124c8a48fad1fe240a41118035049a3c846e4807b08ee14942d695272aaa17247f38fed0bfe532a814c08b0112002c814514d8d8245325fbc15917ed594e07384ff08ce110489d936d1d894f3e0f6855f1eca1a249e75651a90e47b47f6564fa236390ca20918d1e414d6e0ac935aa75b16d412393a7032217942f385350a5a474435793acac9b1214a3b564ba3da3fc2b24c697215e197c2f1564782b24b22169c1ab05a559162c790ccac87144c29e46558caa15b433a56418d621c3a9f7c61927dd58e60e4827ca3431ee48d080a0ac4312cc1bf86f8abd3195c95f92ada55a1ef2ad6c5b504394fbe9f7925d0dbe14bc2f553ef8bca179c297852927dd56a635c921ca51f55cc7d8928f1b4955ceab9900103ae375aab9c1d903ba36d2aabc54b0a9a1e3a7a3cf4702b23a62aa2d14503d954c61ee83fea9ff15bc80a54fb89ba4a82a61c6490c86) (q (ReplayFast.packedGroup 6 0x19492543f185ba0b9c017861f07b2186c31c86990c8e1c443be804f0c960fc401e96110a7a447498b96010fee177c3d38d350a4633c21f8c2dd05ce00bc30f83d90c3618e434c86470e2219043be82e904120fc4a48892d083623fcaa782dd0c721a646688d35077e4342496c77d005e186c16e82e904120fc4a48861f0c721a6449685dd14dd24b632582e905ce0b741758fed1a22424c61e48ffac2600ba1f8c3f129e91dfe16e82e9005e186c10486390c3e1a6417386470e221df415d9319274e4c5cb0094910bbe0f4c2568081191d12b68688ad90e421ccc39c8c04810b1c0c223897e805f0214b068085095a00ba32bc657191912b6312877d095a32342d28c848caf555464244ada23e1df21a2c3fd083d00be040808505ce191c3888c8f191a18b43be82dd07b2317c1df802f08360d149cb8c7d0e062e0a1a2cc8f077e191c31c8c750de646d2017cc8f083e0efc017433f85d20b9c16e82eb05760afc08984eb18b631f40aa870309f629a2042c0850492022c0a286390c9a10f448d408585d2013c3be877f05ba4524100864b0c720af415d8085043e14fc2d5833f068a2864671852514e50d163be82e905ba080419f86390bfe191c17382bb05722b9c85480330c4a1bd41e98aea867f0ae46218ced1b92075cb07408585d2013c3be877f05ba45241008085068a310c6768dc903ae0cfa1a2c77d009e1dfc17482dd040212b42ff85ad068a535467143458c720ba416e82010c8e0b9c15d82b9067e524431286f507a6195c1dd83448caf24bc62644ad8c9618e429f82e905ce0b7417582b92bea34ec6778d0d058a14945454085809e1df416e914905ce02149f3892d002e195c0528211081a0f4425682e9009e1df43bf82dd040223fcafb8a19120523fe25682e9009e1df43bf82dd040223fc1dd8a8729221894b28892f83ae33c2256c6470c7212b437d48ff809e1df43bf8d0d186e341c9548d0b0c4a331c0f64657809e1df48a4892d05d2192c04293e70aba1dfc16e82010bfe191c31c82e7057602747b995030b5623fc31287110dea24bc32b8a872caa338a32bc2bb05720a1c32b8a18925f24bcafb8a18925f0aec15c8a7f151e2a745448aa5154617cc1a38d0c91ff192c31c8539292224bc481949105760ae4485890111fe55ec19d8d0d1a0e4aa4685492f988634c4689927719d924b604282e90efe0b74100864b0c72028488e853f2a061fdc496862529221f7a496c92d0a4a310c6e48d3d0776075c414492d8c72191c37a8ced19c633c41dd86c310d51dfe32586470c720b9c16e9135007a48b401091c72a06447412282490a7e1fdc4968ced0a3e00cc312871119e21bd43bf87a6925b24b429285231a6124b6323863905ce189438886f50efe1e9c2928d3c8f4f331c434886b0e3621b23bec08118ce4c643be808118ce1e9c2ff85c91a051e9e3d38d030a4a24768a48ce08f4f186c864961719fd1df668286470c720ba417382dd057616b4681861b0c3e4e9c98b96010c8233fc38883e90d32080c67085dd0bbe33d41e98bb908362d4c29181e1982a3032027c04f03c258143be95ed0a3a340c5028a168efb07842ff96051a0653ac68243f18bba44320f0c04f05d20b9c13e85ff0c8e18e416e82eb07e207842af891d125a24bc3be893f1a76187c38886990f4e34fa49fc77d07e224749e2892d05d20b9c13e87cb2b3a344a497c2e905ce09f415e82bb04ce56741108d390b5624bcafd94d519dd24be64692ff19de45f450d492d87e2078417482e704fa32b4ace95551955247617482e704fa1df448e959d195524763be82e905ce09f416e82eb123a00ac84c959d1a7524763be83f103c2157c17482e704fa191c31c82dd1892310c133861f0e221a6462687a795ba106c49b893d0e4a24fa3bec3f103c20ba4173827d057a0aec11085ab215516962d690aa87e3013c320857d0c4a186c1f88cad19561df4614892d0b491df650d8a8c87e30ba4325855d0c82186c312854305ce17fc16e82eb07e22ddc3be8d3d28ce526a3bec5ff0efa447c64643f18c82186c2a185ff07e23124621877d84ce1064aa043f1809e47ec497864105ce186c17582e905ba34ec2be8a052bea33bc292890a83c30ba417382dd05d607841f886250f4d0fc60f082e905ce09f416e877d2c0a18b448e83f707a629f45418c4904ce0fc2541c6390c8e1bd48fd8bf91a7d24763be841b03c217fc31683f70b3229f448e8c4323f634e248ec91d189216b404094d518464f7c619491d85d6193422b91fb123a24bc96a825b19dd29f66148ca300e924b66558caf0c8e18e417382dd2bf257ec1248c9707a61bd464f81d728f11df617381e105d20b74175877d0f4f34cc65491fb18791df61738647009e18e416e82bd0572186c3be95f9125a099cb0a8d3f14fa020464687a7049257d41e986f51a1a1b0c5514a7d87763434124892f81023232496c2e905ce09f449943f198863134323863905ce0b7461b83d30dea0fc23bec2e705ba1df41e995f9049216923bec61b2bf2191c31c808118a60924a2c45a58102314a0f0c04f03c21df430d862507fa192c31c85a50eff18e416e869a8efb0ba4173827d1a66567401992a51a610786028804f0046286c88685dd16860784a784657925a0cec49741e1832e0ba4173827d0c8e18e416e82bb0572) (ReplayFast.packedGroup 6 0xae40db81b9004a14742c6858f0afa322cafc8219043e3234b0d82650b5618946378c8f082257442e391cb23ae31d438d871f18fa14145db42a3809e00bc11182e905ba08242564207832e05ac0178223004644340fc81e11a6208bc19f8c8482d700bc111931702d6157c027802f0446192c31c82e905ba081c681823519c212b410480230a6e531a103c16b0abe013c017822305d20b7415e82bb045e089c29c8cec82d7157c027802f04460ba416e82bd057605ac0f0820705460cfc6328539abf2087c2568409299e082219fc02f045a013c111864b0c720ba416e864d245a0824256949119c614e40458145125e10f455b42a3809e24746334207809e00bc11182e905ba33b464584ad245a08220f0d603005d05ae0178223262e013c017822305d20b9c16e82eb02d6340c6458225245a3724621914b1972022c0a28d2129ca526a0b5c04f005e088c1198229006a319c8a58cb7273e022c61a814519f25394660404f805e088c32586470c720b9c16e82bd05d60aec15c86290c4618ac32087110d3207840b581970a72081c3cb8c8b191a323c0278219043e317c15182a504e6102c5dc838b08361bccb05833e8f2f00bc314862303c205ac10386390c96065c29c82dd0c561a6417386470e22190411182bd057608d469e821905460a945dc841b2b42553c4cb85651321081e64282351a6105ae3148623005e088c15e82bb02d61e5c676416b8c56188c3238639040e1bcc01782230c4618ac1038a170c520b7431c869905ce191c38882bd05d60aec15c8b6f04320a8c1528273095a0e2464b816b19e232ec65a84b302a6568447c42078c4618a40178223057a0aec1038797925a12b63258639057214dc0dc420783c200bc11182bd05760ae4027838b054a08620f0c6290c7218ac01782230c9a0bac91690bb0112002c256892f03c200cc6778cf118664aa467295d12afa4d3c21d927f19cd0786256862b0c4618a401782230c8e18e415e82bb057208cc10381e11a15081e314802f044642ec256892f0c4618e4325853905d20b7491682070c561a6417386470e22190415c8bb908361e5c0ee819b189a2db45b2872516d11e5e01784ad046618a411190bb125e188c31c864b0a720ba416e922d040e18ac34c82e70c8e1c44320827f05760ae45648a9115162b145658abb0606509c194839d0be61c943cb8a810f3a0a941e18a9a895b18a431186390c9642ec29c802f04460ba416e922d040e18ac34c82e70c8e1c443208c4311fe34c469e81dd1772148c564841b15961c9455d41e184320a941c5931f0de5013e0278235046e338a027cc65046631aa017c93f03c200bc32586470c720b9c16e82b90c52188c31586411a6234f43888699009e281497d82a3053e14dc50d81b9095a158cad5404f805e18a416e86390c561a6417386470e22286449f86231b9234f4698864103c24a7c3d3804f0c96151c50d82a9054e093c29c8ced1772077420d90d115a21c9c5674a1b96022c8458f841b0e4a2c4a50cc02f127e078494f87a7009e286450286290c464aa46984a198672078401782bb05724bec152829f15d6285e32386390c4618ac37a4a05927e00bc3118d12927f00bc314802f03c2013c2ff93a50b5a024c8548c84895b2c6453b8ae9163e0fc62b2901483c3013c017864b0c8e18e417382dd07e218a4311862b0c821c4434c81e1295248b429c877f140a24bc58b8b1d163217cc3938adf054a2bca0f0c02f0c46078411f877e83c300bc31c862b0c46191c0f0823d0de907860178629095a0fc431186390c9614e4497804f0c5619049e28a05054e0aa416e869905ce191c38882e9127e078420d8fed047a342a0f0cbfb03c22e22502d5551a6924fe01786230c5218e432584ad0a720aa4315804f2aaa0aec15c8d3500661b0c2928b92925f147c91b492d85460862256c23b005d0fc6017862307e212b43bfc1ef191512b6017862907e21dfc0498c8487e300bc314802f0c9618e449681972456188c17482dd125a065c103863907e21a6417386470e221904027802f0bfe24bc2918bb92b56555420d82a904aa1e9c69e86f503ba12b2497d4f91a6124b6017862311fe1dfc85d803291ff42ec67647a78c46310a3bfc04f0bfe559a1f8c62b005d013e01785ff0c8e18e417382dd0c52188c31587110d3234fc02783f10efe1e9c11d82e705d60ba416e8d3b1a66192c31c853919de1484a9347a785ce0bac17482dd1a7634cc320864b0c7252a429c95bf19dd1dfe017804f253e188c153922d0efb07bc64643f1809e00bc31482dd0c720b9c17582e90c4634ec699864b08360fc415381f10a7233bc2908afe87e300bc311862b0c52106c02782dd0c721a6469986410c962ee4b258538809f00bc315862905ba18e434c86231a661904325804f08360fc429b8bb887e300bc15e82bb07e1013e624802f057a0aec02783f185460a9c10c404f805e0b9c17582e905ba188c69d86291a66013c0ee8cef2176024c646404f805e18ac69f862905ba18e434c82e70c8e1c44311804f055229c453d872514ed013e69f82e70c8e1c4431c90d1095a1bd411e8a710e7e29da017c3f1005e186c320804f278a586c20d877e87e30b74017861f0c3618e434c86410efa0ba415d83f1274e4c5cb0082030bba177cb278bb92ca618e432682eb0836))))) (q (q (q (ReplayFast.packedGroup 6 0x24fc781911f1c1128665028f010a62186c50d825f2475281650c8f0f140a521c6ba4a0594323c3c50294731e0d286e0408e08943324fc781852521023c42502c031127e48247814997a6b203ba49fca191e0e24fc01b80311d164a7c6ba493f927e3c3450c8f0724a23c4249fc99714323c1c5028f01127e3c3c31483fd1aea149401880ed23aa03947859145084614147898f09086e1b044fb8fcf13f9265e49f8f0f132e286c9638d749437286c78686290841286e50c8f0725523c4250cca051e0224fc7878a190bfe18a43158f0d1e26286c704938b1aea077429091e0943724fc7878a191e2216b45028f010c523c342ff92fe9433532c5028f01127e3c3c2928f111e1a03d43008a191aea077456390cf01ca282250cc93f1e1e3c443008a051e0214941fc8bba940b24fc78790bb132f024c704493fa136265c7808a051aea24fc70482590116045450c805381ca03040cd8052943335d407680e519b2274249fc93f1d16285e9218273227d24fe5028d75132e24fc7804a05a0723c44311929f07fa51b45024997a0723c444cb8d75253e51d41fe8a059d163c1c8f68f0c932f265c9138e8a932f49247884991a3f23c224c5d4c900fd24fe04790a3026e3c34781861b212a532c783492d8db6193a48ec2b5073241fc3c548ff86361a6247cc6b9020a4bf23d3c3b124251e5e1d894ec8f17196c1a982c8862b0c5452a477f8cca0c5416b40d981b24d423bed3591f591bee3d5878a8def0dcc9694657ac8243dc2f3464d8c52532a320c145274515f6006810c8a7316d412692ef0bcd12761fc841c85471af424e4057834e015c02782a305d6069c16e80f30c72193421d80e511950af62578434854757bc62140f181ca27da02bc04f00ae192c31c85bb217614fc0d382dd0c9a0bac1518c330a4a03c421d89f701c630b2151c04f00ae00bc17581a7057a192c31c85bb217614fc16e864d01e210ec29c82a304aa03944fb89f90b822742151c0e5054514e601785bb0c8e18e417382dd263e41f419f850b0d361c4c37a83d501ca27fc5cd8cdd1a5a4a04657433f805e108a15ec04f274a015a151c5bb005e191c31c86fb13ee27e42df89fc80af069c027802f00ae024c6118c5f067e0fdc15e936d05463d7219fc04f012631bc027809318be069c8d88c2285471ee49b684dd0849015e02780930c7216ec32585370546069c0178c2318be321428f833f24ea314c29c907d00ae564a29ccc6b0b76191c31c82bb057231d437d86c916362dac1a18b78867f321431c85bb0c9614dc151804f005e0b7415d82b9067e0e2c1e68699087e323a19fc51f0d7a55f464642a38546088c02780930cad0af66298c8d18b210648f442a3834e013c15180931846482c62f42a3805e532a0f0c1f30371069e0d3804f253e192c31c82a303c214f4af792c7057a1dfc497802f0c02263215ed29f026e3212151d5b1009d078602782dd05d60ff40fe80ef00e5069e0178421005e069c027907d0c9a18e421a82a30c960ba417382dd05d60ff40f0853d057a323499188ff1a6203bca4d80e30a4627da15ec63905ba00bc1fe869d0c960ba41fc855920fa4a7c32382bd057e07bc09b8aaf159a019c03093d30bca1bdc2f142a3809e16ec151929f0ef90a8e01781a7009e41f42dd864b0c8e18e417482e705ba193415c95f316ee48b48a28f390a7e095421e869b0de60f54497855917be2f6c5ee8be116b21cbc32985672339081e09c920c834f069c68a804307f23d741f741e1809e57c40f8964a834f34a4209804f253e32b20b5c2bb057e122c9bd405785d601249a7404f809e2d9c633404f923a015c0b593c50c82013ca438d0282d705ac027c5bb0c96015c0278223032e18e429295fd0a7e0ff44b2416b85d2192c2ae8057032e18e4681948719fe14f429181a71315015e02b864705ce05ac67b81e119f63d749b683ed280a1c5c6828c9b083201e4ace81970c9618e4681853f0a4a16b45d68bbf099210120f0c057186a00bc31c82dd0c9a0bac7288435198203cc9c3416b840e30d202bc05719fe30d41fb833e80af065c32586390abe14f429196190abe0ba40cb82dd040200bc17382bb05722a4454580571a0616d4b0085e319ea0cec54d83d30eb61904566405785d2065c16e82012c3200bc56386011a09013e98b805718ce340c027808080af340c02781970c9618e416e82eb245a30d429f852501e203944ea404f805e08d41198c67006a452c0458423196e0514277953d19f100be017804f02d6015c67f81e11a0614e467082350466319c15180348a73013c0b5805719fe00bc11182b90afa06e40fc859d0b0e14e22bec04f00ae05ac67f802f04460af415c85910b1e15f40db80230a7330d4afc961b067f33dc103d1b11981015e0178223262e081c02b816b005e0cfc114822d18ca00cc67182a3809e00bc11186470c720b9c16e82bb05721894151433f840e015c0b5804f005e088c323863905ce0b7415d82b91a6233b46458625044a3724151c08b028a1bcc1ec838a840f015c017822f044e580c6764057805e088c98b802f00ae08bc1158dc923f234845b792dd1971015e10382a3009e00bc11182bd05720cfc0ea85910b3a161c0df8025184657e4b0d8c6f0062015c61144ad977e2ef438d85c6867f081c151804f005e088c2ff82bd0576) (ReplayFast.packedGroup 6 0x9400885310bae1af45f08a05180a32146448bf8980b13bcabb4a0597c22e8401180110a62175c3338dd70a2628125f0cbb71742008c01285310d7a301460a8d1d20a22f84a1a903c97c3002c2eb8be128ed305627791f91cde563473b4c0d88e2127a603c7cb1c9530166eb91f91aa923fe3ad88fe97f71a0400885d717f31034355848727652f8635683ee97bf2ab45edc52d0a624c1486a4bb78bb610725d6ce77286a39925d0cba10022175c2ed944908392e8e0f6822b07d12e862f085d70a62008c378800f2b3612148e84a7d826e3b32356c6830d5a29f25a2c31d16891d16354865f0e8a1bd2181c3030ca92e6e0c8824327ed2e5ea5c8b830276389a5c9c6610a6d2e464e8846316152e260978e46866b0cd47b748478cda4332422c8470e6621125c1cb83025604bc72a4b83a972388a5bcc48b2c7d2dde1b3833696eb15fc9e04399874e0e9405240c5818a0e643ba4b71874a0a841ec478786ee1e1a545c2a115151bee16486fb20e11eee39b829307851e563ca87ba96d712cc5b54b6d863a50b25b5c75d21e12da608083ad0ded0b4e1c182d296cf0c3c1ba83d08c2b17bc0d693370c292d96330903096bf11fc25d4b5ba50e029a5acc30f06ea0f4a5a9d10929a52d3e12a922c969b4a9c8bf45198a3215641f0801e96971404a584b1f8c3e179203dc07b2a8d2bde57b8b1e9637101c58d4b4583921e5a2e7c51f0b9d2d0e54493b2967b08bcaaa4b1b9636178a59dc1d91b992ce62918576966f156c87181d301452cd62da824b28210fb6341868107d92cce37893ec9663092c2da90a11636517a597c61b07ee107253fc12b14fd2cb6298909696573014603873317212ca604781ee8c331b9c30c85ea82e70b8c16f8172964f175c2064b2187162bac01a4af796422be438d8af696431c9c3908b26963f2cac57d873316512c6e2408f78834b0b140eb81a49633507c0df4af3849a2bca58bc40904c22c0657385e695ff02d40404af380220222574cae704ba4c0a573c6db0dda455256fc19304f250c256ed00723752b46056847726392b3e355913689c313849c84ac98b0e41ca562c3a702e52a961b894a09547038c2364aa19eaa2a849638da095434e9493a8eb4853f0a7c0514a9d845e4202038c04307f601c254dc22900692a468e885e6951f1d3c3884a8b862e07241004a87844602d471683351b9208948638f5e866b02d471683351ebe088c5438ead151649bc6cc4a8b844602d49168e2c950f452c0b380890116002c0a280a12a0e3e4a19ac0b5229238b20c7d48102cd02d61118227045e08ac19a8cd71b923d7c66a819115122a2c05a8023031e4fdc0df82cf22aa4b740b3939b065a07a42db87a70c9e02c4ab240b5866a08bc1158dc9044e3d7c54582231b3202d47c48f5f23f23e4c543800d01f22a0a546c14325c52a1ea479122816b2a1c20580b5001a01fc08a811f261e059a05aca8d0816560c544819119aa335c0df82cf016a193a546cd991f42077c8b38d9895172a2c1178335045637241138f5f1512335466b807f151a19b4327851527365772546c22f066a08ac6e482271ebe2a2c03f8a8919aa335c96e8167273616dc09c864f1f26199ca1f4a8b845e0cd41158dc923f23e4c24080b580fe045408f8167065a02d2544c5b9065e462a543d39b15052a1664a94bd1995209e01e912c8a27121c206433584464c5c2da88270456144c9d3853515064e6c19a8cc9276645549d54a8380fe29fe08f81668a27209c1118227045601fc08a8f5514fe144c333866f07220cb4ad245138066147403f85b5291a14f41968513294e50442ff861f1ec63d845418d8b03be4782541d3c51eae2a0634491c894ff088c2da861b2822262a496c61b0a5e24b42f34a7d885a4eca49fc41b1309209e49f8227044608ac413898ba3f23d6249fc223044e08ac413893f276a262a4c8c66b05a924fe8fc8f76904f16d498b85e928be1b643758f55199245540c891d1090a42820b3c99102ce209c111922c82cf24fc781882714fa3c041148f0f044a3c142da8d7502ce3c34111861b2822179c78486bd212a3c1c1fb947725e611bc9c04a7d904e088c863899094ef16d49d390d524da14c41d586f70bd126460b38f0d104e088c49f8f031c12089c117822b1e023c3c78285b50a62517c4c84167904e088c49f8f0314ee35d40b38f0f045e48b4704416794fe3c040c88827044629dc6ba893f1e0629f4704822b1e0a4fdc9d390d50756008c6598cb115023a2c13c91a3226a4e8406a8167292a0fe43f88f0b088e3c1a540c827044629fc7808a7d1c1224fc781822b1e0a064453b8d7527ee4e9c86a83ab04ca008c6598cb120f63c1c1ee93c521fa074406c82f894fb29dc53e4a7f927e3c0c53b8d75104e089c704822924723c3a53bc93f22da3c0a502c05101ca03b421d89e8904f281478688271e1e55547884a1bac4a05ba413c827143616d4126908f0bd2022c10f86f706564742413ca051e1a24fc78180811c1229dc8648f01292e076453f8205049a16d4847808b2c76209c10f8115028a10341b383731e1211bc536945314f23c4c39c849a94ff0204704923914ed29f691c8d7494ef02047048a05229203d2537d0af0d122b4a534c24d28612866238920d06b21262502ca19140a45247804a55877645d250cca191e1e)) (q (ReplayFast.packedGroup 6 0x4498688a98cc214f243bc56b106120ce43b88a8905320a4399883290ef229c39988648fab217c43b873310f11cee2048407063658741ea4285850a22bc456873310cd0e061c08895112e1cbc4494381870222bc39d88b287031cd439888ac853f0a7c3958737116d0a7e4588721115d0a16142886b0e5e21a2142c73d0e6e22ca0d2c38114760a145fc81a50c362ba43ea83e9034a102414f85e50a62179c856808119e233cc5738ba28fab0694574855f003a490c09b41a5850a06943ea8d5b1d0630dc51d47d5850a0e0451d8b7107d21f545808c15168630a260ac29f17461f825a1c285215a00bc1c08a3b07be2d0c8c38c14968742b48c38c4f168636ba580c28514763e948d88de88fab2dc41c0829f081230cc7d28d351a6e41a458087d498670a145b883e914760a7c2048c330bce02048c38ba3189e31345734c33850a2dc41f48381147630a68c38dec97f337b48d88fa896e30f741c0829f08120f8400b8b7120d204dc31185e7014658943fe90d720ee31ba5b8c3dd070228ec5b8862327b22cdc614906c96e30f741c083e1002e2dc40f780a301421ff4211907720da2bb42c84b71947609fc02b8bf900620a7ca4592511a822dc25fcc381050a0a7c6278ded0c46522c5b8cc3527590e06574809307012ba60d28a3b050a319a1c0ca3b050a06945b883811c6128ee0d283dd1cd628ec8268c3301260fa251dc3dd034a39ac7c68d1b1a320a7c20483df14760fa43ea90ad15ce3f2c5a185e894770f740d28e6b1f1a346c68c840907c228ec8d98839a52e4102142c1a507ba0a14735883907d230f41ee82851f1a069473588390faa346c68c83df17f22ba48264bf987ba0a140d28e6b10722dc688f83e894770a7c204947c90730f7414281a51cd60a7c51d47d597460fa414f883903d90a1614287d490730f5c41c4285834a0f84008801707ba0a141f490831fce1fb420d8bfb0ffa1ffc2b985670fbe43ec3fc4a3b802e0044841929f081200749ec81ef2916179c0f8927905650a1614f87ed0fc2106c3fe8291050a0a3c3f487e30fbe0c5c5b847d58faa326c6478423083e0ff47d28a3b016a0fa494f93d8947717fc66e8cdf080e28ec35e8ffd0b9e3ea23eacc9b191e0a7c204801d00220f7c20f83fd1f4a2fec5fc84350ce219a433685e9037e3ea47b187d5046a20ea64dd11b191d1f661ef83dd0ffe118c22e87d926d21fc2647c1a5191e326a64fc4131cf9323e0d28c8f1c0e2f7c2098e7d0a0a06946478e07082639f420387c0991f06941ef83dd255e39f42298f64853f1fbc21b81a524820a7c647814319373874a208e30991f0694920829f07c20f7c6488c8f0dba101c25d83dd0a0a114c1ee81a51cd614147b28e7c992f43e42f14c6f8b2241aa14fd241053d2bce2b3856910650a7e0d2829f0bfe0f8400b83dd15e6381c05180a1084641dc57685911d112bce579829f034a32f47444c679ab600c40d2918f1c610a7e63383e9053e1ff411186230c5206949ec8e831d0e55547444c6783da069413f83d7248257fc7184af383da088c0d283dd1cd64cbc7c6429f853e1ff20e5c1cb0ab916463fc85ed10050a7e00b829e870346c46ad41a595e6325c0d28011010e02249fe87e8834b06941c093df03d90e0685d83e907720f747c683812a8636720d2c381192e0fa42c881ed077206941168fa88b2300449ce41a587d20ee47d48d9d1ec614940d2438198ce48b48e38c9707d24ff4aff922d0b22097ca4391c7192e0fa41f08f631f4a0b141c0853d0cde1f922c8d22d048a164242bc849068e215a2c8d1c7245a325c9fe83e918de164407a8fa51fc20ee44314591a38e48b464b83e927fa326c16283390022005c1fe8f3900da01bc9ed8591109221341dc85251f51326e8e3922d192e4ff41f495ff1ec531be2af80f507023d8c7f283b9125e218a1c0c1d90a4631bc1c0882c992f00448444c89913a20b42b9889e98df0b14291884c98cf4e7c0f64c65802202241bd808698b71fa440083530fc9312653f807e987b42b47e54c37a5523a2261ac40904ae2c02574cb4315d130ce88f904c9853151c3fc4ad18b5a24bc2e4412182422b4260acc4f1bda2ba46d74c05815a4b625fcc87f17f222125fdc011002e4ffa5fcc3df07ba118c22e880b26d221f25f0c6670a6d2f7e21b87ee97b7088c0414a3b880e557a51cc2e322050cee51d833b06a628e25dbc6372b792e5e196824b26292d2e2988b971c2e4ed45a54b978a6251047154b4b9696176c2988c89190a4eb25a5c5311cb238ac0968b971cde4cac5a58e771d062e8630f9144972f14c472c8e2b172e13bc2858e83077a536a5cbc531191214b429a8c85237a12dc25d8b97174238049238e6507ba51dc9298e810ba210a420c849d09d24ac46aa4ba1828e577c5bc81630852436c929801b1a112e5e2988c890a5a14d464291bd096e3964715812d1cee14d485b80e309f214c423384471cca43f495b8d54955b094ca3e42bf857e02c49d94a0585c20b549db46ad940a176c2f085d7262e2ab4373800b28ee1ab45cb4a058a62281401183fe972f0fd434093ac955b176c2118ba10a1a28140118011001614c42eb85e1262e2fec20683ff09aa0fd2502c5db036628145db8aad0eb22f7a5c1cb97025a2e0a556ca05036614c42eb85db17b659245564a05976e) (ReplayFast.packedGroup 6 0x1cd4444846311191e16407881308ba20323bac40707be0f7422985c188ae035c275459d883e16742e0445b87be0f7406b845a8e97196c32988528e7701441ff473588c2117c44a47078ac650ba32ac3ab274d189e3a58617803a004400b801b0bdd16762ce87ec8c2b1ffc3f383090cea0e541a087948bdf1f64a0645c58392401c13e45279142218c44f942f1099143e061871910021fe43ff87f70fd21f8432983090b8a143c33a87a50a4d170603495308aff10241f087310cc206bc2f3853685430a8441f883b10790a8661985c30b82228214ec57f10020a742af81790c4e1ff438c827f0842165c2cf858b0fee1ffc3fc85bf0c2a185c3f187af05421efc3f483090ca90a762bf862707ba564c1ee83e10afe43ec3fc86270ffa07c414e85670ac21ffc39887f6853b4a7c2bf81f107ba0f8487d88010c4e1ff420480110bde0a743f080890bce170c09b8e7e8bdf1fe43fe80110fc617bc09b8e81255603d483385bf0fed189e204801d2aa515fe13f87df100205e431387ff061618ac3fe430b87ba17fc2b9857f0e760144210830b07fd15fe1f083dd038607143f190770ff10c2e4f987c50ee61f0c3d885730bfe194c18581790e32108c210919d0c2e14242df87f70afe16443aa92330fd21cd43f3462782f21c6413f87750abe189c3fe842308421d943a685890fd2200c38387f88eeb50643f287df003a004400b83dd0c561ff421083ff00d614ec33087f7037a53fa29fc3e10ca21964329853f113d1cee18581e321de27ca39ac305072a0d043dd47078d460e6c383473187c222a2368c40b25d50a161d482848d3f16d45cb451387be144a346c24514ed19ee33e92de8b4f09e4666434f86ae0d3a2c6c38716d5138618c942c88f31d84b1043d58cbe23fa1e0c36711f10e8e21684e082f31af40bc4381849652621b2c5a723510aa620a8478838f08949ab4179855206940bc81c7191e22d2154c0c3034a05e40e38381080e006c15493fd07ae1cc425d8c3506ca044487641c78fda106c0e340c5818a200a0e3c1a5038e1cbc3fe41c78ffe05e60bc86d101860c6c33e80c507c20f740e3873b07aa0b9c17683a907464554926885510ba15743288661068e21ec85f83f0838f030c18d80c506720f040e390bf0b12164c926869b0ca218cc1f883a9151d0fc645888371156228c42a85bf05fe067c37d43c1818a21ec61e80c282f3030c18d81a5018a05e461b83c082f305e406143c191621cd444c40c381861fa2062c0c51002069438d87fe856f13740b7429f861e0e8c1b183d4850b102420382f10746505a063c7230e3a22ca062c1a5018e0314443871d1105031e06381798d3e031443840c78dfe030c0d2886b10c21c74433841b10bd030e0d283b701861bfc3908861053e106c43c40c3834a0edc06187d50186069458083b708360a12061c0c3110e03161ef8c668187069439c868d018a030c5fc88931fba18cc88380c68187030c346817910da069439b8882818b1a340d280c5056e2bb414f841b10f50ade0d28739056d031e1e080c6818b1a340d28739018a0ade449942907e2031e15b888f0f0a031a1f8c1a511260f062cc8872856f1474415801d0022439c57481bd10960fc4448417987be198c3ba88210869031636880c4818f430c2c68a3a818b1a340d2873707c20f7c14f88431046136c1cb888b0cf6031c3c5889d218619844188edd21b60c140e18287102221640bc82b7068203141e0478b834a1cdc43a90bf1062493418281c310a2067c48e47858bba328a3bac3df09623222368c41b0fd91a360d287330ffd032e1da80ca838f2feca9840c3818649340d28733038e22141ef86710879071e08a840707be1a32061c359022a069439983b7080e0f841ef83dd115e124c25d84bd112e0a1445b88530f1a0ad417e865b016e201ca3f888d087619ec319866d1fba227c41a8397104a20a487f831d1066071c06187750f0a1f1c3c585250da21a94959885a8187030c0774825872e19ec17e82b5033e070c3c587850eea030c0638825076a500a457c1a50e721cdc21b888310fe21b620d887090c32fe4436886b0e3e218244bc40707be319c25e4893912622bc3a0889691271cdc39c88928f1b101c00d81110f1a043245bcba30e661c9c45b468d8d1a12f2354c67f0d5200bc8aa4cab87be10d2654c66b0d5e0dbc37a4ca387c219842c6853689b70f7c1ee84da991f102400e8c8f0435326e337853e991f102400e8fdd0d6a087a644c663086931be1f086610a7d20860d2840707be208425e8733103e319e331843a989b19a421d4b43881200745a1437986f2429a61ec31b186f0ea49848710907716fc41d4c3580223194044881785520f5a398c821103e1cc440b478d89be1e32619c89d0b8a22ba604cc09191130a61f0801d002203d429b82cf036d22d645a8c2911321c6c44b4c298e4a1cc445b48b5916622d438f8894982b16643f64bf997f222dc396889697f31ce4390889896032c04459873f112d0af633482bc974722d439088b296e30ed486b4b4386d20df410f4b018e661ce444a480790261ccc4034af388120074a9783d307460882574c3e107ba155226dc4db08a52b9e453856d113521de5798877115921162b085651061210633f86a922a91e2e17e878a906b21144204829905220d251dc3e1003a))) (q (q (ReplayFast.packedGroup 6 0xc3c15c80db053a0f841ee83d105de0bb41428fad0cde19942ae85a10395031e06d87df1002031406d81e3061e10243fe8289051e1f841ba92cd0bc60e5c1078dc90fce0d343ed94150fdd031606d87df018a1ffc0cf88010fca032c2af81790e3206f43fe828f0fc20a240f1820f0fce1a94af48605018e200c3aa8422837b067c06d87df0ffa0a3c3f082890fca20041a3820f0fcd067e06280db02eb1f7c40087fd06161ffa065c0c501b6032c604801d002206f40cf80328197031406d83e107ba20040bc82ff019605d406d81e30022005c0e2806b06320a7418283d1074a0a22182c37b060d05d6008808701b6032c38c81e3018a0f841ee84230eaa155440087fd0ffe1f9440183050b2205c43518e8123a657a2065c0c501b600440ba83070446032c0438081053a392c3fe87ff01b615cc3ef40cb81b605d4183829d009e03141f083dd022a0dec06181ab01962c5c5ed82ff1c95032e062817501b60c1c1bd80c30ee21dac1b8840707c2006c29b86330196044c26f92f08197031406181cb0ee21dac06d829d07c2005c1ee80cb01420cec17fc55505fd0cee1ee8ff91eda3ca493e8ecc860f10242f38c2882eb05d40e5430590021f941af87da82eb0a7401a80c501b60f841ee817505fe1564176914f18b50bfe43b882f114a15cc4534175853a00d41ee8c5b229e0bb480790e5229e0ea40ba41cb81b6004400b806b038b54c421040c581b603140e286610022005c037806b0b2614ea0e2c0c50842164ca9840c5818a036c00e8011037a10242f1829d033e0c0c7db419f81b6067a062c0db003a00440de84090bc6071419c829d03c60c6c88780c50eca072c9b980872a060bfc0cfc7df0fca067c3fb42ff8812178c17f8303872e200217fc40709d6005c00e801100363f5c401940d0593131c3ee41cb81b6007400881bd0812178c14e80890542072a0e2c80108120c0c21082ff0bc6108c277867d01b60a741f083df07ba05e43a6876503c6013c01a82c9060e193c328868f2a6201442aa83f1038a20b441788450b7e40320e2c30510ca212484581c4860b1a8c0bc8719060a0e6c3dd879b0f3a1f443d492f90d9a17b42df889a860f1024203912485ff164c39842c982f21c6441888511162219c17f865b0d460e6c1e1879f0f3a1e243d482c90d9a067c2dd8c6f1139078e3ef87fd05261fa20e2c3070cb60bfc0bc889b111e07143a6876503c60fc4431877b07361e7c3dd4307833e16fc7db430381b6007400881bd0cc2005c18184212a6214ec035430381b6007400881bd0b261082180c7fd0b861f82145c3e11935072e3f081ad9b923f1c9a39330835719f433f876a82eb16443fe40db81b603b423187fd08c620040ba81c9084206b40e583dd01b60ffc2af85970b3e0a2c18081970a1e06ac293865902f21c64183886510d2212483887a506050c1e32c83070676229c42983530df50cee32c81790e3219d4a1787c3109e1eac8384301832e0a840d5839d0b7e149a145c4630ffa118c21083dd01b60ffc2cf87ff02ea072414e80db04020bec4008463084205e41ee83ff0b3e10242cb85e30a7e072c3b583b30abe470c21185090e3219d414590bd0e2d0a2e3de87a902ea072414e80db04020c4416e880108c610840bc83dd07fe167c20485970bc614fc0e5876b0cfe157c38c83e107be19cc86d864f0d421fdc2df86cd10ae05e438c861481b7072c2318423100205e428481750392108414e83fd01b6080c16f831f0ed60a2ca4b8716851705d40e4829d08c610841fe80db04060c7c0d68423100205e428484090bc60c0419d828b11590c0618083978fee16fc3fe430187ba0f7c22990471eca4172145c33b114a158c44e40db88c6108403483fd03960f741ef8423100205e4284845302ea07240d691c30812007400b801b22920e5c145876b0cfe0ecc180821f05761ad4a7780db066e2e0c3ed430182f20e5c0cb84070036083c0d581af0602053c088439d914a219c456889d0e0e214219dcae70ac2159c44f43018e96383c0a688051036205440e88190676207c186839c8517065c00e80110516506485981bf0ca22e0c0a7820f100a206c40a881d10320cec180839d8b7e1bea1cbc01d0022090c1cb876b051650640df4397881248cc8c541cb88c620040bc8175039210848e1829d0812005c18b83a507a23194a3280a103960ff4101918b27362a245bb90ed0fb5072e204801d00220f741ff8a8b0b2e090c58c41ad87c20f7431340c7818e0e7435387cf257d05d6231817503960a7440088030fc61ff43fc81790e3a17c43e987ad0f7e06b43fb828b0ed61ffc2b392bf0fca0ae40d8866f27a20a145b3428b8b2a15fa0bac80102f205d43aa874f0c2d072e1f083dd039505d6400817908c61fa43f184db02ea0a2c3a6842285171f8c3fe828b072e1ffc184865302f21c6491987e706821e841e187f70f3e16043df87f90ace19d20bac29d0fd2118c3fe828b009e05e433f83e107be1c2c327866309be1f740ba87db19b21fba26dc80102f21cd426d466388c605e43b886630fdd136e3f187e908c61ff41458463053a0f747b38f6b0846136c7b2473588c64512313c58b0ab1118e400817908c6106c285843710e1167617182f30411118e0bc841f0b3a118c313877488c7118c983880b10fa117c43f44638f0a) (ReplayFast.packedGroup 6 0x1c6c495478d861e06e23a6c74d12d91e2ea0e84b68f130bf4a1547618ec21e2439b873d133d1e264ae872f12bd1e1687390c103710f161e289108efb4664ad096270e7e26823bdca3505791dd69cd81488e4f26644ce871b13350d5e06a94ee86970d2c1ab89488ae3256c2b8899a887310e4393873d0e562682393c9990e4e26723b0c99b13321ccc4ad43c5878a244a3adc0c728110f1648083c512050af6a3d82bd2c5225723aac913122a24423a7cad918222afa3a0ca4f14ba294452d434186821d023a6c96b0e3625ba3a5cb2b171e300c3908b8c8e8307b42b7d5a128f510e64ad895d0e462582145c28b0ae615bc4c743419286251c1a0835312810d3e3348438868758ac6008bff0e4e2e2a19ec33d15d60d3c5ae834316e50cf61db833d15d51cd6097849a8e63089c0ec824b11f51ca650d80a08e17054c0ac8f188e0f0b841e8409982b20262118c2311f6208ac7de42318462089c01a46a58d4a355229dc24b0a751bee0ec822527611b5609b8d428d9b0f5c47944bd85b219c437584bc8d7713c450c46b5a92e530c24886370a791a9635281d91a911aae0ee8fb68d530efc48146a7981615cc4ca40b3886202ca352d29326651a86a1a8dfe846f08dc11780348d3f04cc09890248d1712049d946878322035212ec25d28bd189e123923a8a3316cc31341cd839a1462229c42d08a5168634586870f1d0c162da824b275d07ee75c929f1b4907ae0f581fb060914ce2d0923a85ab0644122802103f206ec8a3853305aa281416f827d2a9a46548a9468f8162044a33fd3a51ac919d63448e9c8ce70dcc552466f815a54fa332c0f51775198e12685b5211e395a32cc24d0b6a423c5484651845208946e4464f88de0fc2313c48907e1186636481ec8c2f0f5c1de894e8c2b097430c45f1865a2b6a2f7d123222645922e1c1350f6916fe8178d508b434d542034581890a16022cac485080d16462da824b28bd16060a1869e8a37146c8de43bd8a7e0fa41de80348aff11fc1f845718e4226722b3caa1006915966ae914b1ac90b2609682c88ac30b1407180c08ab316d484e453f877258ba08ec135023a35ea29dc32f043d00460088b308a4f0044593450f80222d32275c011159d138e008944881ab004406a44df80221e9a26dc0110ef9036600880d8898f00444cb43eb80220faa25ac0111e65118e00894ce88b7004494e443d8022447221ac0110d55103600892a68813004492d4407802242820d4c01103510fc6008840c803f004400f432b865609ec10e43e189c61c521efc48b241e44ca1eec25d271d0f568f6813687a747b471543a995fe3d4a1ced3b92b5d0e5e9ae8d8e86ef121c87c415b82b64b3a19fd5a9043d0cee008922d08fe469c8a1433182ce452c6c74315a11e29a2185c5b515210c1e2238e2886070c0c7d34305a52a2d6a181c0931c5d0c0609e91c085ff16d411042ed8dca49044b442db8cda4622164c2c529c656e215ec7210e4e267a150c4c102b236a214ec44121f9074e2ed80f4839b00440e681d3003d0a2e4c6857113310a266f381d91b590a160088505081a458c8978fee83c7078c08c910a83c744440b341db94fe020a0e5c1db05b50716949900903be07747d941bd96262c442b28a70836b086c8699256834b08cc54d419fa2363c6a0bad32b1901036e06d90552006182482c40db81b64004300900481b718143079056818f0b8c8b740c58c1e181481940c3a21250b200bc65306124ab433a40118fde06f406387e917be030c00884b50fdd00465ef80c3080e1f6c25c8669002e069437486d5018a1f941a8833f002103160618bdf0daa1b8437483e107be0ae432782e5132100761c390f0802f005c3fa401b845a2a1a00bc0c70fd2030c3a0872d0ffa1aa44014011803a006c0088017281a030c20383e107be21043278803225e03146e240c782ea030c3f7866901b6004400e8017003632ac257940d018e067c16f8af2818f007400d8011002e031c061419f82ea030c3f7866901b606941e982dd063621043ff8725100505d65a180c281b700440cf80870186101c1f0801d07be005c00d827f02ea1d7c3a48761079a015c3f7940d10061f6c3fe8669018a06d43278681225e036a0dac40700361abc36a81111c1d05d613f80c300ae1fbc3348841100605d40da87f4837b030c1ef82bc836b030c1ef82bd0fdd06ae3af8816833f030c1ef87ef0cd212d421e417986321e5a0bac1a501861c9439487ff0ffa30541ea40db8b2234aa062c0c50591031e3b0875b0bdd030e06d8011002e031c035806f018605d42cc94070fdd05d63ff817501b6031c00e801b0022005ca06806b281e11743f8417581b6004400b80c700de106c06140cb8a46149480640c7818620040bc86252a621fb2062c4c1098a116c3f840c3818a05d406185bb060606d414540c3853a031406380cb0186108c28483dd07be114c204819f0cde19c42f18ffb2a6a402a0cfc0cb01860f7c8e184350fdd05d606580c32386108c28484210356031c06282b901b60a74204840707c200441ef80890bce05d43b586651fe2193c18a82a10d760cc40cf41758196030c21180c701b61d340ba419f9ede393480590031e824a42065c409018a032c1ba85e706c6006c203837702223194063829d10020c043ed8f6f1c9a046479540cb818a)) (q (ReplayFast.packedGroup 6 0x22366f983fd07ee351c9a98074911701cc444c041007e4f5c1b244cb8832132a43ac87509d1221e08a8c04910739242098e4490ff039405d48659a861a846fd48199a9e104c6a944018802389c7c88ea710ca364c43f8f831d4e47ec40c8f6890ff1f2c93b8f6921763d62432c86527163e0a432c7cb258e3da2200c86508023aac235d1df1b2d1006432846b080221fc750916d1abd21fe43f91fb10fe220c4438d8b27e60eaa443c6090ff21a2412685b51b3a22163729452910747ec3048d992aaa08b4a828d8f27e6362a43fd1df1b19100613f840090cb11ac9dd8167271621947c38eab02b655c47cc486588d60084846938b258e48b4111886510fe1f2caaa8eac90ff16947c44865a71621947b3446b9be611ac8ef8d4690db458c40a446b9be638ac2358e210f96389402193c507f221b41f7487da8d20faa436c5431be638841338609083221c470f95411c5a1fbc5a38b3f0c3e449c7188689169111ae43683f9290640e4235486d90da389243dd1df1a9521e63e58e6490ef47b47334829a3da38da412c60723b5206685d82a71b263a9c7c890a31eb10a9e010922d28da0a9c848436186ba0d8440c461987f251d481c8fd4880310046c68f6d1d42039401588251ede432430c4825aaaa088c86386198c320162200c4010f0b188c29cc53921351006a4190bb263e03d4a2384011f423dec7d280330af7180c412440181da520c85d931f080213bc2bd80e513da11b420d8689141218047d4457b9b3218042bd4401a90642ec98f84230bfe15ec07289f7287213ac50587990d1210040b3457b9b32363c6c585ad105111ae7158e310c0e1a24716851f2aaa088c2ba857b0a864f146a380ed01ca0774235846d1c3e110427787850cf2211c505487596e2139a439c6091c6e148c0ec81c70af6394c2da86890de2092ca298e6a90e3148ca74486d87a637ca435d1ed24ce37fa434cdfd1cde47b473048678b5a180411985c890cb21947b6931f21763dec0198fa11d56104c1198f9915a217fc83e486590ca47b47504865a63e42ec43291ed1d592196aaa92a9044648b46c582331b1d09b687484110c02151c2d685f5073e494401b803b04d91856298861490c7101c2428e16836f0db434c81b690c34f3c170946490bf2bfc7b8485d844e03e478e4561826a158242dd2a51eb1202e01a880b07d11e66242879890b30554533485784aa478a09dc2330276204242ac023032209e45cd84de90a7456c0b348518d82546a3fec7fd1c89213e99c8bd285ab4fcc122c021048a4fc416a484d803608a47aa4799828212ea384c7990e11212e78a95c11f650b5e31882d690930f6c9319230908b05a413d91049087092453945a78322169c121950f27d1210688b80f8907f122c1f8483d99d60fc241dc20514e920de21693ee906b09fc9498205121d20ce72a82251c7115f60a084850afa4b12026c24d00990046125859100222b7c9184831a4c23512026c5b5002a013410f9271286105762da815c87574e9c86a8407075649123ebc7d7030520be35e8498905b304c6a6482ba8823512094c0e313a10476094811d1b1d20a61199202904b1b0c119956e9047452c6bc4821a236352a40fd4411af120761fa858507dd19b61f88481087618d4336923c903750d4734481981ca030240bd1f31e311ed621b8ba886ef14642ac8377080d187630e87b48c431b9431083b0902b4774a2a8a948ddb445c9a584548d7304ac7ac46b782a63c621f9c68307e504a609a812902cd18660ee8f52821b445c22a848d021917f638185fc876316d4ac441938d6e064a182c6c10c310656245840683271ae41f84019ac02092c2da8305065a087c00c8193032a09f4a3282f105be0ec4ab286ed27d617a2409c5b5049a179c35e84a090231b24407c525093e100c2e64479962a28bc57a84791645203688f8dc890171b0c3629002900f08ac1178dc8900b10a425b4803a6862f32400d11f207d1ffe23b8e148ffb45046e4822f1ca51fe629181d90af50a6611582988fef42e492690c1215e4d923fac4472b651fc686a87ef8caa50123f6c2372aa901c601180708fd329fc98d47e788ee11c479d41a38a8e111c5f940bd827e00d2003c1a3000e02f21f9c68107e51f968fb83268fc7038c45d407183f201c23f0c13b093d10be216842f0221132e26591fe8f9303940718d9889971f2426592c88fbf4a848d046a5a5261a923eec20511f51f6e2238bf08fb333ac1fa47758eea053a3eac12d135105ce0b9942c8fa713e45da47d18426083caf583f087f70fec7df47cfa7960faa3e3ca7f1ce6048c70d47c5ac821c3c359c6b307e11f0e25985ea8f7f04bc91147bda1e62e7a3ddd53d1af11ed612085328f6348cc86e95ac8f571eac3b047afa15e2e7a3d6cb91160d1eae87b8438868758ac1a187ab0e7e1cb460e47ab868658ac5ce872517311ea62da82470bcd1a6632a96388c671c5438782df0c661a623d3d4bd2aa11e9627f8aa285134a4c144428588fe0a120f1c07d03c5005e39980168d3f1a7ca5b4785a15e1e1216dc68305b50cfe205833e84eb0ba413a4487890e4a2a29dc5b90a7506ae1be81aa8f4314a4496479f805e3ff2339c67323290046b00801084eb0bcc13a479d8cda59123cac2e505ea08220f3c02305e60b840f393b71f5a48123c7c9271252) (q (ReplayFast.packedGroup 6 0x49d49a98d4f08b647546a9426f87da37d46a18e0301ce1f046ff886504de18a41fb915f1c0e180c381888326ce1c545e4426f87da37d470187c11bfe16b462b8e010a42555411182331bf252b4abe826f1be11f066a180e70f8238043148e5107ee20b68d88dfa8f834e546a143ed87da1f04416888d8c520fdc8af92751aae354c6ad86030e0603b407188838f8a2842416c3ed24ea35546138d571a92354c29085ad2aaa088c119882d295a55f46a2826f8d7a09ba3e0c3ed24ea20621f6c3ed0f8221ae31483f71ca11f06282847f225e1f0493a8d551aae066c2908ad1044608cc416957d0d7a09bc41547c1a4ea35221f6d3530a0a11fc3e0918f1a9d066e6aa86011aad02e620080b903360ff41f68df710d621f630d8e511bfe457c70383bf0c161c0c5bf951f179121ae1f687839bee380c9528df488d318942858bec87db066c1fe84690c3639443c190fd278a0fb47ae886a8f07066c234887d07fa186c728878290fb0ff430d804f18d21f0c439d3c510d71544433c5b5080e4d5491e47c39ca2220a234c19b08d21f0c133841907fa4f148af854310523a1c30588632c8e39e2431c41904ce15fc2d585f8905316b4a2e47c388d2066c1fe93970f071f2c3a1d6471cc511a620c819b07fa3934719874321fa4f148af84410a860fa430185030a4a16b4071957f0bea1c6c23447439c8a104cab88e488337066c6fb8df51c0218240ec92a51c061d0c24ece011bf6499c22d8dfe8337072c24e819a8d7f43f49e283f9279621f224ec49d2882218a24ec49d0c12099c35f81d910e61d0e9e2854316711afe71b93c507f2038ca208e0b090a51dcaf38ceb0332275a24ece4501c643f4220846709de140c24e861f07d1066e0e586bf278a0fe42a1819b0066392c9528e7e833710640cd860904ce21c4aa08e3e833703d47268e330196038c2d6860113da066c9a68ba88d7f391471b92a51ccd0e7ea3683f9083e142c316426d83b2099c3048229052d08f620987cb08b639220e5d1ed180d02e6200823d203a37d435f80b91bf5070e2918547082216b4300826d21d249442bb85f50f060e7c0e1803903951afe70093c528da0fe4a418a370c463af470380f527c102e60718e0124a221ac92f9441000611fc28284411be202e4a4188752ab237e22d1c50516bd15ee87e93c507f24f2c9cb83ea847b407411e42a186ca0c842d1423d880215ec11e862328da55a473186230c4216d41d88e6b09c60a8211ec743047a43f41fc80f5272e445c07c87c31d7a25922bdc57b0c460904ac085b507621bac7ef81b48af710042bd86bf0d8d1f0e73b92251c2d08f63c8823d1cca38dc6388e670a42510470893bd04dd1e463118b348af700dc92894410af6385a3a1c74321fa0fe420f844109de542a0cdc5c916c6066c2bb47439e3639947338e3710ce394a363d1ed1cfd1afe01b83e308fa49446438c830136396223ec8290065026e11985250b5a106403c80370826564436386bf080a4d8499284450a9649ec3c8809b02a611f2164c233059115ee371933f277d0e9e381874284df0cb40a186e3277e03e41c8838f074e09bc05793e48803100400387c31d4e45242bd8f691eb247ec6c98021254a42347c9439d87fa0e745b0457b8c9a18a47c184370af609545a7808b1b26045409f885381ca214a2bdd0bb1eb23ddc162857b1f264c8c6c980ed01ca276c92c95808af7104c2bd8f8f228a3e5a445cdd50826373a3e1c0071c4d056e8fd8d50800f1004446815b000d14e628291ad09d62d7a0adc3f722be396c32680ed02b63a846af8eb101ca182c4f7861b1d5a4a9474f93f30a723a8a0adc3f707da457c72d864d11161f14448815b27e6223c30d92f304be49b429887c282b71f140ad861b23f630b46ce8d950c161c0c5f485b50cd9056e0ad860b0c0a3ea2448c0ed1b1a0fa407295e11ed5222e8af85051ca24bcc2ff888a911f223c8fd8d98911f47ec6ce8d8f0a73006cacc415ba3f614e2003c88d000e056c7508ea5111e4e5c75484471122357c07680e513d640ec03b48918042423475685ad0c0a53549af8e9e911f0ff4aa18d5e8cd346b45af8669216e21d20adc88f272e22444479397238e48b49dd81150446059c0ad84250962258a0adc5ff0c36056ca2d80dd22b5056e44a889702b63e249528f56912f3e6ca7c8f5a912b3d9c0ad8f6a911f0ff4447907d112322448fd8f6708263daa448cd9108263652447c3fd0bfe189430d888ba29214e48fd8f5307d23dbc2bd8525006a55ac0a28223011514e66c58d992a0a3632003c88d217618a498f907d000e3a947548e9f1d4614e421290390a163ab42bd8eb08a730ff4a1a8d5e800f18a483e853910fe40e4003487f8c5200840fe888b210514e6314907d07fa14e4003d31f217621fc6c88f891eae3dd40728233058a1494003487fa63e42ec4478d991b9221fc8e78166911f223c98f84130a4a36546e280e504660b14003488f88263d6a446cc5f18c622344478e2d0c36457c71888950c161874710488f911a37cc447915f1c62180c4488d470056225431490991c4122567188e511c52224e3e2951c912316b420c93c50a86407471082670bf1223e6f98e25006e223c03a8d46911f38946f9888d111e1f2c710488f9c4a07f43148073272e1094add8e290a16111c71886031761) (ReplayFast.packedGroup 6 0x8ec6b68ed71d2e039c1b2423ba58e08ec07a8a2b263e03b48e7826d01ce07744e289ed290642fc50586890cea07b41b2c11b22b509b66b7867f0466082a11dd2c71ac2039c98f8aa1025a473c8ad8e8c841718045684061a58e473c98f80ed00c203d411f820b047649d46f2423b8476039c91b88d08477371c49780e304662752105c20b24ea51046c2420b8a422484119815b01ce23420add4411af5018611f808b028249d4020d4411aed00fe20080611bfa026401f804124ea16fa020c0611bfa02642008e6f008247b473092751aa2008c05fc3f921fa1f3c9e2404180c237f404c803f243e10040208e470f9639840ad83f9278a1fbc4994041817e094c3118e6f004607c4a3a823b155e082c28e87f7159900fe0308dfd1ce200fc72391fb1aa2181413385ad08321f2c73093c50a8617e201fc061013231d46fe8c79080209b40f9862923be35440119475210a0ff484183851cc2516c2128041007e39b422395bb0a1a0f1c1b2815914ca0ac434a84de870b18a40f9802328ea42141fe908328b61094020850906ca4df43498edc84db01846fe8401017e018404c947510d102660308dfd08020264723826d070a591c73643859bfa391c3e58e610b6a0244709835d82a64b22136ce39254a39c204cc0611bfa100404c826d0a5602fa136c0610c4637f42008e6f017e51b499e423b8c4651b45578e611cea181c540409980c237f42008099203a02fe93a8d50813339bc71c80992146354204cce391ce239bc290860104fe026405f8e6107f2199205fcc7318ee070a04cce391ce239bc29086010c5639d434491c91cc24f141fc8a3701ea2ef2030c4010132018405f826d1a8608ec1ae86211c010d766a18df706af039c8b5426d80c202fc11d826c8553187c8e1429f89f2182414f423b817e066e3c883aa817f01840cd8d4301ce02fc6fb823b1bfe0aa48d88dfb07ee556c70382ab8f8a4f32154d16b1c0108ee6a18df701ce14148b58e012ab6381c1df850312aa233c0f2ca392bc902fe0cd8e0303ca37fc05f8629055637ec1fb915f1c0e180c44940bf833607946ff8e030b5a01846a180e71c021804854851f295a55f46f886bd06c228746fc80bf1c0d0796030819b1a86039c0f286291ca20fdca278dfa83cb14140cd8e0300c2350c0738e010a3e55f435e8b5f022a4ada0cdc061033607948ef8d4b2c8e354a0f2d07d0bfe07948fd887a83cb10646ab8d4b0b5a099c2fd92c90dfe05449f1419b86ae01840f2888d23be07940308d550336354c27c8d570b5a3094610841900f2038c23384050992110c22482a90bea17ec23685450a9209ac2d041e586ae21ac1ab835d0056141423f841923d2025c0a88c5904ca44e42748451089a141423f912f0476454c28792b5075e1b840f2928d0f16211c8ec435d80c214146aa8d570a3e038ca2095551a8a55f435e8b5f2ab204546a6835d01810d5e030835726a601d440c435780c24d4cab880751a9d072ea0c85411529069e5cf80d9867a07b2030c1a700c20ff40e58df710fa01841fd81cb1bf60364155d50d1bfd036603081f907fa008c06c41cb80c240bc03081cb278a43f41fe82ab0f6e150c72885ff10c50aae03081cb21fa0ff40d3915f08820fa411ec5032a15072e03083fd034e08f40e5426f8a16438206cd15f0a0a11fc0c8840d07e21b4406c8457220218dc94691ad0dea0e141c38a94847b08f43e5826e847b099c2828e5122be41ec73583bf0a062df44308b40839701841fe81a71c8a1f0c31283e92ae24d6c7244061834e008c03081cb0d7e12720e5c39f1c0237ec6fb95091c050186011857b00c2069c0e5823c853f0efc34483a6847b08f43a18e448397116c030c1a7073e069c030907d039501860d380610397072c722826f9cce132c731406180c221e47254061a72e00bc316850b08fe44bc01191ed1c8a399c133851f0322458c1f8855504de01849e980d309ce13a41da835684df06ec1088939172609ba0ddc191152a51540dd426f927623f42b5893c834f008c0f8947504de069c31182532ad20acc1059483218a547c150829f1bf637fc60c8e0685432d2cac0429fa3da398c4128e6a834f09bca3a81f10046069c7008e031bf6151c2d686010822555411190e90bea082c13282ad055618ac8628e070a061a243818bfd0a0a37fa0d3c1a704df51d40f8802307fa18a4841945b00820a820d3c1a728ea09bc31580230fee07c401193c70476205454a86430a2a1c3c8168ca9053e0af464f8e6a84df07c4011847f0171069e13f81a703e2008c11d8191102a2a5415982ad0c7a0c3c26d83a5240902e611d886c8133100405c826f01320fb46a1861d0c4351cc416461d9a8637d46fb81d7040a38049548609120a37ec41a9469083637fc27c890887db09bc04c826da4ea352c13387cb1a9e51a42038d53090a20c204cc26f0f0649d420c8d571a963524133826d1aaa0fb41fb93970132354a1f6c7cb1a9d09be137862307da350c073861d1bf618841fb8e5122be37fc70387031a86315c62980ed00ee27c4b20866c8c430fb41378d430c3a37ec073862328d218846ff8df51a8638040ee8e070c0e1a243818883219e42e4569461d88b61a821f6d27504de308c613861d07da51a431180e30c4235546a98d5b0c0e1a24381888326ce42e438a8c1c87db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c004809909fe124c2b385bb28d611f41d494b3190e320c732849b0942038c8b480c10ac21e94992847508e602ac16182c7002e15342a581870c5e055c3c943a9a3da038c9958a4507522abc7354567811e026424985670d8e18647334567811e02642498437001213fc07a8f1b17aa159ca59920d1cee15242848e828acf3c6c07a84370c023f5420d8bdc8a8b0ff431490831112516a153c2a70a8915563008bdc8a9304bc961454587fa21fa2a0c0e5148914c62da824724a900ae2d68419102e14940928477296a1f9c01592512126574409d8f4503aa3d2c6e2862910ad02fe01183fb017d14861fe945a89b716d4126908f2439135630d84cb8a62189a264c5b5081a20fc1ea449d80a220d200cd3b50031025eaf78096846708cc408449780461fda236c40f27f50f5612393f484eb0b8413a4341891a4e12180c76d068109ae3d0909684d3182459d4241a00247b47fa420b9ff647b4806420790ee39fa06fc419240102ee4c7943b1301015623884f10601002605d80df00aa47e47ac80090995015606f8055007e38a423884131c4a0494a398e2c824b10648ff40df80aa02ec24b820b01be13244c540df8416037c8fc84cb0c4651b41ea40df9eb2081c7ad40918b6a5604120884880ab02ec048805501be186c0048125084613bc24e41259ed247ec3e58d931f0616d459790fd09aa0fc206fc41901be0024074846d074a3dba074cf93223e3da206fcf5f223e024c7a94055812200fc6318c5f024a351c8fd8e2100aa38b404bd5810b6a103428990f880ab00ac62e8c610982106403c85ad080a11dc8f4809700aa09a413580e901bd049670f803f0122049471683fd25e613bc30d8c5f18c616d4206851307e243e4237882f0bc504961fe92a50a4a388431484252ba25732048c0bb092e0494048820b0993132426d8f6d23f6365a26dd0ad21463632264c1370c46132485195d71b1e560412085b50702032420444c9a146364a048c0bb092e049410584c9099602447b683a5816a47c2048d0ad23da3d9c2da83f9278a02449c1854303c60fa41d28082899742b47b444c98c4651ac21184ef07aa1276970819502cd0f561ea8f82824b00cc8f68f5704162bfc7a9946b0249082e0f7820a892f02ec70f8e2b23da389424b90a31a8d125e71593c50a861864710860910e111b62d682350a4a125a235cd5b088e182cad944519b6a112688f8dd88887181c344870313324c2c4ce43ed946e260a1dacd532552398a1d4d1ed1cc50e9e78d8974874b181c34485788417082c19acfa1223e3db2105d447074a42b47b78235041502ee8ef8493000e0cd405d8aff1b1902ee249800701760cd41d490ad07fa0e9c30d8e51009e33147b5841310e63d9a1d3caff23a63dba1d2cf53153a3d7a1cbca7f11c50cd605d84930012001a05dd1df0926001c05d83351b1642b46c64335817611ac1d280bb024a428c0928493000e1e441cb423f8e06236a092d1df1b1502ee249800701760ea40928aff1ed904962498007215a124c003935d006a47b47b393c5024a082c0ed80191edd04961ed8223046a0cd4a1890b10b2102ee09280bb0b020e9205dc0bb0926001c1d281370c4651b49ae823e824b04943c883a5892607bc00341258176124c003816703de188ca368137024a08fe8f68f74817700cc249800727b251b48f68f5680c3100401f83a700c2473c07680bb047e452c0768443090a05041da92a5080e372211fd14b0282110c1f640bba3be038c0a08d9f04ce452c6cf8da1077204b44d589a728ca0e94383406180820e9c07680bb00c249d440f835d259205649528d8108b63612030c23f23f6018211fcd9f06ba35da05dc62920fa4c7c05d415b81c61c2c45d40bb82da09fc11f92210116045405d815b01ce4a0445d88bf1b8a054c1198f4682b7038cae9815a8177038c2b380bb25021adc45d40bb817635da221c2d90cd619c4a6e43ed806a0ed607187d4874f010472d83fd238e48b49dd887f272e0514126816d074e0ed41f68f4711e90fb60a988f4876b0e7cb238dc4874f0e9c4258fae873f099c30291508083452402043618a3e55541b0957c84db08b4855409b822a4aea030d44123be35e2020c0610082026c102826d00663b346b681d7070f039c07688bc84db026c102826d070e076407680e311790e1e136809b040a358c07381dd0a4603b44e2836501ea190401a426d8136358475980e72526016a04dc021013600cc76692a5211a3bd204dc021238e48b42bd81450446026c1d3826d06ca3b4a136c26d211a28aa136c54703b218242bb409baaaa423475f404180c2026c020803304da47ec1c3824d0b6a03b407194411b0612148a5959b1b8e08944e74387a3f64a946f24041873e01041da87cb23f619041c3848506ca515c6e0438786ca056a020c39f070e47ec2ca8040873f081407a839f07da0764a2643ed873e0ed61d390a32296207a1d3c36500690e7e1c3839f23f6452c020439fa4ea36ac6d0822d0b490e1e93a8d9e81370084846809a86cb038caea409b804201848e3922d277615ec0a2822306ca00cc04d92a528823d3204dcd0119fa40347fc809b00690d961b2838704ce182414bc1d9052d0e1e8f6820b1ff50d961b287cb0b4a3f221b2d5551f6d09b693a8db88477054c0c140618f0a0184963931f239e) (ReplayFast.packedGroup 6 0x23c0048493083201e40c2806102ce05248768477086e090412d8243145a037c5434241803647f41204061a3be00640c2820b011e00242498017086e018413387cb1f11099e00c808f0012477c0c2820b092610dc00b8061223e1f2c7124241a93a38b2030c02304ce064404793c521fa0fac120825b04860cb45cd84c700c1096e4068e2284830ce400d814f170628b4518820f280a05943bc420b9a8e447c6cc4185802e00648fc8e2080c306449e2807103350066105825b003206148ef824d00c248b4a208d7e80c3082c12d807d0032061404780410d1a0182105c25b00fa09040c2820b0032477c2da824d107e48b4b238dd484b70064047825a84830064047803f030a01840a0926c84170064047911b007e061412685b523be005c9168db507a62cb40304019811e005c00c82670415006627f818523be005c120824d003248b43dd4019830a090412685b5002e124c21b84ff011e006401a8135107e48b407680e3102627d430f850c848309042498017030a023c00c82c79706053cb1e4245849658042da93c507f2010c87e83f328ae10b413583db2862306ca024241802e4a5c9948e0c8317091449b85090779061600b808f058e01f412084930082018416a91df030a062c1638241092601f4047806106ba53846c2439f877213fca6d42c7811e0904249825ba23600fa122c937126214241eb418b802e023c0c5807d0482124c020806127e609140c2818b011e0904249839f23be01f403093f3288253846bd4241830a099c00b808f086e038c23a418b830a023c0c58493223e00fa0c5c18504ce477c00b8419011e090401f87cb03161142120c18504ce005c047820b81c611f20c5c8011052150c9e24185a3be005c0c2818b1b76082c9dd94f28417005c0c2818b23be36ec8e3900309fe4ca4795813f27164caca8d820b2016202c1fe82a08317061403e8017011e062c249804100c20b540c2818b002e124c03e808f00c2477ca70881e831706148ef8017031636d49c5922d238e3fd412082232a1a0ff4a208fff1e4a0a8409f83e9101655b20c5c12f09fe005ca6c8185086e477c906818b058e48b412d932d00690b1e27f8db71af203b4b1880e3006a27d436485090df227f20c5c0170b5a13fca6c91df03160264204418b886e35e40768d9f01c614944d7813f075106160478185092600fc0958185011e124c03f803e830b005c0478437223600fc7268b8909fe038c23980df1c9238340c28e33031607a4132847c8317053c01a8a43058e29220c2c017011e00fc06f8e0d08e6392424585ad01c613fc29283a91fd6062c0c2448787fa457a23ec493086e11d649a83c9119511ce0978bf688134e7c01a43d3808236d21e4c19904fa0bbca7b43a9806a069436485cc8663181405c42c78a121be2150c62523d5093e2458206847304c45704219a47e51da103d5810a4e0ec20c5c0a91e5d005e00b911b0315066e10f8ceb0431062e00b819b031601f404792490011066e00b808f026e005c03e808f0012062c129827f00ae16d43118aad0d7a081ca3a94771862066c23781571b2629fc24f42078abe005c03e808f0012062c12995810b6a2ab435681cb0a6a02443118207086e47b46c88f8303e204e41e482b30f0e2a52103c01700fa023c0cd800883172ca400b4157891a123c9d992e680a7039402989d0824b03b405c4017802e039489d801681732354055c8c90836233a00bc0b9011e005c85d803f015613fc249819704fe10dc07680e3025e26bc0a78339049e27440928d570472188ca55849b0f0227e46aa84750f9a546c0608607266904960478017217600fc05584ff017203b4249843701c627d4097920d1aa614244288d5a8173005ca3a80ab011e42ec01f812501724ca40ab82a0824b51d40f880230a8902e600b94752176081c00b85ad03e2008c20c8079080a11bc05c40ab802e42ec6a394751c4a104c714838507a5026627f932c812f065c015c12f01c613fca8d80c10d821b240b887a4802f02ac2af862901321934153818b012e13fc00b8259011604544094017858e005c27f8493024a536423882c3265a0cc412a808b027e00ac8a28d8886635514aba42c7892610dc07680e31b56368c4fc84130c060cc46d34097854e19343148c311b22362c2098d95228a367416180971b310b0e29295d08317026405582a701da1934314808f080201846d2843701c651044fc8d7f03160964045813f06ca370a0c5cdd91116180c8a28ddc8133023c04c8493001213fc055855f086e40746a480ed01c627d400b812f0a9248346ad85091aa5061e80b81ec802f04bc07184ff0936546c0608475058a1e9400b818a815709fc02b80ab030e124c21b92c70586096431192ab0116003408a82c709fe204a198d1451b5d0b1e9068c311b16365c6ca852323da45146c884091b3a121c303868924ba2f743308be6858703b4249843701ea0b0c27f83310752379407182c6875303b429189f717aa2ea43e4841b0aa90cc607a80e31b560b1e49789f6858710646cc8d8b0b5a04ec8f98330830f02ac047840100c210dc96380ed1bae3694071852306ca51044fb8dc31afe578c07a4157a3da384431184ff2b020e041d88e530d7a04d425040ab811e002404c84ff092610dc0558d5501da038c99589f51aa614245228d5a8157)) (q (ReplayFast.packedGroup 6 0x3d0a08dc009204a03ec79b40cf873e00246ed928120a5030e00c80c3077201c402e827f01c610dcae5875b12a1030e02e8009019e01c402e8009204a13fc0318019238e04549c5901b01c611cc96785af1b8a05440c3848b09d2233ca3f897280e3006402e8071018605641dc80e323be00246c381530236060a0acc009019f49d46e540c380e2018c02e8019090a050406185a30a72038c07680cf0772043409689aa821b14143a480bd09cd033e00491df1b95030e038806300ba006413f808f01c603b406183b9025a05044d583d7018e464c285810d0f3226cc4d8942508ba26d2061c00900e2038c02e913b1b9501c603180092776033c047801904fe017403193bb02b241f49cb83fd0c5a05cc23f83f10b5601c41dc922d044600240c5815311e6030c07188c6831742ac7a7417396a61d4c9f141598032017403193bb00e20ee413f8009011e05b414e88f30eb61f8a038c00928823cda031c01900ba056403180090d3e0a1a031c06300e105660ac801904fe018c02e80091ab2397407383b9250239ec28281730a063a24aad916b1d0105ce4aa9171119d018e00c805d00c6062c0048e5d077208ea031c05d00c605cc5c1814f015f038c05741738012017400c80630482062c0b94287900e020a0b9c83f1cba0ee42d580e3025a0a1c28181731d110a1e7428e5d045a141413f89d3136627949fe8173890e05ca120c00904820564742424180ba0064004824109f237148d58e7a8483017400c818b00ba0064004952b1cb9018e02e8063058d056602e818b0031018e02e80190012018c0ac883f272e16ac1fe81730317201ca0541739d0a39741368e8082b313e413f875b1b8a41841dc822d122e098c05f8191004656ec2638953064211744ae4063803209fc02e875b011e0f24031850503164e5c4aa8069050e2422031c05d0032023c0b9806302b254ac6e2406384fe23dc285853f0d99017612080e32b96090402e8063273e03b2141c12f022e3d0a031c00900c502be21b89ae80c71f1c0a4963c80bb452c12080e32b96002400c8241073a023c13f83c9015e0b54b1e848b086e03b44a8893505060a1c48d890706e2018c034805d22ee537c88c40af89c2502405783de873b452c120839d01c6572a1cec0090482006416a827f011e0f245fb800920c239ec8e981e91fb10b56095812f1ce50906120814505aa097e23f825e85ab0b541208145238e0d76076800901c6023c17ac16d053a22ea16ad14b04830b54120801904fe09bc17a833584de050c242825a85eb28e40478ac50dc5090612082d5a2360024adb42c9a23600241338e1b0f4639ea11dc00904ce038c11d8e1a853b054c0ac8f4884cf04ac08b8e1a848300640048241077e09bc88d8e8884b7141433442418286121407182410256096c12fc5050b461ba405e887484b7002473d84f902b20622120c14311c105360a68e0f11c1082e13f8237045a35320adc917123e4ae449440e98a0602e2060c503235d02f68d68dbf0b4501869cf814a806f076429189c4803300dc00c8061001202f48ef8dbc817b00249dd94fc80c3018400cc037003202f485d931f239e520c0608538817b006401b8009011e03a485d931f239e03b40b6815b017a49d46f540e9a176471c98f93bb0183045406040cfa8823d42060c00901c6456c0608f37058a3c7a00cc0372236033c004801924ea356200cc0091d0a141480e94831d023a2428f85030d120062067c0091cf6002493a8d5909f2104ca85829d1cd102f6292927528820b246bd4037a236002401b9013200a393c00492751b7a471c27f93292a363cb436480bc806f446c00480cf006e446c06792c722360024742800909fe03a43df8e7a81d313fca8d86bd0d921b0472e8e890c5614241e687710d0a1e92067c0cf01d203b485d820b1b4a51046bf836517b2370a105c43701ce232a074c0091ce5033e0049275019e01c206fd32b1bbd033e6f590bb1b5a03b421b80e3027651040978dcb1b0e04fc4d7407990a23622038d27500123562030d11b0012393a01bd2c71ce500664c290af1301005e0a180348013023c00c803708022bfc0308019011e00dc200807d0012477c00b8d8d1ed2008c8178f6d23da1afc7b34061811e006401b840115fe023c00c80370802005c03e80e90012477c03c802300c20cd48f6857b1ecd018600b80191ede023c01b840100fa03a48ef8079001201847b384132ae23daa030d0fd00e2033c0779327173600d201bc06101be48e401b40df80c200dc00b808f01be06de012926d04be06169d390d5032206dc29840df806e477c00c8017092610dc0c2861b186230b4030808f009a364420983771b29013602680de830b362c6c68d97040a18240ec87f915721a2430f8d9c81bf515c126861b165e0fdc1bb83ef106e143201bc06101be4d7c00b801900c2037c0c2849327164e7c21b820b1ebe3e246e482c5006e49441ce8fa084170064a8992a51ea906167b7939f229200d409d8f5281bf018400c91df002e36346cc80df02ce452ca898d8e80f3082c6c640618032023c0048017032201842da824721aa306c93995f9079209f417a82e100f2023c00b91df0032002403090d5079206142498247086e351c05a891a830b43540c882470b6a306c13e82e105ea57e49398d8d00f3008c90240618032) (ReplayFast.packedGroup 6 0x79e0f393a6845b075491c80db046208b4737935d204108c60408e38845b450c132829683ab00240ea40fd801202b406d809f01fa07567749239030b02046fe40fd815a521c1fe902327423f4401090ad1ce1036e07e827f247217fc79c80da81fb09fc07e81851ce2036c8118fb528163e4a0c2c609290e16f473740fd801237f40049034815b03f46eb8609013e02b42d28dd881fb061407e80091ad245246d292a51bb242342da824d211e002c045821f0bce2da405040fd9aa203f43058ddd0c0a3764040822b073a370a0c2c5ff0c3603f46ec8d51254a45246d24179841a007a07ec449015b027c0bc8009030a369413f8d6901fa35442da83f1015a092c6e1829904ca02940519215002a0bfa0c2d0c9010235420bccd9302f2370c1df839d1bb905e61dc8d9281fb0934056c9250c3655cc3ee409f813e03f42098dd9015a36941128dc3073a364c1df8ddc815b088c86380ad1aa103f6146822301fa05e414680fd007a088c916818518ea31e489a9143290e589473781d500464e841fc8e6121c6151c486868729dd0756111922d10660e7473a83bf1c4d0616111828d01fa09fc11381d515be16d49d3818503cf44d490a83f0830b0edc08fcb9b15124ed4011803d0322007c86a93a70b6a118c89a839d07e2137c95a8d250862124426c867d0ef903f6004822304fe48b46fe822b045e089c76a8ee91d724ed412287f1205e435401186991d263b7c7738185023e151c510409f8012088c07e809f245a37f4115822f044e3b547748eb9276a4b74749409f8446027c0bcd22d226a450c7da846302f2201c1178d2310a905e6111922d1f6a118c8a191351ce231e411688551ca9027e04f8227007a09fc89a817903aa008c03580cd0b6a06449d383f1003e042c05941d5a26a054401e9625046216d41ce83f107c23f4c23781d5240e3c5a0eacff302063f3435c91cc82f3450c13281d50535027e111922d007a31d463c9487226a450cb12809f039216d41f8817929de0344413417984fe030c419820324ca0e7418f895b12ae39d487583e10579027e01e8223245a589463c9143226a521c63a809f1206243c30f8e7502f2030c2da890b07e2176c5b283e10ea905e601181e702f201aa04fc03d245a521c8a18e6f03b238e4011806b21223984871854712b2264c18c861f013d03f6111827f0826376405683c11aa102b62098dd90456089c6e18da5276a16d49d38d7f07e20c940568a7f08de03f21e0c3c10c3645ea1e0d0c7251e0814045908f120616d420383c1043d104e111822f045235448638da487d70fac1f8440988de081a17ac2f514d5057692c95c902b90fce020840087d71b441e684e687bf16d441f8513213e0c2a0d6c5bb04fe124c37c83d7077a46dc0d6406180c2471a1e9c64509120f342e084e6879b122435883f087530614936428b8c061c0c145439f840a05cc561863321ee547c55f8ac10e662a621cec61f057d0dc630594d6857f16d41259412839f187c2da90d5274e091c3d48655163e1b9c36991950d5a0afc0e742a38b5a0a8a1aec51f2af90bd6ae492590bd10b5605a8f70839f43540c88655003e073c13e42c98fe24f12151c60323ad0a767f780ae851754844ce83b721ee4c2c3b0428385162dd4353426780123bd212dc46f05465302127c37115b60522120c2650f4d01660eb8058847704fc8e341ada33607b20c5d29715fd061e42781ac82e71a94999415784a6055a03ccd890a0201e20a9c4710fc103c66c486c31af5030e73785231c7100662018018811f18dcac3401d886e4de41f440198d824562004c00900320072029c0ed00a500760a9801d0032002404792391c5d023e00c80c300123e540b98019018600247ca801d0c4651ac7c584131f3a426c27792e1049e059a00ec0190012054c0048019011e38bc0788fa31f4e030c7ca91c7245a0ff408a920d1f3a0a8479c8fab003a40a2078c1870abe006406180091f4e147c0c58d9b24523dc485d80f5086e03b4078418b8032030c0048f950a3e4b1c7b8860f2a724e7c7bf418780320024717808f8032030c0048f95011e07bc0b9c1731ee1060e0b38123093d05ce00c83a482b31b0430685c68187002400c81590186116c7d340c3803200240ac80c302a611fc1f885ab245a4e5c83e822307fa17fc8548fa282b300640048f9d0012006406184131f164e2c0a940c3801200640618153a3be366a061c0090032030c717808f10be03eeab481ee8187002400c8e2f1f3a030c004801910bd030e00480191c5e002400c808f03de51ac2098f8a815f12141f840638b6a193a02ec4e30bc5006602e8063003202bc00480fb2622376a057c00924ea361a00cc01908b601741ae806380c60084846801880c7006402e80630292116c02e82c880c7017400480c3238e03b40318283015d018e0048019018601748e380e301da023c03182f48187006402e80c300c6046e21b80cfa1da2392031c47f00c6096a061c05d011e05b4004829d04ce2372031c61f0dca142c25d806325b501c6333964280c712ec40184be80bb0064031805d032a49d40048de108e6376a031c0192472006402e819500120b545fb911b1cf5017624284070033030c038806300ba006413f8009011e052c8e380e301da046c1dc812d019e26ac1eb8b530a1226944d9815309fe))) (q (q (ReplayFast.packedGroup 6 0x6542b3403988260c34399803b0caa071c01c85610b8209fc116874303860b0c2df85af0a1206148d885bc807f158401c803e861b169420981950ace4a942e041958e6600ec32a85c1007e00e427f856129b2065434f403b807616f439980e7082600ec2de830d272a16fa186c03b03fa1ccc35685bd09fe0fdc07384670882463c01483ee83fb124c0e3c03f0b8100ee209803b0b7e0fe49e1854303fa169429188710bfe183c30985670b5e071c15f866883fb104c01d85bf0a460fe4a3580f50b8200fc24987b4807743f41fc85c1007e00ec295862903fa159c039813b26d64d14334403b8b82169495293a90acd00e611687430003111c20784f108e247541f2846d099a119423384990002000c01c803b07421a8c329830d286e109c3c985110c5d1de628f860f2a7103ce9b380f32506514236acb5722c202ba004c0090da9159600485648ee3002453e476180122a123adc00914551d260048ca08e87002462a4733801237ca387c0091d391c2e0048d6e8e0f00246b846fd80123ba2371c0091d251b360048ee08d8f002476746c380123ab235fc0091d911ae60048d628d6f002464e46ad801237f2353c0091dc51a960048eda8d430024748469f801237c234cc0091d351a4e0048e8e8d1b00246ae467f80123a3233ac0091d2d19c60048e948cdb00247664669801237e2332c0091da919560048dfa8c9f00246b3464380123b7a31ec0091d6518ce0048d648c4f002475a46218012358230ec009193118660048d5e8bf7002475845f580123a822e0c0091c0916fe0048e008b7b00246a145af8012381a2d2c0091bed16860048c568af7002474c457980123b9a2bbc0091dd9159e0048e028ac300246ff455580123bc22a6c0091da1152e0048efe8a8b0024757453b80123baa298c0091da5149e0048ed689d3002475144bd80123a9a25ac0091d9512260048ea8890f00246b5447d80123b9223ac0091ddd11ce0048ef288c70024763445180123bea224c0091ded10c60048d6c8833002477c441780123aaa209c0091be90f8e0048ec08783002474f432b80123b0a17fc0091d6d0ace0048eb88537002477e4299801235ca14bc0091d75094e0048ca6848b002464a423180123292116c00918a107ee0048c5283ab065c51384bd2b924964a4f41d38f622bea089cb0513a21184585410f92f2118446540ad8f8a2fd200bc01d002e02b40048113021e3b32089c5ff0c0e0fa42858424821f17fc79c40d3806a08dc99740ada72e002476580ad07d2142c08780d31d9a18943e98ea081a7002413793bb1bee142c7658ea109f200245da861f01a5043e05683e90a1600247658e8f1d4205b427c885881a71fb476740ad80123b2c381841509ee02b49e290fd0a861104069964d0b5617d2069c0091d423b2c94c8e8e815b002476584f70e061054763844701a602b4747847b0999034e0048ecb1d8e111c381871915c64a845d940ad80124eec6fb84851d961c0c38c80ad01a61c5491982ef05be044c077921081a700247658ec7088e3a841eb80e3077a279cadd8b86815b00242428ec7088e1c0c38c8143021e1bf495a80d3149604ac7504017883e142c1f4914304ca4e5c9d0800d0042008c00b80ad1ed60a8c7b740ad883e142c1f4914304ca4e5c0568e4905463932056c41f272e142c7e183e9228644d4056900b0e064894a868f2b1ff602bc0af90fd245e084407c8fc7161902b60959327006a020c11a8fb301f2489478a4017883e142ca4394012742008c01093971f860fa48a180171eda4024a8692251ff23ca49e28ceb2c99005e3448bcb0e063dac7248fb3288204ac9ae8f27002e290200ec09f023e074c0ea9003290e400405684210c3e500400e40ad83aa400c91c800907f23da47fa8ec903aa400c89a8151015a187c21185091ffe018c94d40ad8012391c1fc8f691fea104476481d52006521ca9d914321c64004132913507d2140c30385f9015a16ac7ff83f1255e13640f18149149907560048ec9228609940ea83fd07f240048748ff483ab002476493a10042008c7238fb1257a04ac7b441d38012047c94f92c71bfa4f64b1681ef28d63b7c2a381d303f6148c9338ee5155e3bb430395c683a707c4011825305662a5487a83b0830b18a4ab1411f823e376404f8db5001235a404993a51aa1047e004809f1b6a35a408f80152485047e004809f1b6a421c6b440fd809258943dc92fb0b6a0934203908f04f212d410f808b020614ec3399231298a1ad2061c41b176502b61f184c109f2111c9508beb08362fca04fc0ad0186181404f811f01fa408c2d6935f030a42ac737418581fa047c0e981850105074e8119143226a118c12188550d02343c4918d1e830b4d7c5c1411f801203f49af818481fb03f408f92a50461047e004827f023e48b49cf8ed503a63ce431290f123220f5c4af41d380120ee4753411f80420ff49d040fd8b4a036e9528032818702b406d809f01fa075406190552286099408f82971fa1047e0ea80c32286348c89a8d2126be21548158e708187075406d92390b6a08b4b00824b06562b7c89a9143073a0fc41f080c3274e047c42a83690cfa1e3c69240c3924a09fc1228e6f1c72030c73a81d9124223ec0e99265082e0af2122c3f1048a42b47ac4245a26a04ac46f8103029108b62da81d5045a) (ReplayFast.packedGroup 6 0x4c64026804b049a48b404f90c901e612f4129866505660ee40eb81250c3e055ca2986df0da60f7a0abc6e3097a11f40b6815514c22b745314125897a19941dc83d70aee29b430582050c362bd2079c24d2192025c2da804d009648b400b845b110a05741eb87b102ae179c30d8205252629e45358a6d14f6196c1a9853f0f11025e2da804b049a025c04f90c9024a056407985e682b316d40abc6d92c75049633282250565027e03e8401013e2cd4079c61b0055027e02693110dc5025e2da804d0096093424990c70116423c939821f02960c941b98367073a179c30d818f25261aa4046d3290e1d013e274822507810136126922d0c320934916804d0c66012c096804f013e0234218861b28821a342da8813107e13d4243408d80960934916804d0c661bec0128620809f00ac12680250c36012c126922d009a18cc096862103aa050432c404d849a48b430c8339049a48b4a208564804b00941d4404b809606dc31e404b849a48b435c86b7009e012c30d804d08c650d41bb84b4809b012c126861b0d6e013c299804c809717d4126866d0096118ca2b846f0056548c35f404ba45a49dc35c402b892601f41f940178056149401580170452420201fc437156d005e00b803f0d72012ca1e8038807f00ac0258039002e00fc09d93290c662f64346403f8056012c01c803f17b204bc09d854903da528c9488dc4807f012c01c94e5009600e4097804b00721524948867129461c3a015c04b0072005c01f8097005603cc0158017007e025c025803921765394349402b807e012c01c802b217658c404c8034805700fc02580390c7a2f6455086c906ba00aa01fc04b007200fc04681230096026c89e408d807e00e400b808c8247170c313403f8096005c8a5812327ba045495d803e8247452c0258039002e1884079d4e50cfd025e35c90bb0c410236a8986328097012c01c808d078242ecb1885f52a2613a2046c03900964a9409d85f517b213a2025c0390096059c23b85ad0bea048c24f86c1295a17eca5184888097452401c8017254a188479a867e80833cd40b340398096005c03e8401012e00e4310913d028200fea20868c807301f4200803f012e0104046804b0c7a00e40738605002e03b405c89ef0a061894195408d81ce4fcc00b808d07ee457c1eb83bd01da2782046c08d2a86118a046c025011a18142d685c90a3a544204bc07d0802012c01f80170b5a007415986bf0c0a025c00c81250b92147407995430c8503ce00e807d0802039c129823107ee232407981f722410496012808d8446026c0464097803a01f420080e7007e45ac35f404b807e01f4200804b254a1afa025c01700964a9435c404b8b5a4a94073804b07d2142c09295910d7a1e6404b4125834a09bc04bd4410d25012e00b86030087140c092403f807e4c7c5ec84bd28821b8a01fd0bb00fa100401f801d056654a4332403f80fa100485d91cf00821934314907d007e0d94a2086a0802f48b411180510b5a005c00e80430096172430286010b9a1b2401a82a70a4d012e916822304762d3c2d685c90c0a1a4ca2085f48087014400b801d245a16ec02183fd0eb609449ef851f0cda544c2934043802e48b411180210096107c28485250a3a014400e851f2b160cac02184188097012c28e80210a3e14941e08043082d012e9c5852526be00fa00bd22d04464e2c010805100fa124c2008041203a0ff400b9397210214740218525007d010e1fe81f90a4241e47e084c706264a1201fc2ff2a1a0a5a01cc0392a124a9417f938b06ae188201cc03901b60fdcaa192a505fd00e601c92a50c4100e61fe80da8033004c1f98578802700642d280130caa17040218567007254242df40398e6607f435680430ace00e42af8096803307f435680430ace00e400c803f0b7e1ccc27f932d0b5219a201fc0190c56170400986550822010c2b385ad007218042a392a92aaa17e42de822304ca07c415640198b82004c32a803f0086159c0fe86ad0b5e1b042e08603002619542d68039009616f400c81f30c52172c11185c7273214742a1946f03c1012e01c83850031004e009869f28821cca009c1fd086e010c2b380130b7e147c2e085ad0d5a05642d7804b0ac214241ae86c90cd25554111803903220cb4399819b09fe038c9e280ed13e9012e021856703fa1ab42df85c106ba1b24334955504461af428f85ad007252b4a96920d0d3e0454196939b072216dc21b82cf0a6e2202009c01308820fdc0ab85bd032a158402582a10b5d055e1fd8038809707f435684fd2a2d004e1fb85c103fa1ab40218567007207ec2d083ef0026012c0ab85af0c061b040ca856109fa172c24c822308ee55fc250869f0a3a0454899918102ca07020abc3f702ae15840cac1fd0d5a010c2b385c12a5a10dc43741578c4a0fdc8f540198b7e07f435680430ace16bc28f801902b102fe21a8bc2808717040ab80390b42010c0e785ae808707f435680430b7a06542a085be808700e401181c70caa0fe487e8043259602fa0e3c1950b7e071c30f85af0d1200e424b81fd02ae151c3f8843717c9071e0fe81950b7e055c2d286090072071c32a85470fe210dc5f141c782ae0b2401c4157a1361ccc0fd85a1007207f431186ad09de536434f8157040d065626a8038830b18dca80403ba84250e494640398072)) (q (ReplayFast.packedGroup 6 0x13b208ec0f1023a186c994804d272e48946ef411d81e204740f0841e823b04740c680f103e61c2c009829902320efc47190ad0c2e253c1b393a70c4107ce08e818d01e207cc9b78d5683e703c420f81d3166e07cc6f48def12ce374a0f9cb37077e253c1cc83d906360c5c0f9936f1aa907ce20f8bb90ba2176c1f884d70e99063635c8db9083e36f40e9818d1b65047608e81eb812e36ea0f0c4ef0a1654f402641d5804a1c2a08ec0972292379410280f5267636ac2918aa881e331246a281eb023a31246a2841f03aa35e421081e10c4a361c6c483bf1af24a946bb93df218e44f407883d70b1a2e020f0c11d0d1a107c0e98d831afa1a340c68d8683ab4e9434641d380921ee49b6962501ae0ada08ec11d1b0a312404b8d44823b07cc0e98d7f023a35e40fb841b00f24cac8a28d80823b074c6bf81d5023a35ec11981e083ef074c6bf909b1b0a295c03c41d38d1a074c6bc948303ee106c2828d8103f60fdc6be81fd2896028a0fec1d31af207dc2828d810d1a520c20d81fb07ee35f422387df1b1243746c3870312fd07ee6c08d890d1a360c1ff94cd0d124bec39490dd1b0e0b8c303870321e630720fbc68d084618a48f383fe83a709fc0e981f3989235120f8c50b05d9074e0e981eb812e36120e9cd7903a607868a48d7683ab4f7c6bb81d3a54a361a0e7c34f0bc5071e27b81b483831e7c25b41b7888e02b20dac7030bfe055a0cdc70302ad06561e3816923ce09cc1ff81eb0561063e56d92b516f1063659b896682d305a4a5f41838b6a144c64b4165804a16f2031c15d024a36546cd80630846187c30d8d9d1b2e1c0c27b816480c705740928d951b36018c3818d9d0552364c8fc80971a8d018e277815d1b3604946ca841502ca365ca398d91088e018c266416582ca366c0928d95082a18642af92671b22012497d87b902db054426884d308de11043ec959a82cb05740928d951b3618640b28d9102da36743e287032752365c59b8547178905b60ae861f0841059630c936d02ba1ee41d1945682bb36640ae81651b2604946ca84711b3616b420a87eb080905960ae8d931b3204946ca8c2b185e059420d816d1b2e532c0008d9082db04946ca84711b3616b420a86010ff610120b2c15d1b32366c0928d931b2a13c43f9952c82bb36646cd815d02ca108c0b6862b1b1a17fc2d6911f29aa351c8a48d8a82db366c0928d951b3a1f146d841659b3604946ca841b0a160a2c6ce415d824a36546cd841f0a160aac6ce41259b3605746a381251b26116c6cc840d20fa15fc28280931b1a02d4aaa8d970106189408a80bd0da105766cd8619274a45242068d8d1b16057404a804b254a36620aecd9b0c324e946c6840d02b2136c6cc86050b5a4524a6a8d8a82b3058c56d883f02a7085c052412582a6049409c909b0c4613bc204849a824b04946cc40718e2205a40384157931225bc20d899c82a70e946c64125874a024c6c64123877e0f641b840fda23e004a079c025002e11d2075ce791aae50d4733409f8ad215cc5ca4097812e16cc04f83f1091e198c04b85b3013e0fc424790c9292e186c32c409f8b66191c322863b04c21b6c2f490c904d6525a04bc04b0c82463426d408da5e21c5c038c3b30149012e2da83f1009618dc3248513091a01c401290c904c24e8c72f800b001e023413084230bce1b9c286408dac4a186c29e8673043d012e1f8804b00e30fc4126908f043e136c082808a80970094abc93a31cbe04fc00584910142136420f84230c36012c1ff4053a42e3ca2026c01d1bb5012e01290c901f90096012804b07c642ec0db404b804a014c026814504c2045491c804b0e0d01360cb815d0099014e012805327461a92029d26d009a0ce40ae404d804a013435286412746151429d813f009f4ca434c404d804a0ce4026854d004a49ac08a8623219216d41d89221107e1af48e78555181a14ea026c02521920f8c16292390e0e09fc0eb8225062a48e42e2824d14d500962da802524d64aac0078259043e188c1d8821b04e21bdc41f83730d5e0cdc2be86bd022a01343328c0d1b89013601290bb0c460ec435e926b2556003c12c85b5043e0dcc10d82710dee1abc19b857d107e013408a9323058a013c24393770911013e01290bb0c460ec435e926b2556003c12c85b5043e0dcc10d82710dee1abc19b857d107e013408a8c0d06ca12f2026c6270566054c14b404b886e014a012c24d004a0134025804f011a16d441f914b012e09349169293040a01c430f853f07ae240a038c2050b6a17942f3866700e252340da8333246609f417982e101d6039c4e689c70bda272204bc04d0096013c2da808d22964c64126861b212e14bc29484cb012e027c0eb88fb044a1d2410c91b10a61027e30e821901c2513c17f40978b6a09348479272809f02348a585b5009a012c12684e9012e186c84b84cb24b2013c1e081d7058a0bd42cb8ae4812f0914046914b009a012c126922d082e18240ef80970c3e073c027883a812f012c2da808d107e12248a584e9049a0f5c2fd83bb0e06074c863804e811b012c046861b009a4324949824d245a081404b88fa811b027c04b85b5009609342f386bd01e60e74091808d0c162492091c16708ee060a079c24d0ab2147404b804d00960c2c0c696232192027c026804b02460f0204fc0970b6a) (q (ReplayFast.packedGroup 6 0xeaa0b2c009023a48cc9d340098012018c3108dad142e01e409080330c1204746d38165073a1f146d7870309f6055a0b2c00900c618846d68a1700f204840198609006e352410285b507e2368409883b904560594144963282cb187c1548421084623ac4ad890f2c0e1d943dc8282823b002408e8063006e07cc6a4411d80c616d4264918b08b64ed4192804d01e20a848f7409180c60fc42f4846f03ed00260048091142e0482004c0910242157c01b8008812304740ed809104aa01e2048c0910c3e089450b82bf0c650476048861f044a00dc15f8d4c8123076c1128197006e02446a68d5b1aa205940928519054214040ec8079040a05cc1df811d040e078450f8a9906ce0dfc2da821d0bd23f745b2874e83c300dc009841b2c6a2cdc0f0420783b200dc6ad812500f20efc08e8d551ab2181c5118a9f06fe0a5c2f541d9806e35546ad80131ab2181c6118c270c46426c210827525a205a413e82f91a9e156c34494890a8e42fc60b4165806e02440098a17006e02446ad81db1aa2354c2798d590e061f146aa8607032e08140b9839f15ae106c5584091844a065c15584310c66059410d809100f2081411381d904961ec453d409185560a640ed82ad02ca121c21882250c66065c31182570cae56040488c190c9e515c1c086b482cb0ab41558299044a18cc0ed811f024a059409985010c46095c12d82068513018c03c828902390ab638382ab8556285c03c42ab83b60956113804d010604cc03141db84aa01e415585b5044e02bc0ed42ab8b6a018c01b857f015e354c153d22501e10a5e01b8d5b14de355212aca17044a18cc3c88165844a18cc2188165032e01e41028730844b4d7401b80130672065c01b935d1aaa148c12a8d53052e01e41028173044a356430482a71a9e0aac30f8ac714ea018c2ec85e10fa213e41f88ad515262af4237834d0a1645e402642ab806e35646a98d5b0f8a1c0c53d8ad70bba2b2a153c6091b990a5e81c828ba99a421a12ac365024907ce22d8182823b09542ea81f3052e018c1538de109f60fc4145841b023a121428642a783e60a5c01b8bdb1aa61c0c3e2896127fa23c214bc03717b6356a0f9c2550baa00dc41f857f03e6092c0a6428b92aa4ff4473425584aa108a144c24b0a7d095612a8125024201e401b8505009a0a2c6aa8d5b0c261a241df82a105120a5a150c12f02490a5e5cc93fd14b10a2e12a8505009a049411193f8851343148ba425580c609546f78079024237a430481f304960ef44ad4255824201e403183bf051637846f384f90c261f1412a8288851701e403183bf0242182c3e282550a060a268ba8b8a84ab43141eb837d0e4d07ce12583d683d710d48524121a8e604820e7c3f72c3615449b6861b217a0b6c2da81ce83074a5c02641218c3601e401b81d5084607ac6a7812120fa470c6ac8fc30fbe11ac6a94121806e308c613861b084613bc0318d5102421464a8d86bd0305048601b812083d7446c03141d580c6446c0b24121984a30846a880011aa501e603185b500f236d4057881e822f012405087290746277c00883db067d01e601b92971a9500de01b807903aa07aa03cc03703aa01e48c68d792882018a03cc03703aa36d40f98079022e33a40908db702b235e203cc1f3006e075403c800b0142054490b882283ab4e940f94117a74a00d203cc0370112021c12a8145027e018c6da93291af100de04b914900f2045c03180371b56369404c8da0822f018c8a5944101e1037e07189e280f3018c01b81f3229236ac6d680e30c0a045ca208d7725da05641118da715a213e41fb944108ce368c6bb844702b2369a01bc09702ba01e406f80971bd603b43e480372ab637b430580e8806f065c13f8de5040a03d401b40df80f202549528297231a19bc6c34079809a025c03c81d500c60a240ac80de85134ca40784079851608a40318097032e149415092a500f20a2421184ef29b2452c078428984fe4f549b186250512210a03cd329229601e2150c0630842107c2ff84ef29aa100c39a428b85160a5e9528dca85170264031404180820fe4b1a40418082018a13ec0490f72137426c83f52bce566a138c3ed127d09ae0128261a3f2004a12ec07f002509661f8802f0e8e16dc12684e684a72cf435f4251804a1bf400b853a849b11fc89791ad08523fba07ec01701f9091600e853a84672edc4024231a5261aaa116c65f0de5086e14c84870e061c1a0fdcf9f03ce0fa4239911b274a39f20f3c1fb1fb6079c6f1821920be077413f8205070e3e7a10cc219208a086c32683e88437086482281e71bc63e7c0fd8fdb08e6075c1fb961b0842161c1c342199f3e079c8d88de283f707ec8a48e7c83fb1a2c12e41fba2363e7a0f3d06508e634bc0fd9063290e417c0fe904504323f6c8a18265253e0fa489a8d2d0822151c30485f90b5621540f3421988e607ec831948720be07f4822929f07d209a483241fd88e64a7c1f483f927164e8473e8023215a3f6a0fdc473228644d40fd904507f243f49e293a100463f6c2928421083e4e3480f897483f711cc94f83e903f6417c8118fdb254a41920fdc473253e0fa4a84906483ef1af49c44117822e46340784117883e03b408b80e313d212c44d641f383aa005c383411d8b7604720f0c2051aaa35646a78173155506362058751079a) (ReplayFast.packedGroup 6 0x1b0a02ac019009e000407380fb08b645ac363404fa23e024c88d85f4803300dc001804f0032005c02a401984fe006403186fd004a0152031c62920f9015609b801280331dc400c404f806e000c02a85790cda006488f804e80ab00dc001800100aa1afc282847f272e556c1f583f708824c4c23140558006018c07e805480c700dc00180010c362e8483e84230aee1afc25e84ef0c160efc07380b903ca45d202ac03700061bf436380010d8601548af83f723621b3202ac6c30002039c14d860b0085013e22d8266809b01341f486290831013631586250cd900de1308003006e009400b8001092610dc07286c301da549201bc003022a009400b86c325760002001c0030026002429d8037009a1a9409f804f0a89013601284510132151201bc0090a76000c009804d006e1a92026c5450006004c004853b2652452c34c4037804a114489e813b07c50026000800300260394004854d21764c7c8e783e30d4a552434c40098a8a0004001801300124fcca8a86a4801300040018013004a114496a83e28007446c2a240018006002438580370026000488f86b88007000c01b80c3009a3544004812f02b9000e01b804d01863544001920d1aa5013606980c9009a0abc041404d80aa034c061804d0486032403180ed241a02b400180011b6e08bc09440d381860472064c0090186567a02ac0c300aa047c06980c923e1034e08f8001001200dc6ab8d4b2a26353202ac0091bd6030c0018037009a37846e580551ab103260008009100e08dc6dd40c38216000c0008009006e018c061850b1f860f5c0648d571a9635646ad8d4d04165662064c50b023200240648dcb047237aa064c001001203240698dba819300041de8009024a03246f641258c0a45d208cc003001200dc6a98ddf04723712061c0ad000600040048037018612e408a81191aa6377c98d8db68233018c05680ed01c603c627c89f48187042c031848501e2030c0018001001200dc6a98db702320a1a085c063015a000c01b810b287e03c406181528217018c0018001001200dc0858d531bbe58dc6db410b8dde042c2598063018603c407c80b10daa52f4a868c38821702b409292e5015e042c01b8003000200246a98ddf0fd236da092c003006e050c03180f1024a054e9b78d52824b050c085c2a700c5030e9128062815b00240ae911b086e00dc6ac810b0012355c30280031aa604946a7903b088e499c0318d5509f211a46ad87c50e062fbc06180ac824b00dc6ac80031aa610540048d570b5a308c009810b295a3514092961b26da150c214845510520b8c1798240824b00dc21b80091aae000c6a98d590b5a52b46a2806302160fdc6aa90ab053e082c1378d5a823b0024026813302b9042e0318001006e208203cc3ad021605ba001c037023a35640a98d51024a308c0b28285022a038c0b4844100f200dc000811d1a9618140a98d5100260494a2091691a8a000ca7383e71a9a082c6a783b90fad05a60928037023a054c6a8850502d2004a0b2c037023a054c6a8801302ca0494282842902d3577c4154165806e04740a98d5100f200046a58d590c0a004c2bf847f235a4a340b4816d0dd205920b6c125006e04740a98d5108fe14146ad83eb088208f20b4c037023a054c6a8928d0d7a11fc8b180790002352c6ac86051846309c36e820b0b9505960b28213028e058c3474165806e000408e8d4b024a054c6a8928d0dd235341dc807904162bc401b8001023a352c0a98d51251a1ba403c820b0ebe2c220a9c12509fe047401b80011a9601e407680e306623562091c0ed0155047688d812480f3049400480372236355a014c57f02c6054c56d4001801200dc0148d570e16310c62380791bca18a408e8dd90002377c9688169027241bcaca808280030024014811d1bb21c2c6228c410002479c6e8411d801200a403c8de50c52532c6e8907d1bbe54340314079801200a46f58029001201e46e8870b092a421a03cc0090052479c38540298126047403c80371aa200a46a98c21184a00048f38d4e823b01e41398037023a024c6ac411d80f2047431492fb0052024c01b8d531aaa499c6a7411d805200dc08e80931aa50476a41803700f210840498d5b084613bc0148d590e06180c0488d4f0fbe06da048c703082a01243dc92fb0c9a05b203cc03700f100a601b802900f3004c00481ee8053024c01b8d5900f241f43148d55210e479c01492511a9d01e601b8c27184601e46ad862b0a1210949688275032901e6026812504e602940b1919701e1002600481d5244e04840ea8009006e16d412393a707e22b7c98b819302e64b9c9188079073a22141ea93ad020a19f461f879518da289203cc17303aa002486a827b00f2059408e806301220b946278c4b024630ea0b9c00921aa01e40b2811d00c6187c04882e5189e312c61d93cf077e03263818960812300249d38193048e4c5c2da83f10122032402681fd0755032608e80371aa6018c6ad84fb00f20efc6ac8703082a00249d385b507e20594a8c8d45276a04146a683d7026a28f2048c009048e4c5c2da83f100f204740b981e7030602442968535247e46f4064807e8307140c03141738012091c2da8063030617a404884f502e5060e0048247262e018c2da83f10a5a14d48de81828123002412385b50bd202440b9c04d0de2))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c177815f16b5054e001815f29bd048e9d28002812710542fc40858302238202fc003253e03b4001929f0002039402f94832b95017e001808502a6017c0ae8123012618a438a8137253e4e9484380152bb6143437c818d1706053c3a0418da8720ffc5c1814f147d05b636286c11b91048e00191e70006017c0fd80850c5209d42ad87df024605b49d2817282db000c042809300be07ec0918629253e00040b691b11071048e001929f000250d482740938006021494f8001012605740918fab2362413a0b9ce6b1d0638c42238547175e106cae24123800618a494f8001024605b67d292a91f19048e001805f03f64a7c00080e709f2048a05fc0ed13e1024e0428629015e17fc0a9805f0e2a04dc0499371017e000c34493710c5209d4af3929f000205b47d380e7236202ac0b9904a82db000c34493710c5209d4af3929f000205b47cd80e7255202ac8218173a17224fcb0d416da6e206d205fd06703364172049c003012613dc8e785ff026e4a7c00080bf0606039c09140bf89ee066a049c629239e017c52991cf00be024c07d8e28810b000c042929f01d902160b6815300be1c540c1813702e60bec0c68195239e108421194cb08b202140cb81b7017e024c71440bf80064a7c00080e7012631fc73d8c7b0c06284450087050e02111422580bf141e49342c4859313ba2834504865d2aad02fe3428727017e27e20dbc0931cc5065e0018085253e0004a429435012639a2042c003253e00040cb81b7060602147c441b781ce46c411f904a832f3e6c8d89042832b017c0c9418d80be05b410c818d03271434211418d800604dc94f8001239e532c0c68fa9236241320c6c187012639aa0c3c00302eb4a7ca1a800082e7000c02f815302da05cc0c18275253e000417c94bd02ea0864a1a8d1a82eb000c0c18275026e017c0a9871502e60be40ba868329361d846678cdb0c061fd20bac1750307000c022815f014105d6001815302e609d45e382f9000619f40a9805f0e2a04dc94f800101ce140c0ba81831a56349c3018093140632048e7850c8307000ca5e8703286a345a0baca1113fe284c503872f178628520b9c27f00ad05b6001828b084105a60b486070c1a3e9a0b4cfa30c063e820b2c003015e564caf394ba82c305d463c415da3ce000a0acc761199e336c60c8cd282a7000c13b8161014904de50b8002825324bcada8fd0824b3f8449785231fc9047e00183f72c69014e0299000823b030c0a44061823203f407980608233000407280ed2b95042e46a88c7052622f207ec0f30292046a079c1590005038e16a91e481a7000c24583f102c6577c276818d0a124ad48c240c380062b6cae78f3081534b4422b406984e6000a02fc00302c647d2026c6f10c360f72021c0130073059c01c8043000201341fb92dd009f550c712404d8a0a1074017857f0b6e11fc01c915f07d6093408a804310a60002021c3fd272d00e6001857f08fe14148978167007241f4017862d16662d7c08a804322864b448d1821704220f2c1c582c12835010e2828b5f022a301400040398a0a051c29c8019084500de0018505299a107a015cfc7030d00965f083cf25190066282847f028e09642d140179ee238847b787ed1ed9004e001857f02ce0cec9cb8001012a00241ff92fb0422221c045400980064b449cb850508fe0fdcaad83eb0466115a003c3f90001000e00c80030012001c02882448013005c0008009003247e40098025228a00da00bc01900a2000a004c019000609ac0038437001200dc00c85090c561c6401580070072099c20b804d089213fc0719441002e4a9452189f50cea053c01983c903d100e600480390d86151403f8017002500e627f80e322d2542c3d28ba713ea02a422083f900ca017c03490b5039a15ac5eb4037805600dc004921b0bf613fc2504037801200dca2080390d820c14387823b04b900e613380fb053500de36186c10bf500ae015800904ba0094085802b238e00641a2850907fa1084314922d27fa00940048007086e00dc363829b077e2dea01bc0172586152a015c003003300ac0098019007200dc906403981e6155201bc009006d00ae8fc8019800e0944009911b0185002608a8139238e004a003c007005600240698545004a0064009402b800e002424981ef0026151401c86c2800f0024015800700860202003c0090056124c009804f000e1142027c00901f9010e2fa804300261b0c00d822909d24fcc1e04043816a17d2015c009004a013c009400981a6124c021800101da0384004911b00260094015803901e613e4912857b239e1b1c8d880b90d9a182c1fb915f0535010e02180250239010e06981192236004c72d80432776396c249803901e61b34ae0857a8233046408ed11b002504669c5802b0087010c35340fb81c62872069c1190026034c07d804e8233034c012810b8d8603f600b854481a7141488d801300060d149dd802b28821a62064c715173d030e8fc84bc815b3cfc25c40998cbe1a7202ac6490c6a10ea027caff0be9010ea8685548033188c244813703e2110c2fd40038032157c01b80030086004c012803900561bf2021c04303de00dc02784bd0b6a20fc9b786e2808700dc02784bd0032000c00086bf0c12015437e8ba10aee039c0214055806e013c00182530031013e027805508b6) (ReplayFast.packedGroup 6 0x82c10c82090052510413541e1a86a0824a1a834f0432489488d826b231a07821a7c4930233014408c434d90820aaa1a3c49300c10176205861b26aa01742114177869a05dc4aa8347119d0d3647988bb068f0b6c18c822a84fb03f413e43458a2a2f8219fc08d0d62123c1f8433b85d6307a19bc30b0462240a199c0e7061608c44de405388fe114a01dc03b00a5038e01d80e2808700ec0214039807600e200bc03b002d000e7e1800283a7074c001408d811a000a0c7c18f000500a6014800280e301c400143318be2000a0e7c1cf000501060208002822f045c001412180760482195c7df00050ca62d38002849f093c001415b8076056a192c84500050c8601d87fc862b1f4400140118022000a186c72900050c2e01d83bc83c700ec0f141a5807606920e2c03b0389032e01d80ca818f00ec063430780761672182d1b900050c0e01d8b8885ff00ec51c42fb80762cca17ac03b16b10bce01d8b6685db00ec59042e196b6000a16dc399000505ae0b5800285ab468400142cf80763b12164c03b251d00d601d8034858b00ec1f442c19efa000a066c0cd00050afeb0d8002856f58d400142b3ac4a000a158d5d900050abe7f98002855b4a5400142aba6da000a153d4bd00050a968df800285435334001429fa20a000a14dd2fb00050a669f48002852f00ec9fe428b80764d8a144d01900050a1e01d8aee85071ee4001427f9e62000a13ec03b222909ee01d901284f300ec3164277807632fa053c0a7000509d601d8cc484e700ec6614047808e000a135c03b1e45099e01d8e4c84c700ec806426180763dba12ec03b2015096e01d8f6c84b300ec804425780763ffa12ac03b1ed5094e01d900e84a300ec794424580764012120c03b1c8d08fe01d8f68847b00ec7b8423b80763c5211cc2790005027604e8002846f00ec1e8423180760f5a115c03b07b1089601d9000843b00ec131421b84f6000a10cc03b1fe9082e01d8ff6841300ec7b342038076080a103c03b0411080601d8200807b00f40014205807608120fec03b1c6507de01d8fb683e700ec7d941f180763ec20f7c03b1f7107a601d8f528143028400140a38146000a0b1c1630005057e0af800283cf00ec72441e58076393a0f0c03b1c89076e01d8e2083b300ec72540498092000a0eac0e7118d068e01d8e211c5638947168e291c5e183c0d14127937e049c55a40a9800602a43ef41cd89b2040ca6141978446524c0154195a346000a0a6c03b07ae14fc0a64187966e000a0bacf910a0a3e620abc00300760fa400092d11eda039c28188cf02ae42e4af295a082ab00ec9498231201904d609a89cb13760d1c4dc413780064404968903a826b27344e189c1137613143848328824f117c559402b807600aa091c3210f2d03f600180470392028a075c03b1c8e00d409a8e2081b313e42788e26817f235c468856311a5029646b88cf08ba2332049caf701b1024600190e30145021601d838f28c60e42034c3071c49017e001936d2c364bec3dc83a3107900ee01d805f1891018e282847f07d501164738085117100ee00193a5008a04dc03494831d0e018ca1180910a0a00ec9e48e2c8123000c0228137253e479c0754063800601a409b8045253e18a403194cb01d501a609b8003008a4a7c000805f1c323cd4738404580d2011409180fc80d30114048812300be39b470a93291c5101160488093024641f473d80030122024c83e812300be38a421080bf253e0004073948303f6180c3e28069014a01147dd858b142227642f98a0c808b000c02f8044817f000c0918091012641f4714929f0002039ca4181fb190231f4210827500be467c73b8e7b0c020ffc00187b925f6066c3cb81968123000c049812304ea017c26080bf00921ee4394819b01ae4db44ef83f70a862d442ab86350d3a049ca41842309de0244740843f1d11024600183f725f6099494f841501223a0c3009540824f000c02f84c1017e1ee4024872901ae4db44ef81cd25f502fe091818702ea38940aa847b024e13e4a418e6b032a105405f4195a64202fa0bac0030246017c0ba8e10824f38949948e60817f000c94f881b0001024e00181270c52024c0ed862b03aa1f14091929f0002076440d80010e0650d471284f70d12039cae1841b017d049e04981db0c56048c02f8e1d1c62570473540938006076c0ea862b005e17fc091827500be01243dc92fb2c4a1ca40cd8265292a277c2a181271d1216b404941278006049c13a862903aa017c02487290f7200bc0cd9625292a277caf383f126da106c80894bd25f61e5c0ca81db0c561f1427b874b095219e20edc00303aa18a4315802f024609d402f929f0002320471481fb03b601243dc92fb2c4a066c3cb9011233e52540738503129a4db20edc0030246075473d86291cee4a7c1da41739d1205cc73e41d99cee3a040e38e8283ab000c09393970c520a2a093c12301fa18a4315812300be049c0ec81db030e07520edc003005e09d402f80490f724becb128729033652549b681cd13bd076631581fb1cf639b4360835c824f39dc7418e6f024e45320eace111cc239a42d6841523e5073681b851729860fc20dbcf631f9654347ed404581460ac4052804514bd06d60ee890a83370b8c9444197a1e6283a0cac003054a4bea0c6c8b9119e05fc463415d8006)) (q (ReplayFast.packedGroup 6 0x29e3709160806f0184004848b02c644c40b593e30a0a03b407283af256a15fc069845b0426085c14f82e1014e057488080370d2a1eb4a2783208013018405e800905d6113c0a38284817b018411980bd08fe1414273810d0e8908ce030847f0a0a139c12e8679017a04342758747084504362bf847f0a0a139c35886e50da102f60a385a28013098c03080bd08b6002404c9341251902f6030847f22c615fc22d8263017a0434119825f047631ac6458c8d06c2321212fc47f0a0a44bc312915f0ede0fdc272870d06760c12119c40d08b611fc282912f0466115c02483250e22097c1fb8e5106b600bc96b426380c211fc2bf82dd22c608ee0a3823a84bf09e41a181ed1d123a1c1b08e8284bb018407680bc84b34e5c83e873b0c36002205ec50520fa4e5c00383d30afe14140a380bd00321b42086c061028e08c4283847f021a2d7a12bc31920e907e601181f9049e01ba129c03d014509460378b450001081e003805e8187106c1a64051866a030a013c051004d03b602880ec840b0144103420180a20802036c05104090006036800080df01bc000406b80d60002039c073000107d60fa800083ff07fc00041f983f20002033c067000101960328000849f0ff4000402180420002011c023000100f601e8000822f045c20341a78716069a064c71901910566340815883874a940e1424d845e217211dc505049908d6127814e844b45b400b4219909a07420fbc49d002d0046340801083e745ac00b407180e21f12091c67d024502462c2809083e3055c8b941ef8ef2005a062c0c50069077e0ab90ca83bb175c1a2415d85d605720e6c4a7039907465438260836b461c00b406d807a01b2037c03d00dd01ae01e806a8243521c09041a584363e020cec16322ad06161538d1a82cb058c0b3415783be005a096c04907e904660ed8e2d0452387a065c31704550256374826f04be4a34b0f921925d100fe8fc823e807704ac18140178232005c014804905660a6c141805120fa470c21094cb08460b1401d83f503a233ac982816509c618d4186869705fe032201dc0d70746445c22a816f28ee18dc10b869701f208640884017805217fc01d85ab012a0afc1fb812d007e1af42e980cb002e171c1314017807e00a404a82bf07ee00ec2e9812d0196005c0c28051051606d201fc03b0816101c00b803b0052025415f83f7030a055c249812d00a20a2c065819d03ba00fa0cec02900920fd422082bf07ee096c07384ff08cd06162e880f482af04b400b80510052025415f828b08360fdc02483f50076102c1418157055e061429182512882096a0c2c029012a0afc20d803b0816061425d811500920fd40288283002e0fdc145812d02ae0abc0ce825122ba096a0cec029012a0afc0288017051606d40964185825a00a404a801700a20afc14583f7044a0b24a264157a72612dc11282c904ae08fc29184f9157504b601d840b080e005c0f78029012a0afc1fb8033083601241fa803b08160a0c0fb835d0d7a04b40f982af03d2510411d412d888205442608415272612dc0f884cf03d1025601d840b002e00a414d826519d6101c1fb8625056e0b1404a81ef03ee0a8c0f94095807600a42dc829b19d618947ee82c507ee0adc10885870816101c144938d0b5617fc04a812d0a4a09743818b03033a2ac2096cbbf095a1c0c12e4095807600a42dc829b19d618947ee82c507ee102c2038289271a16ac2ff827b0a4a12b201dc5ff00520a0c1358543007644a4014828304d600ec2af83db05120a6c0e885430bfe005c13282a700ae07bc04a861f03ee017ca3b95550b5a106c1ae82230d7a087c2fc85f7242a105437f81f3025a0f2c1564095802e00a4141826b0076157c162868900be025428181e8812b106c2a18270807700a4141826b002e01240ab803b012a00ca0abc0290536150c2ff826505060124159805128e6101c30f805f04a60f84162841b02ae17f412c403b80520a0c13585ff009200ec04ac185103900ee0148017050605441ed825304c62b4411181a5046a087c0ec832d012a00ea144c5ff002e00a41418151146e187c3b187570512160c129803304c650642d692030446069411a8393292607640a2803a851328dc30f802905361a149c685430bfe005c028855f040a0a240fb81550196242a144c55f125e15d2135c04904d509f63b58b9f0589082e49780cb03ed04c61188b9e81d703ac01a813d026208fa00bc029002e0464a38945705060a9c02483a309060fd400883d4802f005c13e802905060fdc15584dd01ae48bc028820a84fb005c01483f7083d09ae1fa8185874651da00bc02905360a0c153804900ae452411c8017055e0ab408c857f0a0a41f423f95e704f20fd422684e5017a051c28782fb07961a443b6412d8eda15bc162401780520a6c11c914900920acc028811900be04b424281832c9a039407695e70422085c1fa86ed085e48bc0c28143002e09aca0c827d037109ae01a82190f5a03c416742198a1612cc20d82c504620322096c0290232017c14d823922920124159828300a205bc7dd819b01ca035c18383f516a233ac2ab863500aa1a740968243231606e41b6836306de12fc285841b01920b12096c035028e005c09689ae84170394a21408d811a16e43594071879a01c20f0c703051100a6aa181e1069e) (ReplayFast.packedGroup 6 0x23405082b3061a0eac118921503364dd405582f721e6080c20d806b001e055416883008023004401e800300be187c129820701420acc0298063013e106c2ca80aba6ea066c0008073004638f204fc00300be187c0088207007a028402980630566027c2ca80a9a6ea066c8798678813f004402f8207007a028402980030c3e018c0c3817300e250e4203848509520c3417f856e80a7000c34194fb00a602a421481c080bf186c00140118006186c008405d85fe095a008c05d0022017c0ec804f0006187c74183bf01ce140c0558955019a095a02fc0030836017a008c05d0b6a02bc22d804f0006187c0ab804905360a0c159826b03364dd4008817506650176027805d0b6a116c0578e63244a384202ed1b1009d000e59a845b0006108a026d393074612da001c1c9030a0aa41858231009a04842dd849321e6000c0fd842105421f14051805d000e0cac871809f120603f43d48202813f256c04f8953088e412202ec25d12ba256c4b0895f1206194c02e89f283930134171842105421654186418582420724026818520fa0aa43e282310f5e07ea07cc0431c51013609094a5009a19f429480f88393048402581c9009a19f42da8b1b07e107260e484230982142c11881210b6a5924001c003173d0726211850b03da025c28582c5092646941104185a94a0486090842282eb0724102404d809a108202ec6a30d950136026804b00ba142c372876902ea219a02ec3f708460174090c4a5080d01760258505000608c40908029173e101c265805d19e642540c241758a5249a2026c681009a03e60258866809b1a0432585b100ba0fc2021c07d01f205d42bf847f009a44bc01e907d083e0abc003804307a60aa40e081370da105d657f825481f32a0c28282550a1607ec1128f9b0c2202d4249807d015e16ac85594d502ea3d6c07c81f8844b14147ce85b50a0a142c0fd82550c1608946e2823114a908961f884a30a0a095405a8b350496106c57e42219c62142c71341df8c120e9471740d3809e02d406941cf85b608aa0e3c04b0566525405040cb85b6032a0d3cb0f098a2c720aac04b0dd6174c2ed851b0f3d047690687ff0935043e07a806d02aa242a07cc04f045e034e040804e80f70e8c16a40779cce50d473c404f809e318c0268017009601dc203807b07ee186c15f82ab0996154c2a8842d1c3e219c0eb8455039e0b8c1008aa680f738bc03b804d1c5201ec30f87c5038e38c203dc07700920284203846f074604b41ed807b2162108ca5284ef0d7a129424c8e2680f716d4a18822104960c5203bce2f00f638ac1fb82ab1c5a16b40268e29082a110471480ed01ca01dc40484672726101426189b680f738b42d680170c0a0134714836103be388c2a1812d295a110488b816701f203949278e26809b01342828060809b013402b82251c5501360698057009a38945978347021d0136069816700ae005c018807b001201349048e1e809b186c30a804d07ba38c471386bd09fa11dc24c407b81a6059c02b8e2d021e01ec717410f8086389a069c05700a30144004405795fe005a025c02f084600bc02586470c720b9c16e82eb05760ae4282850b0e261a6c1158057007a034c21e830d004612145ab8b6f080e12cc10e81a680af00bc025850b05ce1414323871305ba08ac31c869b00ae10e466e4057805e012c28582e70a0a191c38982dd05d641d411586390d363d7402b80e7087246c468c82ab07ee097408540d3807a008421e404b821e08e408a8a290c8e034c02582dd05d641d446580e700fe317a069c10f145200bc4bb823900ae0ba417382dd023a4524100890701a60a3c11b837b1235047611c8115023a01fc645411d80ae28a401789770c0a08e408a807f1919043e11c8a2905ba00f421e80a1004204747ae8971285a043c1278962821f18e416e869d021d034e02b802f12ee034c483423985ba0bac15c8a2901de08e405bc945016e232a11cca2911c9011e02382390145097607e82048477206c73d42339eae50d47ad419d9eae3d8cac78f5a82d710dc07a9447156d058e0fa806a82bf3e6ca1a8f8882bb3e540a3c85b1f2504365928af90e3a2bea06fc90712e6106c28689770796034e1498950817b090499581e6815b034c056848507e2107c12781dd017902b605680d3083e108c12782790eae02f2056c009006e02b4069c50b001200dc06980bc815b094c24283f10422107c127848507e200f4050815f04a6037c0118215003e3b6407f80ac81bf00ac78d8a4681a710d435e848507e216ac01e80a102be094c11884eb0dea471431886390cd6197c0ca8211042a034c5a281b901be0d2407f84b3003e019420f40df80563724ac88e3481a70c8c08981f5005502f60048037090a0fc401e80a104a6084410a80bd0a16556c8e1841f096e12ec90c879d003e008c032802b1e362754588845f161d02f6129848522c6024c83b83f104220cfc2d5803d0142057c11880bd049e09e40d1830b01a64f5ca1c80de81a72e7c13e81ed1d0e09b474140bd884217fc13c81f9017a4f6c9dc8072817b00ac19e82ed1b92535471a4093800e0aaa01bc48507e200f4050815f0566094c22c8455040e001c31b86450c9204840fc955b29960afc38b802b043a0b6411886f52692085c0494009801200dc01e82ae806f002401b94330339))) (q (q (ReplayFast.packedGroup 6 0x107c15081c70149009602d8000803304ac0e84001807a000c00080370096011c20f80a1049e00bc0128019007211fc89782ad00a6067a01cc025005e000420f824f007a028401b800300720c3406880b11e36010c1058081000608bc113824d244a3f5a021c21d00562f0201cc0190002094c02581830072065431f867d25ea0d5201cc001006e000c211841f049e09e41378253015e085c0568485000e0cac00c804b05ca014c053802b00c60034aae8110803300f415980a1006e000400c805f26e9006620f80650006108c01e824f04f2094c2bf80f3042a007c04a8018804b000c0008423007a107c12782790142011c129804b006e00e42bf847f225e03cc1568211042e0094270831300320bec1c540258006000420f824f007215fc2db802504a6085c108803d014211fc897804700960ab4017842304f200dc029804300560bec1e5838b283202ea01cc02f00060004211841f049e09e412980370072121413780af22c6084410a805f01220f3c0ee84b680bf094c0578215090a458c000841f000e0cac0018423007a093c13c80a1008e012c895806500be029a048c0030122008c0b18ed9037e264425b40918056010e4688981124205f40c0821d11d20dec4ab4039807a02840cd8001083e093c186800305664dd406880ab00724d0405d4039800200f420f824f01420c3400182b326ea001c06880ab06560242017c0030002108c01e841f049e09e400382b30142012c01b8043005e00e419580a7061a4dd406880ab0162511c05440b180461a1a055c03d01ea06a4011806a8153012c0018279008602a4053cfe9015e0d0405340a9a6ea02465ea89f708be2f3a01cc003084609e494691ad01e6569a017c003006e000420f824f008600bc07980388087335c631827519b62cf4669402f807a0234000841f000e04dc2118091049e02840238253009600dc001804327aa018c033802f1f42096c06d8fa2805f000c0178261041207a413b823d04e6070a017c003288e09e42ff809f015200bc7d38f8904d23d7a054c003288e1d5c9a0819b2ab203e410e81a7037900be001809f2b560874137802e813f02d408c402f82ce00bc2d694d52a123d5a031c001084600f420f80070122000c0258253008e010c9ea9269049e0acc050805f042a02bc9ba819b1c7a01aa02fc01f09be10ac90c829d0335010e01e80a10046064426f816303ea1e742f7403780424b14044803d04a60284108820d0afe004606a830c800300f428282530142017c18680d1000200840bc80888003142c282803d00be0c3417f80a103360acc9ba8037008601c4129800300c6108403982790b36000410884e30579000601e82b30a0a028402f9375008600dc186819b0a160bfc03180010046000c210827900e6166c008807104a60af427780030d7a138c2598777042e0e24015830b02b5018e01e80a101a20bdc282832b0566142c129804b0006106c12790f30192138c25284af0b6e084410a843301aa1b74011802b0225017e02180110a1601c41298003090a02bc108821725da017c20d8063001a008c5468111005608c418584b30219018e01e804304a602bc108821700be093c20d92ed008e00dc24291630aba08540c1850500220acc050850b0096007c05880ff00c601ac85f806f81961eaa031c4ef000650b49eb9409063a44ac18980c9037607ac36e83490d7a2b340158e59061604ac6e480c508f1017e9768183090a00f415980a10a1601c4001842104f2017c0fc806309660444006800116da01ba01bc03d0142094c282804b054e081c0038093299609440e980c3004200da021c0110a16094c2828003008602bc10892ed013e001c049834d006d027e0fd809f2a1a0b14b1b8e6a813f543482640538046058a021c1fb007a028418680d7012654349128f3c802300f405081510a161414277801103f63eac20a804302ce0c3423d80d701264a8c7c640438006142c0088fa9058a3eac30285ad04a602bc10892ed1c6208bc85594d51f4a07e47b14011807a0acc050850b00e2094c00881f9049e108402185ab0816084410b821500a64bb40a9805f00c612cc088800d00de00040ff942c80c7000c031802b04622bda031c1430109017ea1493d700e5014e21085ff007a02842828167061a035401080f903c200ba021c24f084200f405082b30a1601c428284e3015e0c349ba82ff00e6166c15e402f81c638ba008c03d0142142c0388505000609e400884e3015e0c340cd82ff0f790046001850b04f201c4103850502d2011c1298211042e08540088f891f0e3e147c582090a3e4a943818f571e42303c01181ca8023142c03882070a0a000c13c8159065605a401e82b30142094c025802f09be007c008819b01fe12bca1c8085026100be0c380030042008c0d180f5288e1f6c0214011800609e40c380890346010c2238bd08007000c30d802f00a6025c008873b083e16d420380af094e0e5a029c02f002e00bc001861b054e187c2dd829b050651c42da845b022e011c123824b041e09ac0cd85df040a4a4c1188a37066e0f12017c003005e186c103402f80a616440d2858108b616d4378803d000600bc30f861b04a60fc4050830d0656120c240819b01560bdc17f93b30836437ca9984ab0151014e01e80030b6a116c2ca861f0c36094c0c383f1008e) (ReplayFast.packedGroup 6 0x1c64038800321860af2017c719005e032c38c803104462a5418781ce805f1c6401880710006008c0d9801700b600bc18d8755051e1c9c2c7874c80b700040188223218e00bc18d801700061c643aa828f02ae1c9ca5982790ba21dd4476402f8e32073a012c2bd00070094018822300061c6401780010322431c025804f007a07e401180a1003e02c402d806129a100be38c804b0062088c02380030322017401290c7005e005c0fc80fb03b1017600082ef05e20b7c10d829928621be202dc00103224e9c10f86f900b60774194402f80020efc01882230006431c38c802f00be08c437c93a7080e017408288e080bf00040c180470062088c001804b0e324ed4544833100b608b437982f90cce19ac16681b904f201ba017c0010062088c38c83bf0006431c0a68a89029243b4470802f01960de49d39585037100960188025002e446c05a405d80024ed45c1402f86e60da44704025805e0194018802f00ba0efc38c80250a06017a012c001004a28cc4a8405f800600bc018805d077e00f405081510566008c025818901ba01ac02980fd01620be202ec001016a08fa017c03d014200c435e802f016a13f4970959702ca0952017c6bd0a0204cc2504003800200c41118719005e022404580970016008400186f901420acc00b8061229605449ba805d02ce074411492171eb1017600b83bf03a900be00086bd00ea00bc0f281fd04820174161826680bb101c2379158805f000403a86bd0e3201ec203846f22b2389c73985030c160074017805f00ba02e203dc00100ea00c435e81191f6a04bc960407580ea01fc0008719011e3134018807b013e4a5c7da407b8002045438c801703c6019413f84fd0a1a25ca03ac0310d7a101c237807f00ea04ac05a4075802e4564032c001003a0912026c1cf01960c64039403980720132031c31b039d016601c895e809b15c4489829312bd00e62b887370e3a2582018c039009a00c400080610002092438c850d0f8a016400090f1084500c602680310071017e00b83bf0181016e00086310c761bca018c05b0e32017c01887c480bf016c38c87c5000209fc08d405b80021c6402d80610a19016e000843712f62544396897280b301644b0895f0e3e255202cc05913461ce44c440598e421cb44c3405791e2238439088ee809b00e438c829705b608c40e782f506fa0c6c18c804d00aa000421b87190a1a02dc3a0405580020182026c00100c2547a024c00121d9010e11882ff027e297a01cc0431256012448b872b0e5a249401c891e8093010c4958719039e0c6c48c89270e461c94492841b123d010e38c80708073106c48c4031800208d2012c2e505e208aa009c0b5009d000e1bf82308003000c000809b0049000e01880490086000400b80250096000c01c804f229203b402382830566004c0cd949504020aac09683f70aae4a4c8b18055039a049a018c001002e000c026804f2292015c7c480e51ebe00c402c4057800201340278025028a4524021816700ae3dfc3378f6080af000400b8003009a013c8a48025028a086412c8605254a2b44aad819c809b1ecc01240438002009408a814100fe013a01cc057000100b62a882be804b00040768043004a088c0008003007200b435e8435009a230c1c182d30cd622f437a81572386556c7d085ff0b963e8a026c02d11720094026833906a2231c11881ab238501360168039004a000400b8003009a016c29c81ed1b92371430884f70171016e02d855f009a000400b837d118e232402f88d70b32167c085405f8002005c001805f0e7a3ea496a817080bf000400b800301721cfc7d58fa9254a05c202dc04d2842235c02d837d118e017c7d2873f0e7a02e202fc00102ae22f403681af11a215b417d88d480b707b43448f7a809b0004aad86e903e63dea016c0391172009400088d90b460134461835f005a142caad841f097612fc150873b090a01ec050812d033627ec052402d80021f1446d802d118e017c118402d8cee0ad400082fd07364bdc3cd802d00e901362d188d9007222e4012849300b6013419c83590462231a02dc5a30a16556c20f84bb0542506424182b301424bc4179876c809b1f1492688db11ae1c6c351865303da1b3c1ba87cd118e1dcc18492f6807300940008017092600e402d8339009a233c28287c511b6017c46383bf00ca2364351806306d6493446288d70ca6390a031c04d119e019446584a300c60fc2032c04d119e12bc46540638072013446785050f8a236c000802500b6017c109838c80bf0ce400b80cb039e0c6c1ba837d117a235c46188d902ae075cad1404d8072016c45c802509de05fc211818d02ee06ac0e78b5f2ab2066a01cc02500021c6428591c32ab6107c467818d054206ac16d87530146028425d8b5f009a0bcc46d840b090a23340b7820f03361314063918b04ba071409a40258002005c001808b004a00e445f8807009e002402d850b119e13e41678dc480b708c418588c68073000400b808b0072034a012c02500870394000403981ce0002012c025117d00be073804e804b011c19c808b0002005c012828f051a0a0446a88c7118200e405a8037005e073a01bc017051a231c14781d702ae00da01cc8d50002005c0eb8157008e0ce4027802f279e00de18d830f11ae230c0748170805f142caad83cb0ec6)) (q (ReplayFast.packedGroup 6 0x3c00b91491f424dfc019401f8012108420f8767152d003e133804f003e003c9bf8e3e803f00040048e71009e39e427a80e700ee0a0c0a88188801f00048a4804f1ce201449948e1880130004004800f003710dca22400f801e004e00d8036801f000400f800f0026187c21b8055007a0284129804b001200ac01a8161007258f40bd897711960a4c5a2890680730004009800f073a053a01ac01f010100ae000803b010600d200fc001001e004c30f8421086e0154003832b0012007c01d802a806b000405e402b92e201fc143401f852225da009c0010006007c009802b067200e421b8055007a0284007800912f20c2401a8977052200ec4728149020203dc4a583950fca0f0a01ac0010c4a03d44ba820b02523c6c4978227295e3f5a00fc001007210dc0098055007a0acc0078009076e007c91a862501ea25cc4ba802f89fe04a200fc001003e0334077831300aa00f415980a126ea03dc025825322562d1427784370026251448d8003041e087419c894b005e0e5401a8326805f000406f8962803f000421b801f0292033a00fc001086e094c00f82111235007e004802f003e22fc0bd88de803f0004017804704a6060c2778039086e004c02a803d0142003c0258009076e083410e803f000e093c20d84590ab603d41f8808d068249a423781090ed6007c35e86d700ce19ec9c48160807f094c03984210c4a1d7471e83112a6500be01e802f014100e60008013007a0284129800f076e1dfc020803f0422087401c87592a6600bc0a440398002094c007803d0142004c004804b0072010401f8211076e010c0a490ed0089010e023867d007a028402582a50d2a0c7c34880f500e6001c2ad9269247e0fc2020c001001e00f405080130096094c023877f0cfa10dc02a802b00821d643ab8425000e093c195855b01ea0264934819b06821b5a020c00100560edca998197029100fe0008437123500e60cc8122806b47dc2a74013800201540fc8013004600f405084370322011c00f80ff020e445c049855b11ca000400483b7170652cc0bd939b048616dc1c481bb03620b2ca0c942d017d004e01e80a101620c32007c00100120c2c007801300360184013c001000639d499581fa80270004001800901c2018421b850d01da03c40fd400fa236002600780090026009c027809704924f7c044914b0016059c05081510002485c0ae402795fe003a009c013004a0e9400740138012006c01e80a104a6012c0078c63004e004c1288e2d0046387c9528e2e804f00040018009003638c4713800f049e001c7158e2503be009c716861f17420cac034897c804f5424717400f8012005c00781db003700849ce400f800200fa004c00100060024162823f001e2e8404b825501d64832007c001006a098400781db01d62b82007c001006a08fc13086c9002e00848a48089010e07a41118115101d0026004800f0036034c04b9149004e00e402080010006544caa58f968083000c7d585091f3900e60018fa90a123e6a013c4ef0002009c7d38ce91f29009e0008a19028d006e004801b001e00040018fab1f2e108c20f95130d763ea40fd861b031e010439d401b8012108c000800f0bfe187c312801b1f263e541b08f9080370004007801b004e3e840ab949d009e4524036816a804f07bca9b80332ac245240274009807a003c004802700fa02841298039043a084410680230162007c1f88109016500e6000800f0012009c012813d00fa006c813402580020092013c001004a006c01b8e2d0276009c70f860f03f238aa013c6c90276387c0fc8026806f00040108087029600c601e80a104a600840448087042200be08183f0804f173c7154013800600f402582530142108430f8cdf1c6200841284009801e004c013809700121aec71440278002025c71340138002004c012c01d1f29004e05a949c801f003c04b8dc922923d549528f7e801f2bfc7114003800200c4001802f04461c6400780890116025c00580210142005c0308043002604fc08082190ca20c2c4af816d06963ef2009c0010e3200c4001802f0446003c04580890016028403080430146052c0cd80130efe0e2c10b832f07e2518424840138002003c01882230112018400580a100061c64045804300e20af2007c001001e0524876805500061c643e288ed00c6015a007c0470062088c0178719002600ac158832d0662086c3e2800f043e102c0129183014100960008031005e004c015832d0446011c158821b0e320cc43e28003010a003c04e80ff003e009c00a850d083d0056000824f04f2064a007c031005e00ac19c80030e32005400780a1007200940e78063063201ac00b809f0eaa038401b40258062000c01781970efe009201cc1830196065c18882d716a9004e0188003005e088c38c85b50bce186c00980a1056600e2009c223002a00f410f801700da4a4c1968337002500e60018031044616d42f3861b0bd203cc38c8071080e060c03c8103291a02143308231004900be01780310446000c38c803900e20af40e780cb0f1900e6017803104461c6401c8191249a06fa01cc71900c6008c00b800300621c64038803900b20a442b84039805e00c411187192852324a017c0030e3201c4017805b004606cc00b877b0071016e018822300b62a54017871900e24934012405b805e) (q (ReplayFast.packedGroup 5 0x62c03b4003800a0054009800700aa005c001914900d1005e0028013000e005402a80272292000a009c00b000a003c00a8013007e007c011804a802b00140048019002a0134009801700d2009c09782af00de00e200cc005003a016a009c0050025005600280190042005200cc005049e001c03b8017005e01441348036802f42b403b4015800a002c007824f012e022413c80150422108c26c83f0801f0024050400b800a094a004c03d000b003c00b8029223e006400280170052002401f909500a1002600d8005002e00a4015800f035a09248a580550112002c18680cd05fe002200dc019000a005c014800f00864a9402b4019802e00a4007911f000a4524027801723620142002c055000a006400b8029001e4b5400d81b503e238948a482328037006400b8bad229200ca002c625006a006c00b800f229200a401682330452075c29281a1254a00147c591d51f39006e00b80290056003c00c804f0476006c27f80e70c0a01940c18257017100d631291448037013c00b94412362384200bc017003600b400785bb006a452407a929300da511c4854035805a034a00dc3f7023e006c02f841e805b50f4015c02b005a006401a81f1009d00b600c802b2a86011c07283f70506232415580d704ae0182015d543001e452400b802b0082011401d83f7005a532c0eb852505820afc564890a808300ac00b800f2292550c00d92d5008100ae00785bb002e452407a8079252601b4485401b8c4a532a007c00f003200aca1e801a8097012c128400980120752000c001058d01f6000816080f7000406c4003800606da00ec001003901e6000812880ef000c162407580960a92038c001086d01be000814880d3000c718406780122542032c00912b5018e0048b8480c300244a7405f8002143202ec0011ce5016e001800120b501660048b7a80af000c7d54051800639aa023c0011cc1011600180012081010e0018f62808300047e2403f8006390201dc00100063f4a01cc00911c100de0018e88806b0004737402f80063a0a00fc0031921006e01591b10002007c00d8f82803f51cc00f802b812e013a00fd1730002005c0ab9293219239ba00cc07d2236034c00b400f803201fc0074019801e0064040400f803e003c3128001001e007ca65914502be00ac8d8903e8057007ca65800f228a50f40af400f8006003c00b91491fca4dfc7d4401f8006003c00b914901ea4a4c036801f024a09e40158ac6803f0024007914900da005c949801f0542028c132802b03ee106c01781d1052900be000800f229201b400b9293021e00bc484402b801e005c8a4802b0c123e9c9bf8fe28057) (ReplayFast.packedGroup 3 0x40018139000a000c012812b0001000e03f800180aa00240018e7b0002002c00780050012000c6408e7903ce001c0258023254a38ea003c001000a00240018e7903ce001c1278e632a1239da004c00b000a003c0048021011208340188010800701ec002800f0006004c1278071002a00342708066801b0014000801700d6003401180ab074d005e0078005000203f403a8053062e03d478d80628027004c024811c802b01f463140038006003c002800900e201645d3876509c22eac03989e901fa0c5c23081c71749004e002801d00b900060018097073a0002001c0030032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32606 : (runProg 6 (evenMask 217) (s32606,get4 s32606 0) p32606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h72 h74 h80 h85 h98 h102 h103 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s32606 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4044 u8 8) u72 72),Z7674,(R u1 Z8 1)⟩,⟨Z1036,Z5032,Z1036,Z1036⟩,⟨(R u37 Z1879 37),Z5849,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2860,Z6897,Z2860,Z2860⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R Z4597 u42 42),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨Z1202,Z5334,Z1202,Z1202⟩,⟨(R u101 Z2307 101),Z6084,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7032 u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z647,(R (R Z4787 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1397 27),(R Z5468 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2451,Z6479,Z2451,Z2451⟩,⟨Z3213,(R Z7293 u80 80),Z3213,Z3213⟩⟩,⟨⟨Z796,(R (R Z4883 u8 8) u72 72),Z796,Z796⟩,⟨Z1543,(R Z5715 u36 36),Z1543,Z1543⟩,⟨Z2677,Z6774,Z2677,Z2677⟩,⟨Z3534,(R Z7443 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4184,Z7719,(R u65 Z62 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5083,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z5953,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨Z2900,(R Z6934 u80 80),Z2900,Z2900⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z4688,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1232,Z5370,Z1232,Z1232⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z6128,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨Z3105,(R Z7070 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4807 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1430 91),Z5502,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2554,Z6662,Z2554,Z2554⟩,⟨Z3268,Z7332,Z3268,Z3268⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R (R Z4902 u8 8) u72 72),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u27 Z1572 27),Z5751,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2695,Z6795,Z2695,Z2695⟩,⟨Z3619,(R Z7483 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4380,Z7786,(R u65 Z117 65)⟩,⟨(R u85 Z1125 85),(R Z5154 u36 36),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2170,Z6017,Z2170,Z2170⟩,⟨(R u121 Z2938 121),Z6958,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R Z4737 u8 8) u72 72),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨Z1307,Z5401,Z1307,Z1307⟩,⟨Z2382,(R Z6302 u80 80),Z2382,Z2382⟩,⟨Z3172,(R Z7093 u119 119),Z3172,Z3172⟩⟩,⟨⟨Z706,(R (R Z4826 u8 8) u72 72),Z706,Z706⟩,⟨Z1504,(R Z5544 u36 36),Z1504,Z1504⟩,⟨(R Z2593 u98 98),(R Z6712 u119 119),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3284,Z7385,Z3284,Z3284⟩⟩,⟨⟨Z935,Z4944,Z935,Z935⟩,⟨Z1627,(R Z5779 u36 36),Z1627,Z1627⟩,⟨Z2766,Z6830,Z2766,Z2766⟩,⟨Z3861,Z7518,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z177,Z4528,(R Z7846 u119 119),Z177⟩,⟨Z1141,Z5193,Z1141,Z1141⟩,⟨(R u44 Z2233 44),(R Z6043 u80 80),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2974 121),Z7003,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4757 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1380 91),Z5431,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2421,Z6354,Z2421,Z2421⟩,⟨Z3196,Z7142,Z3196,Z3196⟩⟩,⟨⟨Z764,(R (R Z4858 u8 8) u72 72),Z764,Z764⟩,⟨Z1520,(R (R Z5608 u36 36) u42 42),Z1520,Z1520⟩,⟨Z2648,Z6734,Z2648,Z2648⟩,⟨Z3306,(R (R Z7409 u80 80) u119 119),Z3306,Z3306⟩⟩,⟨⟨Z1013,(R Z5002 u36 36),Z1013,Z1013⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5805 u42 42),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2797,(R Z6876 u119 119),Z2797,Z2797⟩,⟨(R (R Z3992 u8 8) u72 72),Z7563,(R (R Z3992 u8 8) u72 72),(R (R Z3992 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R Z4081 u36 36),Z7678,(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨Z1040,Z5043,Z1040,Z1040⟩,⟨(R u101 Z1899 101),Z5853,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2866,(R Z6917 u80 80),Z2866,Z2866⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4624,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1208,Z5341,Z1208,Z1208⟩,⟨(R u101 Z2316 101),Z6088,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u44 Z3069 44),(R Z7036 u119 119),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z657,(R (R Z4792 u8 8) u72 72),Z657,Z657⟩,⟨(R u27 Z1401 27),(R Z5477 u42 42),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u104 Z2469 104),Z6512,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3234,(R Z7301 u80 80),Z3234,Z3234⟩⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R (R Z4888 u8 8) u72 72),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨Z1547,Z5732,Z1547,Z1547⟩,⟨Z2681,Z6778,Z2681,Z2681⟩,⟨Z3566,(R Z7458 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z4272,Z7723,Z88⟩,⟨Z1108,Z5090,Z1108,Z1108⟩,⟨(R u121 Z2093 121),Z5958,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u104 Z2904 104),(R Z6941 u80 80),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z406,Z4704,Z406,Z406⟩,⟨Z1242,(R Z5376 u36 36),Z1242,Z1242⟩,⟨Z2361,Z6154,Z2361,Z2361⟩,⟨(R u121 Z3132 121),(R Z7077 u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z681,(R (R Z4811 u8 8) u72 72),Z681,Z681⟩,⟨(R Z1469 u21 21),Z5507,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2568,(R Z6682 u119 119),Z2568,Z2568⟩,⟨Z3272,Z7339,Z3272,Z3272⟩⟩,⟨⟨Z913,Z4908,Z913,Z913⟩,⟨(R u91 Z1586 91),(R (R Z5755 u36 36) u42 42),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2699,Z6802,Z2699,Z2699⟩,⟨Z3776,(R Z7487 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4428,Z7793,(R u65 Z127 65)⟩,⟨(R u85 Z1129 85),(R Z5163 u42 42),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u44 Z2177 44),(R Z6022 u119 119),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2942 121),Z6977,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1329,Z5405,Z1329,Z1329⟩,⟨Z2394,(R Z6308 u80 80),Z2394,Z2394⟩,⟨Z3178,Z7112,Z3178,Z3178⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z4838 u8 8) u72 72),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1508,(R Z5548 u36 36),Z1508,Z1508⟩,⟨Z2601,Z6717,Z2601,Z2601⟩,⟨Z3294,(R Z7390 u119 119),Z3294,Z3294⟩⟩,⟨⟨(R u91 Z967 91),Z4948,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1643,(R Z5785 u36 36),Z1643,Z1643⟩,⟨(R (R Z2776 u38 38) u182 182),Z6836,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,⟨Z3874,Z7536,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z187,Z4544,Z7850,Z187⟩,⟨Z1167,Z5297,Z1167,Z1167⟩,⟨(R (R u44 (R Z2246 u42 42) 44) u172 172),Z6056,(R (R u44 (R Z2246 u42 42) 44) u172 172),(R (R u44 (R Z2246 u42 42) 44) u172 172)⟩,⟨(R u121 Z2978 121),(R Z7007 u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4762 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1384 91),Z5440,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2430 u103 103),Z6385,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3200,Z7160,Z3200,Z3200⟩⟩,⟨⟨Z770,(R (R (R Z4864 u8 8) u36 36) u72 72),Z770,Z770⟩,⟨Z1530,Z5640,Z1530,Z1530⟩,⟨Z2654,Z6742,Z2654,Z2654⟩,⟨Z3311,(R Z7428 u80 80),Z3311,Z3311⟩⟩,⟨⟨Z1019,(R (R Z5012 u36 36) u42 42),Z1019,Z1019⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),(R Z5813 u42 42),(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨(R Z2804 u102 102),Z6880,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨(R (R Z4008 u8 8) u72 72),Z7637,(R (R Z4008 u8 8) u72 72),(R (R Z4008 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4108,Z7684,(R u65 Z23 65)⟩,⟨(R u85 Z1072 85),Z5053,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1970 37),Z5860,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2874,Z6923,Z2874,Z2874⟩⟩,⟨⟨Z317,Z4656,Z317,Z317⟩,⟨Z1216,Z5357,Z1216,Z1216⟩,⟨Z2325,Z6100,Z2325,Z2325⟩,⟨Z3091,Z7057,Z3091,Z3091⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4796 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1422 91),Z5488,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2499 57),Z6586,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3259 u119 119),(R (R Z7305 u80 80) u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4893 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1551,Z5737,Z1551,Z1551⟩,⟨Z2686,(R Z6784 u80 80),Z2686,Z2686⟩,⟨Z3575,(R Z7475 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4300,Z7727,(R u1 Z92 1)⟩,⟨Z1112,(R Z5106 u42 42),Z1112,Z1112⟩,⟨(R u121 Z2109 121),(R Z5972 u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2930 121),(R Z6945 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4720,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1252 u72 72),(R Z5381 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2368,(R Z6234 u80 80),Z2368,Z2368⟩,⟨(R u121 Z3142 121),(R Z7081 u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z685,(R (R Z4815 u8 8) u72 72),Z685,Z685⟩,⟨Z1483,Z5518,Z1483,Z1483⟩,⟨Z2580,Z6690,Z2580,Z2580⟩,⟨Z3276,Z7347,Z3276,Z3276⟩⟩,⟨⟨Z924,Z4913,Z924,Z924⟩,⟨(R u91 Z1596 91),(R Z5764 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2732 101),Z6818,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3829,Z7506,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,Z4456,Z7833,Z141⟩,⟨Z1133,Z5176,Z1133,Z1133⟩,⟨Z2214,Z6029,Z2214,Z2214⟩,⟨Z2946,Z6981,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4745 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1354 u74 74),Z5411,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2406 u175 175),(R Z6334 u80 80),(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3183,(R Z7116 u119 119),Z3183,Z3183⟩⟩,⟨⟨Z724,(R (R (R Z4850 u8 8) u42 42) u72 72),Z724,Z724⟩,⟨Z1512,Z5587,Z1512,Z1512⟩,⟨Z2623,Z6725,Z2623,Z2623⟩,⟨Z3298,(R Z7395 u119 119),Z3298,Z3298⟩⟩,⟨⟨(R u91 Z980 91),(R Z4957 u42 42),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1653 u80 80),(R Z5792 u42 42),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2780,Z6853,Z2780,Z2780⟩,⟨Z3881,Z7554,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z191,(R (R Z4556 u36 36) u42 42),Z191,Z191⟩,⟨(R u85 Z1176 85),Z5320,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z2278 37),Z6068,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2982 121),Z7024,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4767 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1389 91),(R Z5455 u42 42),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2436 44),Z6398,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3204,(R Z7165 u119 119),Z3204,Z3204⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4868 u8 8) u42 42) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1534,Z5660,Z1534,Z1534⟩,⟨Z2662,(R Z6746 u119 119),Z2662,Z2662⟩,⟨Z3316,(R (R Z7432 u80 80) u119 119),Z3316,Z3316⟩⟩,⟨⟨Z1027,(R Z5020 u36 36),Z1027,Z1027⟩,⟨(R Z1814 u103 103),Z5824,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2815,Z6885,Z2815,Z2815⟩,⟨(R (R Z4020 u8 8) u72 72),(R Z7641 u119 119),(R (R Z4020 u8 8) u72 72),(R (R Z4020 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4168,Z7702,(R u65 Z31 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5076,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1974 37),Z5865,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2896,Z6929,Z2896,Z2896⟩⟩,⟨⟨(R (R Z324 u8 8) u135 135),Z4672,(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨(R (R Z1225 u8 8) u152 152),Z5366,(R (R Z1225 u8 8) u152 152),(R (R Z1225 u8 8) u152 152)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z6116,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨Z3100,Z7065,Z3100,Z3100⟩⟩,⟨⟨Z673,(R (R (R Z4803 u8 8) u36 36) u72 72),Z673,Z673⟩,⟨(R u91 Z1426 91),Z5496,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2529 121),Z6598,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3264,Z7315,Z3264,Z3264⟩⟩,⟨⟨Z884,(R (R Z4898 u8 8) u72 72),Z884,Z884⟩,⟨(R u27 Z1559 27),Z5747,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2690,(R Z6790 u80 80),Z2690,Z2690⟩,⟨Z3596,(R Z7479 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4328,Z7731,(R u1 Z103 1)⟩,⟨Z1121,Z5136,Z1121,Z1121⟩,⟨(R (R Z2166 u74 74) u108 108),Z5996,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2934 121),Z6953,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R Z4733 u8 8) u72 72),(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5386 u42 42),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2377 u102 102),Z6282,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3150 121),Z7089,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4820 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1500,Z5530,Z1500,Z1500⟩,⟨Z2589,(R Z6702 u119 119),Z2589,Z2589⟩,⟨Z3280,Z7352,Z3280,Z3280⟩⟩,⟨⟨Z931,Z4939,Z931,Z931⟩,⟨Z1620,(R Z5774 u36 36),Z1620,Z1620⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6825,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3841,(R Z7510 u119 119),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),Z4500,(R Z7840 u119 119),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨Z1137,Z5187,Z1137,Z1137⟩,⟨(R Z2221 u108 108),Z6038,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2951 57),Z6988,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4749 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1358 u74 74),Z5415,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2412,(R (R Z6342 u80 80) u119 119),Z2412,Z2412⟩,⟨Z3192,Z7125,Z3192,Z3192⟩⟩,⟨⟨Z733,(R (R Z4854 u8 8) u72 72),Z733,Z733⟩,⟨Z1516,Z5602,Z1516,Z1516⟩,⟨Z2644,(R Z6729 u119 119),Z2644,Z2644⟩,⟨Z3302,(R Z7405 u80 80),Z3302,Z3302⟩⟩,⟨⟨Z1002,Z4975,Z1002,Z1002⟩,⟨(R Z1657 u80 80),(R Z5799 u42 42),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2786,Z6871,Z2786,Z2786⟩,⟨(R (R Z3976 u8 8) u72 72),(R Z7559 u119 119),(R (R Z3976 u8 8) u72 72),(R (R Z3976 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4584 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1186 85),Z5325,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z2290 37),Z6080,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7028,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z622,(R (R Z4783 u8 8) u72 72),Z622,Z622⟩,⟨(R u91 Z1393 91),Z5462,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2442 44),Z6470,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3208,Z7169,Z3208,Z3208⟩⟩,⟨⟨Z783,(R (R (R Z4873 u8 8) u42 42) u72 72),Z783,Z783⟩,⟨Z1539,Z5696,Z1539,Z1539⟩,⟨(R (R Z2672 u36 36) u180 180),Z6767,(R (R Z2672 u36 36) u180 180),(R (R Z2672 u36 36) u180 180)⟩,⟨Z3508,(R Z7439 u80 80),Z3508,Z3508⟩⟩,⟨⟨Z1031,(R Z5025 u42 42),Z1031,Z1031⟩,⟨(R u104 Z1851 104),Z5840,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2829 u183 183),Z6890,(R Z2829 u183 183),(R Z2829 u183 183)⟩,⟨(R (R Z4032 u8 8) u72 72),Z7656,(R (R Z4032 u8 8) u72 72),(R (R Z4032 u8 8) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4048 u8 8) u72 72),Z7675,(R u1 Z9 1)⟩,⟨Z1037,Z5038,Z1037,Z1037⟩,⟨(R u37 Z1885 37),Z5850,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2861,Z6898,Z2861,Z2861⟩⟩,⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),(R Z4608 u42 42),(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨Z1203,Z5337,Z1203,Z1203⟩,⟨(R u101 Z2310 101),Z6085,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7033,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z648,(R (R Z4788 u8 8) u72 72),Z648,Z648⟩,⟨(R u27 Z1398 27),(R Z5472 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2454 44),Z6482,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3219,(R Z7295 u80 80),Z3219,Z3219⟩⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R (R Z4884 u8 8) u72 72),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨Z1544,(R Z5716 u36 36),Z1544,Z1544⟩,⟨Z2678,Z6775,Z2678,Z2678⟩,⟨Z3539,(R Z7455 u80 80),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4240,Z7720,(R u65 Z64 65)⟩,⟨Z1095,Z5084,Z1095,Z1095⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z5954,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u104 Z2901 104),(R Z6935 u80 80),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z4692,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1234,Z5371,Z1234,Z1234⟩,⟨Z2356,Z6134,Z2356,Z2356⟩,⟨(R u57 Z3106 57),(R Z7071 u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4808 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1446,Z5504,Z1446,Z1446⟩,⟨(R u34 Z2557 34),Z6664,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3269,Z7334,Z3269,Z3269⟩⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R (R Z4903 u8 8) u72 72),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R u91 Z1580 91),Z5752,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2696,Z6797,Z2696,Z2696⟩,⟨Z3620,(R (R Z7484 u80 80) u119 119),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4408,Z7788,(R u65 Z118 65)⟩,⟨(R u85 Z1126 85),(R Z5158 u42 42),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u44 Z2171 44),Z6018,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2939 121),Z6971,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z512,(R (R Z4738 u8 8) u72 72),Z512,Z512⟩,⟨(R u10 Z1321 10),Z5402,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2386,(R Z6303 u80 80),Z2386,Z2386⟩,⟨Z3173,Z7094,Z3173,Z3173⟩⟩,⟨⟨Z707,(R (R Z4827 u8 8) u72 72),Z707,Z707⟩,⟨Z1505,(R Z5545 u36 36),Z1505,Z1505⟩,⟨Z2594,Z6713,Z2594,Z2594⟩,⟨(R Z3289 u192 192),(R Z7386 u119 119),(R Z3289 u192 192),(R Z3289 u192 192)⟩⟩,⟨⟨(R u27 Z941 27),Z4945,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1628,(R Z5780 u36 36),Z1628,Z1628⟩,⟨Z2768,Z6833,Z2768,Z2768⟩,⟨Z3862,Z7519,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z181,Z4532,Z7847,Z181⟩,⟨Z1147,Z5211,Z1147,Z1147⟩,⟨(R u44 Z2242 44),(R Z6044 u80 80),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2975 121),Z7004,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1381 91),Z5432,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2424,Z6358,Z2424,Z2424⟩,⟨Z3197,(R Z7143 u119 119),Z3197,Z3197⟩⟩,⟨⟨Z765,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),Z765,Z765⟩,⟨Z1527,(R Z5611 u36 36),Z1527,Z1527⟩,⟨Z2649,Z6736,Z2649,Z2649⟩,⟨Z3308,(R Z7410 u80 80),Z3308,Z3308⟩⟩,⟨⟨Z1014,(R Z5003 u42 42),Z1014,Z1014⟩,⟨Z1765,(R Z5807 u42 42),Z1765,Z1765⟩,⟨(R Z2800 u102 102),Z6877,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨(R (R Z3996 u8 8) u72 72),(R Z7564 u119 119),(R (R Z3996 u8 8) u72 72),(R (R Z3996 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4088 u42 42),Z7679,(R u65 Z19 65)⟩,⟨Z1041,Z5044,Z1041,Z1041⟩,⟨(R u101 Z1901 101),Z5854,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2868,Z6918,Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4636,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1210,Z5346,Z1210,Z1210⟩,⟨(R u101 Z2317 101),Z6090,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u44 Z3072 44),(R Z7053 u80 80),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z660,(R (R Z4793 u8 8) u72 72),Z660,Z660⟩,⟨(R u27 Z1403 27),(R Z5478 u42 42),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u104 Z2475 104),Z6518,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3240,(R Z7302 u80 80),Z3240,Z3240⟩⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R (R Z4889 u8 8) u72 72),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨Z1548,Z5734,Z1548,Z1548⟩,⟨Z2683,(R Z6779 u80 80),Z2683,Z2683⟩,⟨Z3568,(R (R Z7459 u80 80) u119 119),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4288,Z7724,(R u1 Z89 1)⟩,⟨Z1109,Z5091,Z1109,Z1109⟩,⟨(R u121 Z2100 121),(R Z5969 u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u104 Z2905 104),(R Z6942 u80 80),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4708,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1248 u72 72),(R Z5377 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2362,Z6158,Z2362,Z2362⟩,⟨(R u121 Z3136 121),(R Z7078 u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4812 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u85 Z1475 85),Z5508,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2571,(R Z6684 u119 119),Z2571,Z2571⟩,⟨Z3273,Z7340,Z3273,Z3273⟩⟩,⟨⟨Z920,Z4910,Z920,Z920⟩,⟨(R u91 Z1590 91),(R (R Z5758 u36 36) u42 42),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2700,Z6803,Z2700,Z2700⟩,⟨Z3780,(R (R Z7488 u80 80) u119 119),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4444,(R Z7794 u119 119),(R u65 Z129 65)⟩,⟨(R u85 Z1130 85),Z5171,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u44 Z2179 44),(R Z6024 u119 119),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2943 121),Z6978,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4742 u8 8) u42 42) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1344,Z5407,Z1344,Z1344⟩,⟨Z2398,(R Z6316 u80 80),Z2398,Z2398⟩,⟨Z3179,Z7113,Z3179,Z3179⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R (R Z4840 u8 8) u42 42) u72 72),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1509,Z5578,Z1509,Z1509⟩,⟨Z2606,Z6719,Z2606,Z2606⟩,⟨Z3295,Z7391,Z3295,Z3295⟩⟩,⟨⟨(R u91 Z971 91),Z4950,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1645,(R Z5787 u36 36),Z1645,Z1645⟩,⟨(R (R Z2777 u38 38) u182 182),(R Z6837 u119 119),(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,⟨Z3875,Z7538,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4548,(R Z7851 u119 119),(R Z188 u72 72)⟩,⟨Z1168,Z5314,Z1168,Z1168⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z6058,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2979 121),Z7008,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z4764 u8 8) u72 72),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1385 91),Z5441,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2432 u103 103),Z6387,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3201,(R Z7161 u119 119),Z3201,Z3201⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1531,Z5641,Z1531,Z1531⟩,⟨Z2656,Z6743,Z2656,Z2656⟩,⟨Z3312,(R Z7429 u80 80),Z3312,Z3312⟩⟩,⟨⟨Z1022,(R Z5013 u36 36),Z1022,Z1022⟩,⟨Z1811,Z5818,Z1811,Z1811⟩,⟨(R Z2805 u102 102),(R Z6881 u119 119),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨(R (R (R Z4009 u8 8) u36 36) u72 72),Z7638,(R (R (R Z4009 u8 8) u36 36) u72 72),(R (R (R Z4009 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R Z7685 u119 119),(R u65 Z25 65)⟩,⟨(R u85 Z1077 85),Z5055,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1971 37),Z5861,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2877,Z6926,Z2877,Z2877⟩⟩,⟨⟨(R (R Z321 u8 8) u135 135),Z4660,(R (R Z321 u8 8) u135 135),(R (R Z321 u8 8) u135 135)⟩,⟨Z1219,Z5359,Z1219,Z1219⟩,⟨Z2329,(R Z6110 u80 80),Z2329,Z2329⟩,⟨Z3093,Z7062,Z3093,Z3093⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4797 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1423 91),Z5489,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2516 121),Z6590,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3260,(R Z7306 u80 80),Z3260,Z3260⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4894 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1552,Z5741,Z1552,Z1552⟩,⟨Z2687,(R Z6787 u80 80),Z2687,Z2687⟩,⟨Z3579,(R Z7476 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4304,(R Z7728 u119 119),(R u1 Z99 1)⟩,⟨Z1113,Z5115,Z1113,Z1113⟩,⟨Z2112,Z5974,Z2112,Z2112⟩,⟨(R u121 Z2931 121),Z6947,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4724,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1253 u72 72),(R Z5382 u42 42),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2371,(R Z6236 u80 80),Z2371,Z2371⟩,⟨(R u121 Z3143 121),Z7083,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z686,(R (R (R Z4816 u8 8) u36 36) u72 72),Z686,Z686⟩,⟨(R u85 Z1487 85),Z5519,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2582,(R Z6694 u119 119),Z2582,Z2582⟩,⟨Z3277,Z7348,Z3277,Z3277⟩⟩,⟨⟨Z925,Z4914,Z925,Z925⟩,⟨(R u91 Z1597 91),(R Z5767 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2734 101),Z6820,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3830,Z7507,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z4460,(R Z7835 u119 119),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1134,Z5177,Z1134,Z1134⟩,⟨(R Z2217 u108 108),Z6030,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2947 57),Z6983,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4746 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1355,Z5412,Z1355,Z1355⟩,⟨(R Z2407 u175 175),(R Z6336 u80 80),(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨Z3186,Z7119,Z3186,Z3186⟩⟩,⟨⟨Z726,(R (R Z4851 u8 8) u72 72),Z726,Z726⟩,⟨Z1513,Z5591,Z1513,Z1513⟩,⟨Z2630,Z6726,Z2630,Z2630⟩,⟨Z3299,(R Z7399 u80 80),Z3299,Z3299⟩⟩,⟨⟨(R u91 Z982 91),Z4959,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1654,(R Z5793 u42 42),Z1654,Z1654⟩,⟨Z2781,Z6855,Z2781,Z2781⟩,⟨Z3883,Z7556,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4564 u36 36),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1177 85),Z5321,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z2281 37),Z6077,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2998,(R Z7025 u119 119),Z2998,Z2998⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4773 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1390 91),Z5458,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,Z6400,Z2438,Z2438⟩,⟨Z3205,Z7166,Z3205,Z3205⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4869 u8 8) u42 42) u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1536,Z5661,Z1536,Z1536⟩,⟨Z2665,Z6747,Z2665,Z2665⟩,⟨Z3339,(R Z7433 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z1028,(R Z5021 u42 42),Z1028,Z1028⟩,⟨Z1815,Z5828,Z1815,Z1815⟩,⟨Z2824,(R Z6886 u80 80),Z2824,Z2824⟩,⟨(R (R Z4021 u8 8) u72 72),Z7642,(R (R Z4021 u8 8) u72 72),(R (R Z4021 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4172,(R Z7703 u119 119),(R u65 Z32 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5077,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 Z2054 104),Z5869,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u104 Z2897 104),(R Z6930 u119 119),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z326 u135 135),Z4676,(R Z326 u135 135),(R Z326 u135 135)⟩,⟨(R (R Z1226 u8 8) u152 152),Z5367,(R (R Z1226 u8 8) u152 152),(R (R Z1226 u8 8) u152 152)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z6122,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨(R Z3101 u108 108),(R Z7066 u119 119),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z674,(R (R (R Z4804 u8 8) u42 42) u72 72),Z674,Z674⟩,⟨(R u91 Z1427 91),Z5497,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2537,Z6600,Z2537,Z2537⟩,⟨Z3265,Z7316,Z3265,Z3265⟩⟩,⟨⟨Z894,(R (R Z4899 u8 8) u72 72),Z894,Z894⟩,⟨(R u27 Z1560 27),Z5748,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2691,(R (R Z6791 u80 80) u119 119),Z2691,Z2691⟩,⟨Z3614,(R Z7480 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4348,(R Z7732 u119 119),(R u1 Z104 1)⟩,⟨(R u85 Z1122 85),Z5146,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6012,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2935 121),Z6954,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R Z4734 u8 8) u72 72),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5397,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2379 u102 102),(R Z6294 u80 80),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3155,Z7090,Z3155,Z3155⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4821 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1501,Z5537,Z1501,Z1501⟩,⟨(R Z2590 u98 98),(R Z6704 u119 119),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3281,Z7365,Z3281,Z3281⟩⟩,⟨⟨Z932,Z4940,Z932,Z932⟩,⟨Z1621,(R Z5775 u36 36),Z1621,Z1621⟩,⟨Z2753,Z6826,Z2753,Z2753⟩,⟨Z3858,Z7511,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z4504,(R Z7842 u119 119),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1138,Z5190,Z1138,Z1138⟩,⟨Z2222,Z6040,Z2222,Z2222⟩,⟨(R u57 Z2953 57),Z6989,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z560,(R (R Z4750 u8 8) u72 72),Z560,Z560⟩,⟨(R u27 Z1377 27),Z5417,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2414,(R (R Z6344 u80 80) u119 119),Z2414,Z2414⟩,⟨Z3193,(R Z7126 u119 119),Z3193,Z3193⟩⟩,⟨⟨Z739,(R (R Z4855 u8 8) u72 72),Z739,Z739⟩,⟨Z1517,Z5605,Z1517,Z1517⟩,⟨(R Z2645 u119 119),Z6730,(R Z2645 u119 119),(R Z2645 u119 119)⟩,⟨Z3303,(R Z7406 u80 80),Z3303,Z3303⟩⟩,⟨⟨Z1004,(R Z4982 u42 42),Z1004,Z1004⟩,⟨(R Z1658 u80 80),(R Z5802 u42 42),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2790,(R Z6872 u119 119),Z2790,Z2790⟩,⟨(R (R Z3980 u8 8) u72 72),Z7560,(R (R Z3980 u8 8) u72 72),(R (R Z3980 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4588 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1188 85),Z5326,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z2291 37),Z6081,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7029 u119 119),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z640 u141 141),(R (R Z4784 u8 8) u72 72),(R Z640 u141 141),(R Z640 u141 141)⟩,⟨Z1394,Z5463,Z1394,Z1394⟩,⟨Z2445,Z6474,Z2445,Z2445⟩,⟨Z3209,(R Z7170 u119 119),Z3209,Z3209⟩⟩,⟨⟨Z789,(R (R (R Z4875 u8 8) u42 42) u72 72),Z789,Z789⟩,⟨Z1540,(R (R Z5708 u36 36) u42 42),Z1540,Z1540⟩,⟨(R (R Z2673 u36 36) u180 180),Z6768,(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,⟨Z3510,(R Z7440 u80 80),Z3510,Z3510⟩⟩,⟨⟨Z1033,(R Z5026 u42 42),Z1033,Z1033⟩,⟨Z1854,Z5841,Z1854,Z1854⟩,⟨(R Z2830 u183 183),Z6892,(R Z2830 u183 183),(R Z2830 u183 183)⟩,⟨(R (R Z4033 u8 8) u72 72),Z7657,(R (R Z4033 u8 8) u72 72),(R (R Z4033 u8 8) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4052,(R Z7676 u119 119),(R u1 Z10 1)⟩,⟨Z1038,Z5039,Z1038,Z1038⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z5851,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨Z2863,(R Z6899 u119 119),Z2863,Z2863⟩⟩,⟨⟨Z290,(R Z4612 u42 42),Z290,Z290⟩,⟨Z1205,Z5338,Z1205,Z1205⟩,⟨(R u101 Z2311 101),Z6086,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,(R Z7034 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z654,(R (R (R Z4789 u8 8) u36 36) u72 72),Z654,Z654⟩,⟨(R u27 Z1399 27),(R Z5473 u42 42),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u104 Z2463 104),(R Z6486 u119 119),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3220,(R Z7296 u80 80),Z3220,Z3220⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R (R Z4886 u8 8) u72 72),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨Z1545,(R Z5719 u42 42),Z1545,Z1545⟩,⟨Z2679,Z6776,Z2679,Z2679⟩,⟨Z3563,(R Z7456 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4244,(R Z7721 u119 119),(R u65 Z67 65)⟩,⟨Z1106,Z5085,Z1106,Z1106⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5955,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u104 Z2902 104),(R Z6937 u80 80),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z4696,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1236,Z5372,Z1236,Z1236⟩,⟨Z2358,Z6146,Z2358,Z2358⟩,⟨(R u57 Z3112 57),(R Z7073 u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z679,(R (R Z4809 u8 8) u72 72),Z679,Z679⟩,⟨Z1447,Z5505,Z1447,Z1447⟩,⟨(R u34 Z2560 34),Z6672,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3270,Z7337,Z3270,Z3270⟩⟩,⟨⟨(R (R Z909 u2 2) u146 146),Z4904,(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R u91 Z1584 91),(R (R Z5753 u36 36) u42 42),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2697,Z6800,Z2697,Z2697⟩,⟨Z3739,(R Z7485 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4412,Z7790,(R u65 Z125 65)⟩,⟨(R u85 Z1127 85),(R Z5160 u42 42),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2172 44),Z6019,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2940 121),Z6973,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4739 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u10 Z1324 10),Z5403,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2388,(R Z6304 u80 80),Z2388,Z2388⟩,⟨Z3174,Z7107,Z3174,Z3174⟩⟩,⟨⟨Z717,(R (R (R Z4829 u8 8) u42 42) u72 72),Z717,Z717⟩,⟨Z1506,(R Z5546 u36 36),Z1506,Z1506⟩,⟨Z2595,Z6715,Z2595,Z2595⟩,⟨Z3291,Z7388,Z3291,Z3291⟩⟩,⟨⟨(R u27 Z945 27),Z4946,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1629,(R Z5782 u36 36),Z1629,Z1629⟩,⟨Z2771,Z6834,Z2771,Z2771⟩,⟨Z3864,Z7533,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z182,Z4536,(R Z7848 u119 119),Z182⟩,⟨Z1148,(R Z5269 u36 36),Z1148,Z1148⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z6046,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2976 121),Z7005,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R (R Z4759 u8 8) u42 42) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1382 91),(R Z5433 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2427,Z6366,Z2427,Z2427⟩,⟨Z3198,Z7158,Z3198,Z3198⟩⟩,⟨⟨Z766,(R (R (R Z4862 u8 8) u36 36) u72 72),Z766,Z766⟩,⟨Z1528,Z5632,Z1528,Z1528⟩,⟨Z2651,Z6737,Z2651,Z2651⟩,⟨Z3309,(R Z7423 u80 80),Z3309,Z3309⟩⟩,⟨⟨Z1016,Z5005,Z1016,Z1016⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),(R Z5808 u42 42),(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨(R Z2802 u102 102),Z6878,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨(R (R Z4000 u8 8) u72 72),Z7565,(R (R Z4000 u8 8) u72 72),(R (R Z4000 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,Z7682,(R u65 Z21 65)⟩,⟨(R u85 Z1069 85),Z5047,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z5857,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨Z2870,Z6920,Z2870,Z2870⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4640,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1212,Z5350,Z1212,Z1212⟩,⟨(R u101 Z2320 101),(R Z6094 u119 119),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3074,Z7054,Z3074,Z3074⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4794 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1404 27),(R Z5480 u42 42),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6526 u119 119),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3247,(R Z7303 u80 80),Z3247,Z3247⟩⟩,⟨⟨Z830,(R (R Z4890 u8 8) u72 72),Z830,Z830⟩,⟨Z1549,Z5735,Z1549,Z1549⟩,⟨Z2684,(R Z6781 u80 80),Z2684,Z2684⟩,⟨Z3572,(R Z7460 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4292,(R Z7725 u119 119),(R u1 Z90 1)⟩,⟨Z1110,(R Z5093 u42 42),Z1110,Z1110⟩,⟨(R u121 Z2102 121),(R Z5970 u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2907 u119 119),(R Z6943 u80 80),(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4712,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1250 u72 72),(R Z5378 u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2365,(R Z6162 u119 119),Z2365,Z2365⟩,⟨(R u121 Z3137 121),(R Z7079 u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4813 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u85 Z1481 85),Z5509,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2574,Z6686,Z2574,Z2574⟩,⟨Z3274,(R Z7341 u119 119),Z3274,Z3274⟩⟩,⟨⟨Z921,(R Z4911 u36 36),Z921,Z921⟩,⟨(R u91 Z1591 91),(R Z5762 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2703 37),(R Z6804 u119 119),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3787,Z7501,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4448,Z7795,(R u65 Z130 65)⟩,⟨(R u85 Z1131 85),Z5173,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2207,Z6026,Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z6979,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4743 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1348,Z5408,Z1348,Z1348⟩,⟨(R Z2403 u175 175),(R Z6328 u80 80),(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨Z3180,Z7114,Z3180,Z3180⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4847 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1510,Z5579,Z1510,Z1510⟩,⟨Z2613,Z6720,Z2613,Z2613⟩,⟨Z3296,Z7392,Z3296,Z3296⟩⟩,⟨⟨(R u91 Z977 91),Z4951,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1647,(R Z5789 u42 42),Z1647,Z1647⟩,⟨(R (R Z2778 u38 38) u182 182),Z6838,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,⟨Z3879,Z7552,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4552,(R Z7852 u119 119),(R Z189 u72 72)⟩,⟨(R Z1169 u21 21),Z5316,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z6060,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2980 121),Z7022,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z4765 u8 8) u72 72),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1387 91),Z5443,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2434 u103 103),Z6390,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3202,Z7162,Z3202,Z3202⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1532,Z5642,Z1532,Z1532⟩,⟨Z2658,Z6744,Z2658,Z2658⟩,⟨Z3313,(R Z7430 u80 80),Z3313,Z3313⟩⟩,⟨⟨Z1025,(R Z5015 u36 36),Z1025,Z1025⟩,⟨(R Z1812 u103 103),Z5819,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2811,Z6882,Z2811,Z2811⟩,⟨(R (R (R Z4012 u8 8) u36 36) u72 72),Z7639,(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4140,Z7686,(R u65 Z26 65)⟩,⟨(R u85 Z1081 85),Z5056,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u37 Z1972 37),Z5862,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2884 u40 40),Z6927,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R (R Z322 u8 8) u135 135),Z4664,(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨(R Z1223 u152 152),Z5361,(R Z1223 u152 152),(R Z1223 u152 152)⟩,⟨Z2332,(R Z6112 u80 80),Z2332,Z2332⟩,⟨Z3096,Z7063,Z3096,Z3096⟩⟩,⟨⟨Z671,(R (R Z4798 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1424 91),Z5490,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2519 121),(R Z6594 u119 119),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3262 u119 119),Z7308,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4895 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1554 27),Z5744,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2688,(R Z6788 u80 80),Z2688,Z2688⟩,⟨Z3589,(R (R Z7477 u80 80) u119 119),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4308,Z7729,(R u1 Z100 1)⟩,⟨Z1114,Z5116,Z1114,Z1114⟩,⟨(R (R Z2164 u98 98) u108 108),Z5982,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2932 121),Z6948,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z460 10),Z4728,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5383 u42 42),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2374,Z6238,Z2374,Z2374⟩,⟨(R u121 Z3144 121),Z7084,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z687,(R (R (R Z4817 u8 8) u42 42) u72 72),Z687,Z687⟩,⟨(R u85 Z1493 85),Z5521,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2585,Z6698,Z2585,Z2585⟩,⟨Z3278,Z7350,Z3278,Z3278⟩⟩,⟨⟨Z927,Z4918,Z927,Z927⟩,⟨(R u91 Z1598 91),(R Z5770 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6823,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3835,Z7508,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z4468,Z7837,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1135,Z5183,Z1135,Z1135⟩,⟨(R Z2219 u108 108),Z6031,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2948 57),Z6986,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4747 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1356 u74 74),Z5413,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2409,(R Z6338 u80 80),Z2409,Z2409⟩,⟨Z3187,Z7122,Z3187,Z3187⟩⟩,⟨⟨Z728,(R (R Z4852 u8 8) u72 72),Z728,Z728⟩,⟨Z1514,Z5596,Z1514,Z1514⟩,⟨(R Z2641 u119 119),Z6727,(R Z2641 u119 119),(R Z2641 u119 119)⟩,⟨Z3300,(R Z7400 u80 80),Z3300,Z3300⟩⟩,⟨⟨Z989,Z4960,Z989,Z989⟩,⟨(R Z1655 u80 80),(R Z5796 u42 42),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2783,Z6869,Z2783,Z2783⟩,⟨Z3884,Z7557,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4576 u36 36),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1180,Z5323,Z1180,Z1180⟩,⟨(R u37 Z2284 37),Z6078,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7026,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z4774 u8 8) u36 36) u72 72),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1391 91),Z5460,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2439,Z6450,Z2439,Z2439⟩,⟨Z3206,Z7167,Z3206,Z3206⟩⟩,⟨⟨Z780,(R (R (R Z4870 u8 8) u42 42) u72 72),Z780,Z780⟩,⟨Z1537,Z5662,Z1537,Z1537⟩,⟨(R (R Z2668 u36 36) u180 180),(R Z6764 u80 80),(R (R Z2668 u36 36) u180 180),(R (R Z2668 u36 36) u180 180)⟩,⟨Z3341,(R Z7435 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z1029,(R Z5022 u42 42),Z1029,Z1029⟩,⟨(R Z1817 u103 103),Z5834,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2827 u183 183),Z6887,(R Z2827 u183 183),(R Z2827 u183 183)⟩,⟨(R (R Z4024 u8 8) u72 72),Z7654,(R (R Z4024 u8 8) u72 72),(R (R Z4024 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4176,Z7704,(R u65 Z33 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5079 u42 42),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z5870,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨Z2898,Z6931,Z2898,Z2898⟩⟩,⟨⟨Z343,Z4680,Z343,Z343⟩,⟨Z1228,Z5368,Z1228,Z1228⟩,⟨(R (R Z2353 u38 38) u174 174),Z6124,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R Z3102 u108 108),Z7067,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z675,(R (R Z4805 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1428 91),Z5498,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2541,Z6658,Z2541,Z2541⟩,⟨Z3266,Z7317,Z3266,Z3266⟩⟩,⟨⟨Z896,(R (R Z4900 u8 8) u72 72),Z896,Z896⟩,⟨(R u27 Z1566 27),Z5749,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2692,(R Z6792 u80 80),Z2692,Z2692⟩,⟨Z3615,(R (R Z7481 u80 80) u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4356,Z7783,(R u65 Z115 65)⟩,⟨(R u85 Z1123 85),Z5147,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6014,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2936 121),Z6955,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R Z4735 u8 8) u72 72),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5399,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2380 u102 102),(R Z6296 u80 80),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3158,Z7091,Z3158,Z3158⟩⟩,⟨⟨Z691,(R (R Z4823 u8 8) u72 72),Z691,Z691⟩,⟨Z1502,Z5540,Z1502,Z1502⟩,⟨(R Z2591 u98 98),Z6706,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3282,Z7369,Z3282,Z3282⟩⟩,⟨⟨Z933,Z4941,Z933,Z933⟩,⟨Z1622,(R Z5776 u36 36),Z1622,Z1622⟩,⟨Z2762,(R Z6827 u119 119),Z2762,Z2762⟩,⟨Z3859,Z7516,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z175,Z4512,Z7843,Z175⟩,⟨Z1139,Z5191,Z1139,Z1139⟩,⟨(R u44 Z2229 44),(R Z6041 u80 80),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2955 57),(R Z6990 u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z565,(R (R Z4751 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1378 91),(R Z5421 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2415,(R Z6346 u80 80),Z2415,Z2415⟩,⟨Z3194,Z7127,Z3194,Z3194⟩⟩,⟨⟨Z747,(R (R Z4856 u8 8) u72 72),Z747,Z747⟩,⟨Z1518,Z5606,Z1518,Z1518⟩,⟨(R Z2646 u119 119),Z6732,(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3304,(R Z7407 u80 80),Z3304,Z3304⟩⟩,⟨⟨Z1005,Z4987,Z1005,Z1005⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5803 u42 42),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2792,Z6873,Z2792,Z2792⟩,⟨(R (R Z3984 u8 8) u72 72),Z7561,(R (R Z3984 u8 8) u72 72),(R (R Z3984 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨Z247,(R Z4592 u42 42),Z247,Z247⟩,⟨(R Z1199 u119 119),Z5327,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2299,Z6082,Z2299,Z2299⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7030,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z643 u141 141),(R (R Z4785 u8 8) u72 72),(R Z643 u141 141),(R Z643 u141 141)⟩,⟨(R u27 Z1395 27),(R (R Z5464 u36 36) u42 42),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2447 44),Z6477,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3210,Z7171,Z3210,Z3210⟩⟩,⟨⟨Z790,(R (R Z4879 u8 8) u72 72),Z790,Z790⟩,⟨Z1541,(R Z5710 u36 36),Z1541,Z1541⟩,⟨Z2674,Z6770,Z2674,Z2674⟩,⟨Z3512,(R Z7441 u80 80),Z3512,Z3512⟩⟩,⟨⟨Z1034,(R Z5027 u42 42),Z1034,Z1034⟩,⟨(R u104 Z1863 104),Z5844,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2831 u183 183),Z6895,(R Z2831 u183 183),(R Z2831 u183 183)⟩,⟨(R (R Z4036 u8 8) u72 72),Z7659,(R (R Z4036 u8 8) u72 72),(R (R Z4036 u8 8) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4080,Z7677,(R u1 Z15 1)⟩,⟨Z1039,Z5041,Z1039,Z1039⟩,⟨(R u101 Z1898 101),Z5852,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2864,Z6900,Z2864,Z2864⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z4616 u42 42),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1206,Z5340,Z1206,Z1206⟩,⟨(R u101 Z2313 101),Z6087,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u44 Z3066 44),Z7035,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z656,(R (R (R Z4790 u8 8) u42 42) u72 72),Z656,Z656⟩,⟨(R u27 Z1400 27),(R Z5474 u42 42),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2464,Z6498,Z2464,Z2464⟩,⟨Z3233,(R Z7298 u80 80),Z3233,Z3233⟩⟩,⟨⟨(R Z800 u144 144),(R (R Z4887 u8 8) u72 72),(R Z800 u144 144),(R Z800 u144 144)⟩,⟨Z1546,Z5731,Z1546,Z1546⟩,⟨Z2680,(R Z6777 u119 119),Z2680,Z2680⟩,⟨Z3564,(R Z7457 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4256,Z7722,(R (R Z87 u74 74) u98 98)⟩,⟨Z1107,Z5089,Z1107,Z1107⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z5956,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨Z2903,(R Z6940 u80 80),Z2903,Z2903⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4700,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1240,(R (R Z5373 u36 36) u42 42),Z1240,Z1240⟩,⟨Z2359,Z6148,Z2359,Z2359⟩,⟨(R u57 Z3118 57),(R Z7076 u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z680,(R (R Z4810 u8 8) u72 72),Z680,Z680⟩,⟨(R Z1468 u21 21),Z5506,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2563,Z6680,Z2563,Z2563⟩,⟨Z3271,Z7338,Z3271,Z3271⟩⟩,⟨⟨Z910,Z4907,Z910,Z910⟩,⟨(R u91 Z1585 91),(R (R Z5754 u36 36) u42 42),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2698,Z6801,Z2698,Z2698⟩,⟨Z3763,(R (R Z7486 u80 80) u119 119),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4416,Z7791,(R u65 Z126 65)⟩,⟨(R u85 Z1128 85),(R Z5162 u42 42),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2175 44),Z6020,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2941 121),Z6976,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4740 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u10 Z1327 10),Z5404,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2392,(R Z6306 u80 80),Z2392,Z2392⟩,⟨Z3176,Z7109,Z3176,Z3176⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z4836 u8 8) u72 72),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1507,(R Z5547 u36 36),Z1507,Z1507⟩,⟨Z2600,(R Z6716 u80 80),Z2600,Z2600⟩,⟨Z3292,Z7389,Z3292,Z3292⟩⟩,⟨⟨(R u27 Z954 27),Z4947,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1641,(R Z5783 u36 36),Z1641,Z1641⟩,⟨(R (R Z2774 u38 38) u182 182),Z6835,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,⟨Z3873,Z7535,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z183,Z4540,(R Z7849 u119 119),Z183⟩,⟨Z1158,(R Z5270 u36 36),Z1158,Z1158⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z6054,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2977 121),Z7006,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4761 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1383 91),Z5437,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2429 u103 103),Z6378,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3199,Z7159,Z3199,Z3199⟩⟩,⟨⟨Z768,(R (R (R Z4863 u8 8) u36 36) u72 72),Z768,Z768⟩,⟨Z1529,Z5636,Z1529,Z1529⟩,⟨Z2652,Z6739,Z2652,Z2652⟩,⟨Z3310,(R Z7425 u80 80),Z3310,Z3310⟩⟩,⟨⟨Z1018,Z5011,Z1018,Z1018⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),(R Z5811 u42 42),(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨(R Z2803 u102 102),(R Z6879 u119 119),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨(R (R Z4004 u8 8) u72 72),Z7634,(R (R Z4004 u8 8) u72 72),(R (R Z4004 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4096,(R Z7683 u119 119),(R u65 Z22 65)⟩,⟨(R u85 Z1070 85),Z5051,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1969 37),Z5859,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2872,Z6921,Z2872,Z2872⟩⟩,⟨⟨Z300,Z4652,Z300,Z300⟩,⟨Z1214,Z5352,Z1214,Z1214⟩,⟨(R u101 Z2322 101),Z6098,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3089,Z7056,Z3089,Z3089⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4795 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1421 91),Z5482,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2490 57),Z6580,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3258 u119 119),(R Z7304 u80 80),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4891 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1550,Z5736,Z1550,Z1550⟩,⟨Z2685,(R Z6782 u80 80),Z2685,Z2685⟩,⟨Z3574,(R Z7474 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4296,Z7726,(R u1 Z91 1)⟩,⟨Z1111,Z5098,Z1111,Z1111⟩,⟨(R u121 Z2106 121),(R Z5971 u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),(R (R Z6944 u80 80) u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4716,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1251 u72 72),(R Z5379 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2367,Z6166,Z2367,Z2367⟩,⟨(R u121 Z3138 121),(R (R Z7080 u80 80) u119 119),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4814 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u85 Z1482 85),Z5510,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2578,Z6688,Z2578,Z2578⟩,⟨Z3275,Z7342,Z3275,Z3275⟩⟩,⟨⟨Z922,(R Z4912 u42 42),Z922,Z922⟩,⟨(R u91 Z1592 91),(R Z5763 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2714 37),Z6805,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3828,Z7503,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z139,Z4452,(R Z7796 u119 119),Z139⟩,⟨Z1132,Z5175,Z1132,Z1132⟩,⟨Z2209,Z6028,Z2209,Z2209⟩,⟨(R u121 Z2945 121),(R Z6980 u119 119),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4744 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1351,Z5409,Z1351,Z1351⟩,⟨(R Z2404 u175 175),(R Z6332 u80 80),(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3181,Z7115,Z3181,Z3181⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1511,Z5584,Z1511,Z1511⟩,⟨Z2616,Z6722,Z2616,Z2616⟩,⟨Z3297,(R Z7393 u119 119),Z3297,Z3297⟩⟩,⟨⟨(R u91 Z979 91),(R Z4956 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1650,(R Z5790 u42 42),Z1650,Z1650⟩,⟨(R (R Z2779 u38 38) u182 182),Z6850,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩,⟨Z3880,Z7553,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4553 u36 36) u42 42),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 Z1175 85),(R Z5317 u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2276,Z6066,Z2276,Z2276⟩,⟨(R u121 Z2981 121),Z7023,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z4766 u8 8) u72 72),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1388 91),Z5452,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,(R Z6394 u119 119),Z2435,Z2435⟩,⟨Z3203,Z7164,Z3203,Z3203⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1533,Z5656,Z1533,Z1533⟩,⟨Z2660,Z6745,Z2660,Z2660⟩,⟨Z3315,(R Z7431 u80 80),Z3315,Z3315⟩⟩,⟨⟨Z1026,(R Z5017 u36 36),Z1026,Z1026⟩,⟨(R Z1813 u103 103),Z5822,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2813,(R Z6883 u119 119),Z2813,Z2813⟩,⟨(R (R (R Z4016 u8 8) u42 42) u72 72),Z7640,(R (R (R Z4016 u8 8) u42 42) u72 72),(R (R (R Z4016 u8 8) u42 42) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4164,Z7700,(R u65 Z27 65)⟩,⟨(R u85 Z1083 85),Z5075,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1973 37),Z5863,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2885 u40 40),Z6928,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R (R Z323 u8 8) u135 135),Z4668,(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨(R (R Z1224 u8 8) u152 152),(R Z5363 u36 36),(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,⟨Z2339,Z6114,Z2339,Z2339⟩,⟨(R Z3099 u108 108),Z7064,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4802 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1425 91),Z5494,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2525 121),(R Z6596 u119 119),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3263 u119 119),Z7314,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z883,(R (R Z4897 u8 8) u72 72),Z883,Z883⟩,⟨(R u27 Z1558 27),Z5746,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2689,(R Z6789 u80 80),Z2689,Z2689⟩,⟨Z3591,(R Z7478 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4312,(R Z7730 u119 119),(R u1 Z101 1)⟩,⟨Z1115,Z5127,Z1115,Z1115⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z5986,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2933 121),Z6950,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z471 10),Z4732,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5384 u42 42),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2376 u102 102),Z6246,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3149 121),Z7086,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4819 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1496,Z5529,Z1496,Z1496⟩,⟨(R Z2588 u98 98),Z6700,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3279,(R Z7351 u119 119),Z3279,Z3279⟩⟩,⟨⟨Z930,(R Z4927 u36 36),Z930,Z930⟩,⟨Z1606,(R Z5771 u36 36),Z1606,Z1606⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6824,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3840,Z7509,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z4472,(R Z7838 u119 119),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1136,Z5184,Z1136,Z1136⟩,⟨(R Z2220 u108 108),Z6032,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2950 57),Z6987,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4748 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1357 u74 74),Z5414,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2411,(R Z6340 u80 80),Z2411,Z2411⟩,⟨Z3188,Z7124,Z3188,Z3188⟩⟩,⟨⟨Z732,(R (R Z4853 u8 8) u72 72),Z732,Z732⟩,⟨Z1515,Z5601,Z1515,Z1515⟩,⟨(R Z2642 u119 119),Z6728,(R Z2642 u119 119),(R Z2642 u119 119)⟩,⟨Z3301,(R Z7402 u80 80),Z3301,Z3301⟩⟩,⟨⟨Z1001,(R Z4969 u36 36),Z1001,Z1001⟩,⟨(R Z1656 u80 80),(R Z5797 u42 42),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2784,Z6870,Z2784,Z2784⟩,⟨Z3886,Z7558,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4580 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1182,Z5324,Z1182,Z1182⟩,⟨(R u37 Z2285 37),Z6079,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7027,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z618,(R (R Z4777 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1392 91),Z5461,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2441 44),Z6458,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3207,(R Z7168 u119 119),Z3207,Z3207⟩⟩,⟨⟨Z781,(R (R (R Z4872 u8 8) u42 42) u72 72),Z781,Z781⟩,⟨Z1538,Z5691,Z1538,Z1538⟩,⟨(R (R Z2670 u36 36) u180 180),Z6765,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,⟨Z3463,(R Z7438 u80 80),Z3463,Z3463⟩⟩,⟨⟨Z1030,(R Z5023 u42 42),Z1030,Z1030⟩,⟨(R u104 Z1850 104),Z5839,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2828 u183 183),Z6889,(R Z2828 u183 183),(R Z2828 u183 183)⟩,⟨(R (R Z4028 u8 8) u72 72),Z7655,(R (R Z4028 u8 8) u72 72),(R (R Z4028 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4180,Z7718,(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5081,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z5871,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u104 Z2899 104),(R Z6932 u80 80),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4684,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1231,Z5369,Z1231,Z1231⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6126,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨(R Z3103 u108 108),(R Z7068 u80 80),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4806 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1429 91),Z5500,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u34 Z2553 34),Z6660,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3267,(R Z7318 u119 119),Z3267,Z3267⟩⟩,⟨⟨Z898,(R (R Z4901 u8 8) u72 72),Z898,Z898⟩,⟨(R u27 Z1571 27),Z5750,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2693,Z6794,Z2693,Z2693⟩,⟨Z3616,(R Z7482 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4364,Z7784,(R u65 Z116 65)⟩,⟨(R u85 Z1124 85),(R (R Z5148 u36 36) u42 42),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6016,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2937 121),Z6956,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R Z4736 u8 8) u72 72),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5400,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2381 u102 102),(R Z6301 u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3167,Z7092,Z3167,Z3167⟩⟩,⟨⟨Z705,(R (R Z4825 u8 8) u72 72),Z705,Z705⟩,⟨Z1503,(R (R Z5542 u36 36) u42 42),Z1503,Z1503⟩,⟨(R Z2592 u98 98),(R Z6710 u119 119),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3283,Z7384,Z3283,Z3283⟩⟩,⟨⟨Z934,(R Z4943 u42 42),Z934,Z934⟩,⟨Z1626,(R Z5778 u36 36),Z1626,Z1626⟩,⟨Z2764,Z6828,Z2764,Z2764⟩,⟨Z3860,Z7517,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z176,(R Z4516 u36 36),Z7845,Z176⟩,⟨Z1140,Z5192,Z1140,Z1140⟩,⟨(R u44 Z2230 44),(R Z6042 u80 80),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2973 121),Z6991,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z567 10),(R (R Z4753 u8 8) u72 72),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1379 91),Z5425,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2418,(R Z6348 u80 80),Z2418,Z2418⟩,⟨Z3195,Z7139,Z3195,Z3195⟩⟩,⟨⟨Z761,(R (R Z4857 u8 8) u72 72),Z761,Z761⟩,⟨Z1519,Z5607,Z1519,Z1519⟩,⟨Z2647,(R Z6733 u80 80),Z2647,Z2647⟩,⟨Z3305,(R Z7408 u80 80),Z3305,Z3305⟩⟩,⟨⟨Z1008,Z4988,Z1008,Z1008⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5804 u42 42),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2794,Z6875,Z2794,Z2794⟩,⟨(R (R Z3988 u8 8) u72 72),(R Z7562 u119 119),(R (R Z3988 u8 8) u72 72),(R (R Z3988 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R Z4596 u42 42),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨Z1201,Z5329,Z1201,Z1201⟩,⟨(R u101 Z2304 101),Z6083,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7031,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z645,(R (R Z4786 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1396 27),(R Z5467 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2448 44),Z6478,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3211,(R Z7172 u119 119),Z3211,Z3211⟩⟩,⟨⟨Z793,(R (R Z4882 u8 8) u72 72),Z793,Z793⟩,⟨Z1542,(R Z5713 u36 36),Z1542,Z1542⟩,⟨Z2676,Z6773,Z2676,Z2676⟩,⟨Z3515,(R (R Z7442 u80 80) u119 119),Z3515,Z3515⟩⟩,⟨⟨Z1035,(R Z5028 u42 42),Z1035,Z1035⟩,⟨(R (R Z1868 u98 98) u108 108),Z5847,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2859,Z6896,Z2859,Z2859⟩,⟨(R (R Z4040 u8 8) u72 72),Z7673,(R (R Z4040 u8 8) u72 72),(R (R Z4040 u8 8) u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32606 ok32606)
