import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s41319 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326235) (lf 140750776959046) (lf 57349)) (node (lf 55528894308389) (lf 138550143057966) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744801) (lf 9297996781644673400884) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040943843) (lf 140747018862606) (lf 16040943843) (lf 16040943843))) (node (node (lf 7379454317793297612932) (lf 3342685) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 8412417942723020161048) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271053890756686) (lf 76974940848136) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577380161132323012656) (lf 8117459189826991996954) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 101715631349897) (lf 16107044931) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080969475564863656) (lf 8486457120597125791768) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1810525) (lf 8781650052977196253192) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 8781650066171335786528) (lf 16846250171) (lf 16846250171))) (node (node (lf 18144022421519) (lf 138548666662936) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311917) (lf 8855211861385427648542) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838173) (lf 96766418878476) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590849) (lf 129757136912476) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1204363) (lf 3457327) (lf 122060555403356) (lf 1204363)) (node (lf 125906229502117) (lf 116561118134336) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602263833815416992) (lf 9298167921729048674362) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127639781) (lf 8707754993589701623822) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 94567463469188) (lf 3309933) (lf 94567463469188) (lf 94567463469188)) (node (lf 1062952877763625100) (lf 9150296712871999160344) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 8781343808202534502408) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 122056126218266) (lf 958563) (lf 958563))) (node (node (lf 102815008776339) (lf 1134992877333479452) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564823) (lf 9298239960631389061144) (lf 1564823) (lf 1564823)) (node (lf 139103322218709) (lf 78074720927756) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067049149) (lf 8117360116132747804708) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122606218076303) (lf 138548935098396) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021021) (lf 954873083440300072) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890896033) (lf 8781587004781436207116) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304358904001) (lf 8191246178216592326704) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1351813) (lf 3522875) (lf 140753327095916) (lf 1351813)) (node (lf 15503515811) (lf 131955623329876) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520135) (lf 9372062987713613070400) (lf 127007083520135) (lf 127007083520135)) (node (lf 69826438291503) (lf 9445795893325266255886) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 7822194189957278826520) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122060220809414) (lf 120955406614536) (lf 122060220809414) (lf 122060220809414)) (node (lf 8389566517) (lf 114359947362336) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025421) (lf 1116998270033264704) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526441) (lf 7084360458003596869660) (lf 12953526441) (lf 12953526441)) (node (lf 69825364353055) (lf 87970325725196) (lf 69825364353055) (lf 69825364353055)) (node (lf 9445872510601273245884) (lf 129753378816036) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 35736342732825) (lf 94569274638376) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808193998979228) (lf 6862999537914772619308) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772442787) (lf 9445804899425009385484) (lf 15772442787) (lf 15772442787)) (node (lf 9482761497348356702400) (lf 129754184122416) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 13355901063) (lf 13355901063)) (node (lf 101716168319113) (lf 136355548954736) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328519692063621130) (lf 9150666042126304673878) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1080995317913796782) (lf 1261594) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10268893331) (lf 10201096216) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333661736) (lf 9371756720948718764056) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1549304248956256280) (lf 8117459179931387346952) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 17181909236) (lf 8707709967489032486944) (lf 17181909236) (lf 17181909236))) (node (node (lf 103914386186381) (lf 85772107743256) (lf 103914386186381) (lf 103914386186381)) (node (lf 137451705688218) (lf 8855446047466539712540) (lf 137451705688218) (lf 137451705688218)) (node (lf 1008928926708973726) (lf 8191093036038052151308) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 1153061709118423230) (lf 140750105870396) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 123708011454621) (lf 105564659515436) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 8855392013067104190508) (lf 17114325179) (lf 17114325179)) (node (lf 1612345298024710182) (lf 87970459942926) (lf 1612345298024710182) (lf 1612345298024710182)) (node (lf 3162383) (lf 8191291226307494019142) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286727) (lf 3244321) (lf 8191345275000580702288) (lf 286727)) (node (lf 88255274414894044227608580) (lf 117659824472116) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557105825) (lf 1135017069340753972) (lf 106115557105825) (lf 106115557105825)) (node (lf 68727060930661) (lf 8117360104038119899150) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 122891) (lf 3277151) (lf 122891) (lf 122891)) (node (lf 130304007577765) (lf 9297861658262689251352) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271053890756686) (lf 78074452492296) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419363537) (lf 8781541976481743814682) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101165338640520) (lf 702645114081869848) (lf 101165338640520) (lf 101165338640520)) (node (lf 103916265447589) (lf 8265105198911463276568) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725718556701) (lf 8781713103371979554824) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727731888189) (lf 8781713116566119088160) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 86441664369572614550765582) (lf 94568469331996) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723570745373) (lf 8412724190796216795166) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010313249) (lf 103363488743436) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926621089857) (lf 129757271130206) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1089541) (lf 3309873) (lf 129757136912476) (lf 1089541)) (node (lf 8412490009117514285188) (lf 136352327729216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369576581) (lf 1080973874617516096) (lf 15369576581) (lf 15369576581)) (node (lf 132507057823917) (lf 8707800029585975410702) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593097067773902854) (lf 3285391) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11142328850567662002214) (lf 7084306412609045069848) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6241820755) (lf 87970057289736) (lf 6241820755) (lf 6241820755)) (node (lf 2007267) (lf 130852219371546) (lf 2007267) (lf 2007267))) (node (node (lf 8043492070650799079562) (lf 1134993976845107230) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825639465) (lf 900806797361922076) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520916) (lf 84671790792716) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224653533) (lf 8117459195324550135844) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191075032088930599054) (lf 98966650126366) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557073053) (lf 1144024267790204968) (lf 106115557073053) (lf 106115557073053)) (node (lf 1013431976714698912) (lf 8707854071681992327180) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304224751809) (lf 8117504237917893689392) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 126458199326806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 126457260597382) (lf 1144031966519083094) (lf 126457260597382) (lf 126457260597382)) (node (lf 110621361578709332299202606) (lf 8117288053041151606810) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1946361875) (lf 3391869) (lf 1946361875) (lf 1946361875)) (node (lf 35737416622125) (lf 8855211858086892765208) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510272597) (lf 130851011411976) (lf 6510272597) (lf 6510272597)) (node (lf 16712114389) (lf 129753110380576) (lf 16712114389) (lf 16712114389))) (node (node (lf 4093911069) (lf 136352864755832) (lf 4093911069) (lf 4093911069)) (node (lf 16711622825) (lf 8855247889082935050268) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424395685918) (lf 8117288045344570212364) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 14093889002893577273406) (lf 120958090969136) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 10625756950164884652056) (lf 105564391079976) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523358271) (lf 7084387488397454164012) (lf 8523358271) (lf 8523358271)) (node (lf 1603340847750594596) (lf 7305604285601620901902) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3178761) (lf 8117459208518689669180) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061028098481635332) (lf 3244369) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 828755251310133384) (lf 139654620758136) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15705260170) (lf 9298276029010826690656) (lf 15705260170) (lf 15705260170)) (node (lf 1974385) (lf 7305703371390492999706) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 11543863340) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 8486367048604578218008) (lf 106114751783081) (lf 106114751783081)) (node (lf 6241869851) (lf 8781541966586139164680) (lf 6241869851) (lf 6241869851)) (node (lf 17181909176) (lf 108862389141536) (lf 17181909176) (lf 17181909176))) (node (node (lf 121506840682637) (lf 95667712540696) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026781) (lf 9150666010240467468316) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 108861046964236) (lf 1843297) (lf 1843297)) (node (lf 70927023841401) (lf 1622086) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8265006124671624773784) (lf 123156845821996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 8855446056262632734764) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 6493992582353198022670) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293455) (lf 9445669823322025230406) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 9445723872015111913552) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 105565599039546) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695665) (lf 9298167918430513791028) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429788193594314408036) (lf 7305757407988951777294) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1269899) (lf 3424613) (lf 1269899) (lf 1269899)) (node (lf 103915460010125) (lf 6862900447727854010392) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034097864) (lf 84671522357256) (lf 15034097864) (lf 15034097864)) (node (lf 141303419347121) (lf 114359544709146) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 32437673631771) (lf 1008889888743620632) (lf 32437673631771) (lf 32437673631771)) (node (lf 134153036562613) (lf 9371909843336049639448) (lf 134153036562613) (lf 134153036562613)) (node (lf 12839492372788973043740) (lf 5903597691702104670220) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68726792364093) (lf 108862657576996) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606352326811) (lf 105563585773596) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557187765) (lf 8855247895680004816936) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010214945) (lf 8191246158425383026700) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304359002361) (lf 1949806) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 106501) (lf 3473717) (lf 9445795936206219739228) (lf 106501)) (node (lf 3154452519) (lf 15034024032) (lf 3154452519) (lf 3154452519)) (node (lf 125358554284164) (lf 8855446067257749012544) (lf 125358554284164) (lf 125358554284164)) (node (lf 1080994218402152620) (lf 9445723835731228196878) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 96217938911367) (lf 3457393) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458762415) (lf 8264898033328603856920) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443482325) (lf 7674584199774221926408) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 90170691190816) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 109962706640940) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 8855193845887406506012) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232471708) (lf 7674539165976971395084) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664527037) (lf 9445624768634053771300) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140077751713934) (lf 116558836432926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905971885) (lf 9150539916047970631720) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214430625952) (lf 8707863078881247084556) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141303956250817) (lf 8781587024572645507120) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 26940786647049) (lf 139652339056726) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512009) (lf 1144050658216755320) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735783) (lf 8117306067439661121562) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182836931263069306884) (lf 3359103) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 62126769446959) (lf 7084333434206809341976) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510272537) (lf 8117360100739585015816) (lf 6510272537) (lf 6510272537)) (node (lf 16980549813) (lf 7674638256163890004000) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384602653) (lf 1135030260728823904) (lf 51131384602653) (lf 51131384602653)) (node (lf 1414197357364871227) (lf 9297996768450533867548) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 140202833862871) (lf 8781370831999322030092) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358887647) (lf 140749300564016) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521357631641) (lf 123156577386536) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341871) (lf 9298023798844391161900) (lf 8523341871) (lf 8523341871)) (node (lf 15369789605) (lf 8781343811501069385742) (lf 15369789605) (lf 15369789605)) (node (lf 3293449) (lf 8781541995173441486908) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188972293469052932) (lf 3211609) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 33538393350181) (lf 6346382606463792283672) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465167) (lf 9372063014101892137072) (lf 5436465167) (lf 5436465167)) (node (lf 70926084202577) (lf 96767358402586) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14429642887) (lf 12886040640) (lf 14429642887) (lf 14429642887)) (node (lf 132503030833321) (lf 954873082366558232) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846135515) (lf 8781587002582412951560) (lf 16846135515) (lf 16846135515)) (node (lf 8523833403) (lf 9445669802431304302624) (lf 8523833403) (lf 8523833403))) (node (node (lf 990879889489084556) (lf 13423018008) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570860085) (lf 9372062967922403770396) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051105) (lf 1146892) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023808625) (lf 120960238452816) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1306097770557636643) (lf 139649520484396) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 70922862567473) (lf 9298239971626505338924) (lf 70922862567473) (lf 70922862567473)) (node (lf 130857387475110) (lf 103363622961166) (lf 130857387475110) (lf 130857387475110)) (node (lf 3227925) (lf 8781641079862801956934) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 9445732879214366670928) (lf 1335429)) (node (lf 125905692598437) (lf 131953878499386) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602264933595545776) (lf 8855301948771138011194) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13429788193594314358828) (lf 7674737325460087685134) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1206988891270258698) (lf 3178861) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 846773498580074636) (lf 7895918115857467949080) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430150867) (lf 8117261021547782684680) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837104) (lf 120956614574106) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 102815008792731) (lf 109961632899100) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 9298167903037351002136) (lf 1564857) (lf 1564857)) (node (lf 123709890977949) (lf 7305550241306580729868) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224768221) (lf 1343524) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606352326799) (lf 123155772080156) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399665325) (lf 8855274917277769089064) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345490641) (lf 9445624755439914237964) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358969585) (lf 8117414165925346115632) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11074084997) (lf 3473719) (lf 8781713150650979549278) (lf 11074084997)) (node (lf 11745435815) (lf 17047289982) (lf 11745435815) (lf 11745435815)) (node (lf 12027736546106338197510) (lf 9150666030031676768320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 129751902421006) (lf 1957999) (lf 1957999))) (node (node (lf 95668115988618) (lf 3375481) (lf 95668115988618) (lf 95668115988618)) (node (lf 855780697969049742) (lf 9371702677753190219800) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609976631495) (lf 96766150443016) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131109) (lf 9445471644047699640352) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129505521691) (lf 1080959577409585198) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526453) (lf 900814493943431196) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 8707556834106585333772) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131196) (lf 8781641061171104284708) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53328528793629) (lf 131951999451166) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697964) (lf 9150593959243499175976) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772459235) (lf 130851279847436) (lf 15772459235) (lf 15772459235)) (node (lf 9482770506747171700928) (lf 8781641067768174051376) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 136354475212896) (lf 92919941079177) (lf 92919941079177)) (node (lf 745551) (lf 8855446078252865290324) (lf 745551) (lf 745551)) (node (lf 131407411994799) (lf 103364428267546) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10182981059645553131524) (lf 3473791) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 62126769446953) (lf 7084360455804573614104) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120868889) (lf 8117414143935113560072) (lf 8120868889) (lf 8120868889)) (node (lf 9298276040562678857908) (lf 7305757417884556427296) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51131384569869) (lf 1144046255204073539) (lf 51131384569869) (lf 51131384569869)) (node (lf 104466222637210) (lf 9298023790048298139676) (lf 104466222637210) (lf 104466222637210)) (node (lf 122610245099679) (lf 6936714439023520940044) (lf 122610245099679) (lf 122610245099679)) (node (lf 140204578824383) (lf 122058407919676) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123705863954585) (lf 139649252048936) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 1117002670294368300) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 6936696425724523053070) (lf 16443547813) (lf 16443547813)) (node (lf 3244301) (lf 8781641074365243818044) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261243017) (lf 3195229) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477755949) (lf 900805697581842456) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449862223) (lf 6051162634893771505672) (lf 7449862223) (lf 7449862223)) (node (lf 70926084186161) (lf 8117414153830718210074) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 270361) (lf 15033171979) (lf 270361) (lf 270361)) (node (lf 8855301943827497320616) (lf 1117002668952191000) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967070875) (lf 8781641045777941495816) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 8781641058972081029152) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282853224588) (lf 125354526933016) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738221977645) (lf 7822176178857304195102) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329681) (lf 7305703363693911605260) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023743041) (lf 130855843250256) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 124255955353763) (lf 13423198254) (lf 124255955353763) (lf 124255955353763)) (node (lf 96718788228421268288241696) (lf 7084387492795500675124) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255283307) (lf 122055320911886) (lf 8255283307) (lf 8255283307)) (node (lf 3162395) (lf 8781650087062056714310) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 8781713137456840015942) (lf 155653)) (node (lf 55528894341157) (lf 139649654702126) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557171377) (lf 8265006135112823734324) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846282987) (lf 6936768483318561112078) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812294652502150) (lf 3162463) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59927477723149) (lf 8486204919017992585240) (lf 59927477723149) (lf 59927477723149)) (node (lf 184724396580942) (lf 8707493781512778776584) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363565) (lf 8191246166121964421146) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 828750302635278472) (lf 16644137080) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482805) (lf 9150539907251877609496) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 129751499767816) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 129753110380576) (lf 16846119099) (lf 16846119099))) (node (node (lf 34636831121423) (lf 139648178307096) (lf 34636831121423) (lf 34636831121423)) (node (lf 33538661785629) (lf 7896017198347805163550) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321697) (lf 8707655913298387664908) (lf 6510321697) (lf 6510321697)) (node (lf 70926889525313) (lf 130856648556636) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1335435) (lf 3178801) (lf 8707863122861712195676) (lf 1335435)) (node (lf 125906229436549) (lf 117660629778496) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 9298239979323086733370) (lf 581699) (lf 581699)) (node (lf 130307900350637) (lf 8781541969884674048014) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 94568470126730) (lf 3342701) (lf 94568470126730) (lf 94568470126730)) (node (lf 8707709976289488437388) (lf 9297870665461944008728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 9445426594857286320136) (lf 14698569875) (lf 14698569875)) (node (lf 1007715) (lf 8707863086577828479002) (lf 1007715) (lf 1007715))) (node (node (lf 120407194820755) (lf 864777999202385950) (lf 120407194820755) (lf 120407194820755)) (node (lf 1368215) (lf 9298275989428408090648) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 8707502790911056789516) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719085) (lf 8191147092427720228900) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606218043535) (lf 139648446742556) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138605) (lf 963880282695057448) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345474209) (lf 9445669791436188024844) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358772929) (lf 108863462883376) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1105927) (lf 3195197) (lf 140753461313646) (lf 1105927)) (node (lf 11745419399) (lf 136353669906516) (lf 11745419399) (lf 11745419399)) (node (lf 127008023044231) (lf 1008923977697722454) (lf 127008023044231) (lf 127008023044231)) (node (lf 110621361578709332567834702) (lf 87971265249306) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 1071961176664227982) (lf 7895981166252251250712) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122060220809366) (lf 122054918258696) (lf 122060220809366) (lf 122060220809366)) (node (lf 7852564533) (lf 120957017227296) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237069837) (lf 1135012668542779456) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526425) (lf 900818891990007836) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664186958) (lf 6493974566855176880140) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089087) (lf 103365904662576) (lf 2089087) (lf 2089087))) (node (node (lf 53328528777241) (lf 95668786282536) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592315) (lf 7084360466799689891884) (lf 4362592315) (lf 4362592315)) (node (lf 1053968771944571042) (lf 84671925010446) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3162371) (lf 130853695766576) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3260747) (lf 13356032135) (lf 13356032135)) (node (lf 101716705222793) (lf 138554572243056) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925339) (lf 9372026971011221946454) (lf 1925339) (lf 1925339)) (node (lf 1144046262788374702) (lf 130852219371546) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10671562903) (lf 10470121500) (lf 10671562903) (lf 10671562903)) (node (lf 97318524526761) (lf 9371783742546483036184) (lf 97318524526761) (lf 97318524526761)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (node (lf 140754200461496) (lf 7674737335355692335136) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 121506572230797) (lf 86871619387416) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 9150593952646429409308) (lf 1548349) (lf 1548349)) (node (lf 1144037465621479582) (lf 9445471633052583362572) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 1153061708313116862) (lf 114362497499206) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 123708011454617) (lf 13423181868) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226783) (lf 9150539918246993887276) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526599) (lf 8707583856803861233678) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211535) (lf 114362497499206) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548871) (lf 3277089) (lf 120960238452816) (lf 548871)) (node (lf 95119098552483) (lf 123157382692916) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197728433) (lf 8855401024664405458996) (lf 141300197728433) (lf 141300197728433)) (node (lf 62129722662957) (lf 8191147080333092323342) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 9371648634557661675544) (lf 103915728511117) (lf 103915728511117)) (node (lf 184725470445649) (lf 8190993954647226564616) (lf 184725470445649) (lf 184725470445649)) (node (lf 141303419363505) (lf 9445624763136495632410) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 828750302635278472) (lf 711652313336627224) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134702591025317) (lf 8855401009271242670104) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441861204) (lf 9445795890026731372552) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889492573) (lf 9445804910420125663264) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521357615255) (lf 95667980976156) (lf 88521357615255) (lf 88521357615255)) (node (lf 95507501207548606221221916) (lf 8855211866882985787432) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8657838161) (lf 8781496932788888633356) (lf 8657838161) (lf 8657838161)) (node (lf 70926620958785) (lf 130856782774366) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 872488965) (lf 3326257) (lf 130856648556636) (lf 872488965)) (node (lf 8412526037914533249156) (lf 138551351017536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15302557896) (lf 1117002671636545600) (lf 15302557896) (lf 15302557896)) (node (lf 139104396091565) (lf 120955809267726) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105863866925062) (lf 3309935) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 91277957943850287122137102) (lf 900812294651707416) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852499029) (lf 8707583853505326350344) (lf 7852499029) (lf 7852499029)) (node (lf 2007251) (lf 140747824168986) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539944263818) (lf 1144001176099864606) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825639449) (lf 8264852999531353325596) (lf 3825639449) (lf 3825639449)) (node (lf 1008927827197329564) (lf 6493947545257412608012) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224653501) (lf 8191246171619522560036) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8191210140627843104918) (lf 102265185058846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472877) (lf 7896161319033439420456) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214564941984) (lf 8781641047976964751372) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224686273) (lf 8191291214212866113584) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 131955757547606) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789254) (lf 1117015866312949856) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132507192090855) (lf 87971265249306) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3557007385) (lf 3416479) (lf 3557007385) (lf 3557007385)) (node (lf 62125695688749) (lf 9150359763266782461976) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120885333) (lf 140746616209416) (lf 8120885333) (lf 8120885333)) (node (lf 16712114357) (lf 130852622024736) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241394717) (lf 1080981567642140758) (lf 6241394717) (lf 6241394717)) (node (lf 16711622809) (lf 9297969746852769595420) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195735) (lf 8191075021639542636556) (lf 123710025195735) (lf 123710025195735)) (node (lf 14093889002892771967038) (lf 122057602613296) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 10625756967207516225564) (lf 13423149096) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341791) (lf 9297996777246626889772) (lf 4228341791) (lf 4228341791)) (node (lf 1603345246266892324) (lf 7674539167076483022862) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3211529) (lf 8191246184813662093372) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188963496369373188) (lf 3260753) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 828759099802173576) (lf 139654889193596) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436465223) (lf 9372063005305799114848) (lf 5436465223) (lf 5436465223)) (node (lf 70926084202605) (lf 7674638252865355120666) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14429642899) (lf 11678081070) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 8855301930079440338968) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376087579) (lf 9445624753240890982408) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 8707755003485306273824) (lf 8523849851) (lf 8523849851))) (node (node (lf 121508719763613) (lf 98966247473176) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311931) (lf 9298239962830412316700) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338141) (lf 114358605185036) (lf 6510338141) (lf 6510338141)) (node (lf 70927023841393) (lf 129755660517446) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1008911880453079196) (lf 131952938975276) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738356162593) (lf 9150593961442522431532) (lf 35738356162593) (lf 35738356162593)) (node (lf 130857387704518) (lf 8117306060842591354894) (lf 130857387704518) (lf 130857387704518)) (node (lf 3326223) (lf 8191345269503022563398) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 122059750096976) (lf 1106053)) (node (lf 125906229436579) (lf 116560715481146) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695649) (lf 9298239976024551850036) (lf 141300197695649) (lf 141300197695649)) (node (lf 13429734148749317144620) (lf 8117414147233648443406) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1155085) (lf 3457381) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 7084261376612771282968) (lf 130304812884133) (lf 130304812884133)) (node (lf 16107839688) (lf 6493947543058389352456) (lf 16107839688) (lf 16107839688)) (node (lf 132507057660081) (lf 8707800036183045177370) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 85232590831888008332066826) (lf 1080947480969371672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 134152768102564) (lf 8412724187497681911832) (lf 134152768102564) (lf 134152768102564)) (node (lf 12839492374438441811996) (lf 6051171644292049518604) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658419772) (lf 114360215797796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521357582479) (lf 13423050780) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187757) (lf 9297969753449839362088) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025212113) (lf 108861046964236) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304359002353) (lf 2097280) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2483134469) (lf 3522869) (lf 129757271130206) (lf 2483134469)) (node (lf 6912548903) (lf 16107765872) (lf 6912548903) (lf 6912548903)) (node (lf 15302557828) (lf 9150593972437638709312) (lf 15302557828) (lf 15302557828)) (node (lf 1135039063399415980) (lf 122055320911886) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 783713206178758790) (lf 3482023) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221903) (lf 8486258962213521129496) (lf 131403519221903) (lf 131403519221903)) (node (lf 134155184283858) (lf 8117306057544056471560) (lf 134155184283858) (lf 134155184283858)) (node (lf 137455329886418) (lf 7674584212968361459744) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 2214830107) (lf 1008900883859898412) (lf 2214830107) (lf 2214830107)) (node (lf 8120705081) (lf 6641602571436743295004) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 8117261023746805940236) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 8781587017975575740452) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1318945) (lf 117658348077086) (lf 1318945) (lf 1318945)) (node (lf 139100905971869) (lf 8265105207707556298792) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913040483) (lf 8781650055176219508748) (lf 6913040483) (lf 6913040483)) (node (lf 141303956119745) (lf 8191345257408394657840) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 125359358771296) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614601) (lf 8265105231896812109908) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192058031) (lf 8191093043734633545754) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182981046451145162756) (lf 3383707) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 35737416605737) (lf 7822203197156533583896) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120885273) (lf 8191147077034557440008) (lf 8120885273) (lf 8120885273)) (node (lf 16443547861) (lf 8117360113933724549152) (lf 16443547861) (lf 16443547861))) (node (node (lf 4093878285) (lf 1144037459983581280) (lf 4093878285) (lf 4093878285)) (node (lf 11585104751533025091610) (lf 8265006121918684200988) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 123710025162911) (lf 9445453618654073847820) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358887615) (lf 108864268189756) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 106113677910173) (lf 131952670539816) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341855) (lf 954873083708735532) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 6051252710184853962766) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 9445624781828193304636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187370119) (lf 3227993) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 6641530511643681980440) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 9372081028500401651824) (lf 6375989319) (lf 6375989319)) (node (lf 70926084202545) (lf 8707655920994969059354) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7895918115861830975622) (lf 1638539) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 963880281621315608) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832853147) (lf 8191345235418162102280) (lf 14832853147) (lf 14832853147)) (node (lf 17114833147) (lf 8191345248612301635616) (lf 17114833147) (lf 17114833147))) (node (node (lf 990895282853224602) (lf 116558433779736) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33539064438813) (lf 9372080982320913285148) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338129) (lf 129751768203276) (lf 6510338129) (lf 6510338129)) (node (lf 70927023808609) (lf 122059750096976) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 11208532131) (lf 98967723868206) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567457) (lf 9372026947921477763116) (lf 70922862567457) (lf 70922862567457)) (node (lf 1925227) (lf 108861181181966) (lf 1925227) (lf 1925227)) (node (lf 3277077) (lf 9445723866517553774662) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 129756331606096) (lf 1138823)) (node (lf 125906229469349) (lf 136351925076026) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933595545760) (lf 9298023806540972556346) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507057873125) (lf 8117459183229922230286) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 9887652997285959254020) (lf 3195245) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1062952877965025444) (lf 8264852997332330070040) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14698586323) (lf 8191047997842755108872) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919390896) (lf 8707854079378573721626) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120407194837147) (lf 954848892238331932) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515687) (lf 9371954879332323426328) (lf 1515687) (lf 1515687)) (node (lf 139103053766869) (lf 7674485122781442850828) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224768189) (lf 129753378816036) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122608365609119) (lf 125354795368476) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665309) (lf 8855301938875533361192) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025113761) (lf 8117504218126684389388) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304358969569) (lf 8191201142220318539824) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1122437) (lf 3506487) (lf 9445795937305731367006) (lf 1122437)) (node (lf 11342766215) (lf 117661971955796) (lf 11342766215) (lf 11342766215)) (node (lf 98531217821735768159698950) (lf 9298239982621621616704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574827) (lf 130851414065166) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 783713206178758790) (lf 3408249) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176731410598) (lf 6641602569237720039448) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976631447) (lf 103363220307976) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131061) (lf 96767761055776) (lf 8121131061) (lf 8121131061))) (node (node (lf 1946378253) (lf 109963243511860) (lf 1946378253) (lf 1946378253)) (node (lf 12416622761) (lf 8855211860285916020764) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701855) (lf 8781343810401557757964) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345000124) (lf 8707863092075386617892) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 35736342749209) (lf 136350046027806) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697948) (lf 9150666016837537234984) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789603) (lf 140746884644876) (lf 15369789603) (lf 15369789603)) (node (lf 9482770506747171569856) (lf 122057602613296) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824393) (lf 138553498501216) (lf 97318121824393) (lf 97318121824393)) (node (lf 876623) (lf 9150593983432754987092) (lf 876623) (lf 876623)) (node (lf 140203773485231) (lf 108861986488346) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981059645553180676) (lf 3539327) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 11216124826914795126824) (lf 8412526029114077249560) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967193) (lf 103363220307976) (lf 8120967193) (lf 8120967193)) (node (lf 2039929) (lf 8117414157129253093408) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 1135043454868357240) (lf 88521223397517) (lf 88521223397517)) (node (lf 137451705696443) (lf 9371810766343270563868) (lf 137451705696443) (lf 137451705696443)) (node (lf 140202699612319) (lf 7305649320498383061004) (lf 140202699612319) (lf 140202699612319)) (node (lf 140203773386943) (lf 1540156) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123708011454623) (lf 95669054717996) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341567) (lf 1135017068803883052) (lf 17114341567) (lf 17114341567)) (node (lf 1099008066820260004) (lf 7305631307199385174030) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260685) (lf 129754989428796) (lf 3260685) (lf 3260685)))) (node (node (node (lf 756688309476966532) (lf 3244381) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416781) (lf 7822122132363240767512) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989263) (lf 76974940848136) (lf 6375989263) (lf 6375989263)) (node (lf 62129722499121) (lf 103364428267546) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 204809) (lf 15033524320) (lf 204809) (lf 204809)) (node (lf 1080961229026328744) (lf 1135017067461705752) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698569883) (lf 9445723832432693313544) (lf 14698569883) (lf 14698569883)) (node (lf 17114816747) (lf 9445723845626832846880) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 126454038577176) (lf 1302559) (lf 1302559)) (node (lf 35738221977629) (lf 8264898036627138740254) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332689952801) (lf 7674638245168773726220) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023611969) (lf 140751448047696) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1351717) (lf 123156980039726) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 900822192135553076) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040960235) (lf 1163278) (lf 16040960235) (lf 16040960235)) (node (lf 3195163) (lf 9445732873716808532038) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 90119) (lf 3178785) (lf 9445795924111591833670) (lf 90119)) (node (lf 88253503491431971867082756) (lf 102266661453876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557171361) (lf 8855301945472603127860) (lf 106115557171361) (lf 106115557171361)) (node (lf 1126030764565946594) (lf 7305703364793423233038) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 900812294652502148) (lf 3211615) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103915728511141) (lf 8855139800492854706200) (lf 103915728511141) (lf 103915728511141)) (node (lf 184725470322766) (lf 8781280757807751200776) (lf 184725470322766) (lf 184725470322766)) (node (lf 132507192107217) (lf 108861986488346) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87971199107208) (lf 16912572540) (lf 87971199107208) (lf 87971199107208)) (node (lf 4094074917) (lf 9298113859841822457880) (lf 4094074917) (lf 4094074917)) (node (lf 53332555767837) (lf 130851011411976) (lf 53332555767837) (lf 53332555767837)) (node (lf 9372081034554964132026) (lf 130852622024736) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52229017165839) (lf 86871887822876) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810925) (lf 963880282023968798) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010313297) (lf 7305757406889440149516) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889394241) (lf 140752253354076) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1335443) (lf 3211569) (lf 8781650099156684619868) (lf 1335443)) (node (lf 6641602578041397330052) (lf 123158187999296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369674953) (lf 963880284305670208) (lf 15369674953) (lf 15369674953)) (node (lf 139104127639725) (lf 9445624756539425865742) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 9371657641756916432920) (lf 1433647) (lf 1433647)) (node (lf 981902380739747986) (lf 6051252706886319079432) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1666398940121808978) (lf 8781650062872800903194) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 120409073901723) (lf 109961767116830) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465954029718) (lf 9372062965723380514840) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103322218653) (lf 5903651734897633214476) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 8781496945983028166692) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122608365592719) (lf 94568603549726) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138589) (lf 1117002670025932840) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345375905) (lf 8191345237617185357836) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304224751857) (lf 8707755012281399296048) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1006706695) (lf 3277117) (lf 9445804952201567518828) (lf 1006706695)) (node (lf 15503581351) (lf 138552693194836) (lf 15503581351) (lf 15503581351)) (node (lf 126458200129735) (lf 1080981571735781462) (lf 126458200129735) (lf 126458200129735)) (node (lf 110620845065368920025317422) (lf 6936696432321592819738) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 8264916047727113371672) (lf 1450033) (lf 1450033)) (node (lf 118211594469526) (lf 1114120) (lf 118211594469526) (lf 118211594469526)) (node (lf 16980582645) (lf 122056528871456) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384569883) (lf 1144019867797536832) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711688377) (lf 7896017197248293535772) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 6936696424625011425292) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023726687) (lf 108863462883376) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53330676293657) (lf 98967321215016) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592303) (lf 8264952087519248678956) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 6493947546356924235790) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 140749300564016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3178833) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 828759099802173604) (lf 139654083887216) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794187) (lf 9150666047623862812768) (lf 1794187) (lf 1794187)) (node (lf 1144046262788341934) (lf 140747824168986) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10268893319) (lf 10604339230) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783085) (lf 7896071238244798824472) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376104027) (lf 108860778528776) (lf 6376104027) (lf 6376104027)) (node (lf 140754200461496) (lf 8117459193125526880288) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 121508719730843) (lf 92369177608216) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026805) (lf 9371954881531346681884) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144037465621446814) (lf 96766418878476) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1148555359906676926) (lf 120959567364166) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 864779649745649816) (lf 116559775957036) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325167) (lf 8855401020266358947884) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526567) (lf 8781370833098833657870) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244303) (lf 8707800060372300988486) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3326241) (lf 8707854109065387671632) (lf 286739)) (node (lf 125905424130211) (lf 131953475846196) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197728417) (lf 9298122882434240004148) (lf 141300197728417) (lf 141300197728417)) (node (lf 68727060930605) (lf 96766553096206) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155211) (lf 3342687) (lf 1155211) (lf 1155211)) (node (lf 130304812916909) (lf 6346391613663047041048) (lf 130304812916909) (lf 130304812916909)) (node (lf 132506252353737) (lf 78074452492296) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 8117504225823265783834) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101165808427144) (lf 864774700667502616) (lf 101165808427144) (lf 101165808427144)) (node (lf 103366442524836) (lf 9150548914451132366872) (lf 103366442524836) (lf 103366442524836)) (node (lf 12839366271999406669852) (lf 9445804897225986129928) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492541) (lf 96768029491236) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88521357615247) (lf 98966515908636) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714830349899919622172) (lf 6862972514117985091624) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510223393) (lf 7674737324360576057356) (lf 6510223393) (lf 6510223393)) (node (lf 70926084087873) (lf 140752387571806) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 73733) (lf 3375413) (lf 140752253354076) (lf 73733)) (node (lf 8412526040113556504708) (lf 139650862661696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14228717700) (lf 1135017070146060352) (lf 14228717700) (lf 14228717700)) (node (lf 139104127590573) (lf 8707854072781503954958) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105864873598986) (lf 3375473) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318524477583) (lf 7822176175558769311768) (lf 97318524477583) (lf 97318524477583)) (node (lf 761941) (lf 9445453616455050592264) (lf 761941) (lf 761941)) (node (lf 2056419) (lf 8781713113267584204826) (lf 2056419) (lf 2056419))) (node (node (lf 8043618171440365453450) (lf 783720902490964012) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639541) (lf 6346436651858344083484) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520860) (lf 6936669403027247153164) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224522429) (lf 8707755005684329529380) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8191210140627843104910) (lf 105563719991326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472861) (lf 8265096200508301541416) (lf 139101174472861) (lf 139101174472861)) (node (lf 9445746397716005126304) (lf 9445723834631716569100) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224555201) (lf 114361021104176) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1543626759) (lf 1543626759)) (node (lf 22542605918217) (lf 136353804124246) (lf 22542605918217) (lf 22542605918217)) (node (lf 126458200121478) (lf 1117024662405972080) (lf 126458200121478) (lf 126458200121478)) (node (lf 140203907735787) (lf 90170288537626) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5704687641) (lf 3441021) (lf 5704687641) (lf 5704687641)) (node (lf 35737416622121) (lf 9297933715856727310360) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167513) (lf 7305703361494888349704) (lf 5839167513) (lf 5839167513)) (node (lf 16980549861) (lf 140748226822176) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537319477261) (lf 1080987065200279648) (lf 33537319477261) (lf 33537319477261)) (node (lf 9150449853405299277976) (lf 7084387479601361141788) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862875) (lf 87970325725196) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358985967) (lf 1441840) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10625756967207516225560) (lf 116559507521576) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341883) (lf 7822284272944942678060) (lf 8523341883) (lf 8523341883)) (node (lf 15906676963) (lf 84671925010446) (lf 15906676963) (lf 15906676963)) (node (lf 3227913) (lf 108864268189756) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188972292462395396) (lf 3293521) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 828759099802157192) (lf 5829873772398985314328) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6376005711) (lf 9372081019704308629600) (lf 6376005711) (lf 6376005711)) (node (lf 62129856946257) (lf 8117360110635189665818) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671546503) (lf 12080734260) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607919) (lf 9150449835259330035736) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967087323) (lf 114358336749576) (lf 14967087323) (lf 14967087323)) (node (lf 8389615675) (lf 8781541979780278698016) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730829) (lf 102264782405656) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064504365) (lf 9372026939125384740892) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051153) (lf 120955675049996) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841377) (lf 130855172161606) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1008911880453079192) (lf 136350985551916) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738222010401) (lf 9298167914032467279916) (lf 35738222010401) (lf 35738222010401)) (node (lf 130857387704486) (lf 8781388847497343172622) (lf 130857387704486) (lf 130857387704486)) (node (lf 3178773) (lf 120959567364166) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 8707863116264642429008) (lf 1138821)) (node (lf 99517413531813) (lf 123157785346106) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197630113) (lf 9298276004821570879540) (lf 141300197630113) (lf 141300197630113)) (node (lf 13429788193594314407980) (lf 103363622961166) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1206980094170578948) (lf 3457383) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130303739076749) (lf 900806797093486616) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107962577) (lf 7305604282303086018568) (lf 16107962577) (lf 16107962577)) (node (lf 141303419117745) (lf 8781587012478017601562) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 85232590957988797898440714) (lf 1134990678310223896) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 134153036538020) (lf 8855446045267516456984) (lf 134153036538020) (lf 134153036538020)) (node (lf 123709890978005) (lf 78074720927756) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658288700) (lf 120957285662756) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606352326807) (lf 116558702215196) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187741) (lf 7084387486198430908456) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490653) (lf 8707754992490189996044) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304359002337) (lf 140753327095916) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 303109) (lf 3359031) (lf 130856782774366) (lf 303109)) (node (lf 6912598055) (lf 16644636792) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 9298167925027583557696) (lf 1630279) (lf 1630279)) (node (lf 1135037413930598572) (lf 8707863079980758712334) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86871016292486) (lf 3424627) (lf 86871016292486) (lf 86871016292486)) (node (lf 131403384938639) (lf 8855193843688383250456) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 8191093033839028895752) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8191093047033168429088) (lf 2007157) (lf 2007157))) (node (node (lf 18143888236557) (lf 1035922481624170540) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825541145) (lf 6862963500321660567580) (lf 3825541145) (lf 3825541145)) (node (lf 53332690034775) (lf 8191048000041778364428) (lf 53332690034775) (lf 53332690034775)) (node (lf 139104127525053) (lf 8191345250811324891172) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18144022470681) (lf 123155906297886) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905906333) (lf 8855401018067335692328) (lf 139100905906333) (lf 139100905906333)) (node (lf 6913024035) (lf 9445732841830971326476) (lf 6913024035) (lf 6913024035)) (node (lf 141303419248833) (lf 120958090969136) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 10134560903) (lf 10134560903)) (node (lf 10920724719606218145828) (lf 126458870415456) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399305) (lf 8855401042256591503444) (lf 14027399305) (lf 14027399305)) (node (lf 140203907735727) (lf 8781388854094412939290) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10182981059645553180690) (lf 3408255) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 62125695672361) (lf 8264925054926368129048) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120967253) (lf 96766150443016) (lf 8120967253) (lf 8120967253)) (node (lf 16443547829) (lf 8191147090228696973344) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241361933) (lf 1117024658312331376) (lf 6241361933) (lf 6241361933)) (node (lf 105016045559963) (lf 8855301932278463594524) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862815) (lf 90169349013516) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358756543) (lf 114361826410556) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123705863954589) (lf 136350717116456) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575611) (lf 963880282963492908) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079461) (lf 87970459942926) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178765) (lf 120958896275516) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261111943) (lf 3277145) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926672416805) (lf 6862891440528599253016) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 5682227753418909384712) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 8781442897289941483546) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1253401) (lf 14228217940) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 1008916277895102488) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967070931) (lf 120955406614536) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 120957017227296) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939724) (lf 117657945423896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860077) (lf 6862945487022662680606) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838175) (lf 130851279847436) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808577) (lf 1704016) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15235063971) (lf 102266258800686) (lf 15235063971) (lf 15235063971)) (node (lf 70922862469153) (lf 1080973873409556526) (lf 70922862469153) (lf 70922862469153)) (node (lf 7449976939) (lf 114358739402766) (lf 7449976939) (lf 7449976939)) (node (lf 3293461) (lf 122059079008326) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 130855843250256) (lf 1204359)) (node (lf 125905424130181) (lf 138550948364346) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602264933595480224) (lf 1135017069743407162) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104396091627) (lf 8191246159524894654478) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 774704907278172292) (lf 3244397) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062946280693858444) (lf 8486213926217247342616) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 84671522357256) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731607728) (lf 8781641055673546145818) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 120407060603027) (lf 963856091493089308) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515671) (lf 9150611964845915668504) (lf 1515671) (lf 1515671)) (node (lf 121510733455517) (lf 8117206980551277395980) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067180253) (lf 130852890460196) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 87421577519247) (lf 131951865233436) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399599773) (lf 9298023796645367906344) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345490593) (lf 114358605185036) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358969537) (lf 7674737344151785357360) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 9445804944504986124382) (lf 11074117765)) (node (lf 15503532199) (lf 123159530176596) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 9372026958916594040896) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826572574823) (lf 140747018862606) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 1071953480082833550) (lf 7084324427007554584600) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 118211661586583) (lf 108860778528776) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 103364830920736) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093878299) (lf 1008911878976176192) (lf 4093878299) (lf 4093878299)) (node (lf 12416622745) (lf 6641611578635998052380) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451359) (lf 9445426597056309575692) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445872513899808129212) (lf 8781650068370359042084) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 53328528793625) (lf 138549069316126) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401632412) (lf 9298239969427482083368) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772475619) (lf 8781713105571002810380) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506746634698944) (lf 8707863098672456384560) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222821) (lf 139653010145376) (lf 101716705222821) (lf 101716705222821)) (node (lf 647179) (lf 9150593984532266614870) (lf 647179) (lf 647179)) (node (lf 140203773452463) (lf 114359544709146) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080579607) (lf 3211649) (lf 2080579607) (lf 2080579607)) (node (lf 11216124835161333678124) (lf 8855247886883911794712) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1549291054145634328) (lf 8781496930589865377800) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1693423836756607032) (lf 8191201133424225517600) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 103914654638235) (lf 1144050654123114616) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004373065261210) (lf 1135017067730141212) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 140202699579551) (lf 7674584201973245181964) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153061709118554334) (lf 129754989428796) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 106113677893785) (lf 98967589650476) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325103) (lf 7896161321232462676012) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 7674566188674247294990) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 130854501072956) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900803497552822404) (lf 3277149) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538124849165) (lf 7895909108658213191704) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731087) (lf 7305541231908302716936) (lf 7449731087) (lf 7449731087)) (node (lf 70926083956785) (lf 8781496940485470027802) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 2214797321) (lf 15033172035) (lf 2214797321) (lf 2214797321)) (node (lf 1080969475564880044) (lf 7896161310237346398232) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16846119067) (lf 122054918258696) (lf 16846119067) (lf 16846119067)) (node (lf 17114816731) (lf 122056528871456) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022454287) (lf 131951596797976) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311925) (lf 9150341752166807830558) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329633) (lf 8117360102938608271372) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590897) (lf 122060555403356) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 29140078370853) (lf 131953073193006) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691323553) (lf 8264979113515059462196) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906726115) (lf 129751902421006) (lf 15906726115) (lf 15906726115)) (node (lf 3244315) (lf 129755660517446) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155655) (lf 3211553) (lf 9445804931310846591046) (lf 155655)) (node (lf 88255274414894044026257412) (lf 105565196386356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728441) (lf 9298023803242437673012) (lf 141300197728441) (lf 141300197728441)) (node (lf 1941613) (lf 7674638246268285353998) (lf 1941613) (lf 1941613))) (node (node (lf 106507) (lf 3244383) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 9150287705672744402968) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271053890756686) (lf 9445363544462503018504) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192107185) (lf 8707755000186771390490) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101165808427158) (lf 17046790270) (lf 101165808427158) (lf 101165808427158)) (node (lf 11363716799950966136868) (lf 9371900836136794882072) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 68725987057693) (lf 140746616209416) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 140748226822176) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915343) (lf 92369446043676) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810909) (lf 9150539910550412492830) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555735073) (lf 8117414146134136815628) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926621089889) (lf 1818718) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 729663413244969092) (lf 3244337) (lf 9445732885811436437596) (lf 729663413244969092)) (node (lf 8412526040113757855906) (lf 131954281152576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14295834757) (lf 1008916280579457088) (lf 14295834757) (lf 14295834757)) (node (lf 139104396091621) (lf 114358739402766) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43433863667727) (lf 3260783) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026184060943) (lf 6346436649659320827928) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 87970057289736) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 129752707727386) (lf 2056437) (lf 2056437))) (node (node (lf 6862900449933387776138) (lf 1008893187278503966) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543157) (lf 9372080980121890029592) (lf 4362543157) (lf 4362543157)) (node (lf 139103053717661) (lf 6051225687487578062860) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719037) (lf 7674737337554715590692) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7010483411371519295630) (lf 95668115193886) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 1135017068535447592) (lf 139101174472885) (lf 139101174472885)) (node (lf 1153045214564942032) (lf 120955675049996) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224751841) (lf 8781541988576371720240) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1543577607) (lf 3309885) (lf 1543577607) (lf 1543577607)) (node (lf 15503515783) (lf 123159664394326) (lf 15503515783) (lf 15503515783)) (node (lf 117661167575174) (lf 1117010368754810966) (lf 117661167575174) (lf 117661167575174)) (node (lf 110621361578709332567638062) (lf 7305631313796454940698) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 115459056910483) (lf 3375485) (lf 115459056910483) (lf 115459056910483)) (node (lf 26941189365801) (lf 8412490000317058220056) (lf 26941189365801) (lf 26941189365801)) (node (lf 122060220711062) (lf 129751499767816) (lf 122060220711062) (lf 122060220711062)) (node (lf 16712114405) (lf 1310752) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214830093) (lf 131954818244720) (lf 2214830093) (lf 2214830093)) (node (lf 12416524441) (lf 8264952078723155656732) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664121374) (lf 7305631306099873546252) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 14093889002893577404478) (lf 114361021104176) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 10625612834976808796184) (lf 102265856147496) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592287) (lf 9297969755648862617644) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418382426148) (lf 6936669404126758780942) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3383707) (lf 7674737350748855124028) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 792726454291169416) (lf 138555109113976) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1925259) (lf 9372026976508780085344) (lf 1925259) (lf 1925259)) (node (lf 1144045712696983726) (lf 6936768489915630878746) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429659287) (lf 11275427880) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849709) (lf 8265006119719660945432) (lf 132503030849709) (lf 132503030849709)) (node (lf 8255152219) (lf 8707754990291166740488) (lf 8255152219) (lf 8255152219)) (node (lf 16712106168) (lf 8191246169420499304480) (lf 16712106168) (lf 16712106168))) (node (node (lf 103914654638221) (lf 94568200896536) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026797) (lf 8855464061865049227292) (lf 35738222026797) (lf 35738222026797)) (node (lf 1144036915530088606) (lf 103363488743436) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 2105473) (lf 122059079008326) (lf 2105473) (lf 2105473))) (node (node (lf 1008894837821505688) (lf 117659287601196) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325151) (lf 9150548925446248644652) (lf 17114325151) (lf 17114325151)) (node (lf 127008828350631) (lf 90169483231246) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260687) (lf 8781587036667273412678) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548883) (lf 3522851) (lf 8781641085360360095824) (lf 548883)) (node (lf 99517413499043) (lf 138550545711156) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115288670369) (lf 8855446060660679245876) (lf 106115288670369) (lf 106115288670369)) (node (lf 68726792429613) (lf 8707655914397899292686) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171595) (lf 3514795) (lf 1171595) (lf 1171595)) (node (lf 130304007577741) (lf 6641539518842936737816) (lf 130304007577741) (lf 130304007577741)) (node (lf 131956429430984) (lf 8707502788712033533960) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419347153) (lf 8191291202118238208026) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269787) (lf 109961364463640) (lf 1269787) (lf 1269787)) (node (lf 1098981675520925860) (lf 9298122867041077215256) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12839492374438441861148) (lf 5682236762817187397644) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889361469) (lf 103365099356196) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 105014166282395) (lf 102265050841116) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899516968988) (lf 7084360464600666636328) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8657838113) (lf 8117459182130410602508) (lf 8657838113) (lf 8657838113)) (node (lf 116061638510497148122693696) (lf 1933420) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 8781713149551467921500) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 14362935382) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15302459524) (lf 1144024269400817728) (lf 15302459524) (lf 15302459524)) (node (lf 1135039063399416036) (lf 8781641049076476379150) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 81605370723245044522893318) (lf 3441009) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015240155279) (lf 7895963151853741735960) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832804051) (lf 90169080578056) (lf 14832804051) (lf 14832804051)) (node (lf 2056403) (lf 9445804907121590779930) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539877081226) (lf 810742500255236140) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543145) (lf 7084306414808068325404) (lf 4362543145) (lf 4362543145)) (node (lf 1135028616763703452) (lf 7305604284502109274124) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527069) (lf 8781541981979301953572) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627843072142) (lf 13423067166) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103915996946589) (lf 8855392010868080934952) (lf 103915996946589) (lf 103915996946589)) (node (lf 1153045214564843680) (lf 122055186694156) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141303956250849) (lf 8707800048277673082928) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663433) (lf 138552827412566) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399367) (lf 1144046260170244208) (lf 14027399367) (lf 14027399367)) (node (lf 132507192090799) (lf 7674584209669826576410) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5704687645) (lf 3539325) (lf 5704687645) (lf 5704687645)) (node (lf 62125695688745) (lf 9371720692151699734552) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967255) (lf 7674638242969750470664) (lf 8120967255) (lf 8120967255)) (node (lf 16980549845) (lf 7305703374689027883040) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129505521677) (lf 1117015862219309152) (lf 51129505521677) (lf 51129505521677)) (node (lf 1531963) (lf 900822190524940316) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 8707583855704349605900) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358985951) (lf 129754184122416) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10625756967207516209176) (lf 117659019165736) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228243487) (lf 8265006130714777223212) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681061) (lf 8707556835206096961550) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260681) (lf 8707755018878469062716) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740061028098481635332) (lf 3342673) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417261) (lf 6198808653873847435288) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 9298276037806919712880) (lf 7449747535) (lf 7449747535)) (node (lf 62129856946225) (lf 8191147086930162090010) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429708439) (lf 12483387450) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766697) (lf 9371810764144247308312) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832853203) (lf 8707800026287440527368) (lf 14832853203) (lf 14832853203)) (node (lf 8523833435) (lf 9445624766435030515744) (lf 8523833435) (lf 8523833435))) (node (node (lf 846764701413228684) (lf 105563317338136) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 33539064504349) (lf 9298275991627431346204) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329693) (lf 122055186694156) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841345) (lf 140750776959046) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1008911880453062808) (lf 138550008840236) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738221944865) (lf 9150666019036560490540) (lf 35738221944865) (lf 35738221944865)) (node (lf 127008761233574) (lf 96766553096206) (lf 127008761233574) (lf 127008761233574)) (node (lf 3195157) (lf 8707854103567829532742) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8781650092559614853200) (lf 1204357)) (node (lf 95119098552453) (lf 125356808634426) (lf 95119098552453) (lf 95119098552453)) (node (lf 7121298999747529801888) (lf 8265006138411358617658) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13429788191944845590572) (lf 8781496933888400261134) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1206988890263601156) (lf 3539303) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812884109) (lf 7822131139562495524888) (lf 130304812884109) (lf 130304812884109)) (node (lf 131956429430984) (lf 7674539163777948139528) (lf 131956429430984) (lf 131956429430984)) (node (lf 1153054011731837136) (lf 8191345245313766752282) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 87421711769747) (lf 864776899690758172) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396149973103722518) (lf 9150593950447406153752) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 139103322218715) (lf 6936615359831718608908) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224768237) (lf 122056797306916) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 105014166282383) (lf 117658213859356) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472891) (lf 7822257249148155150376) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025212065) (lf 8781541968785162420236) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304359002305) (lf 140753461313646) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 140752387571806) (lf 9463472261)) (node (lf 11342766243) (lf 16913072252) (lf 11342766243) (lf 11342766243)) (node (lf 12027664488512300269574) (lf 9371954901322555981888) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135039063399366828) (lf 8781650056275731136526) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 95667109314694) (lf 3252619) (lf 95667109314694) (lf 95667109314694)) (node (lf 131404458745999) (lf 9297915701458217795608) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376054855) (lf 8781388844198808289288) (lf 6376054855) (lf 6376054855)) (node (lf 8389599349) (lf 90170691190816) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477275) (lf 1080958477897957420) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639529) (lf 7084324429206577840156) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 84671790792716) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345131228) (lf 8707854084876131860516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 35736342749213) (lf 125354929586206) (lf 35736342749213) (lf 35736342749213)) (node (lf 7084401006900703232156) (lf 9150548923247225389096) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504023779) (lf 129751768203276) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171700960) (lf 8707854091473201627184) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824421) (lf 131956428636256) (lf 97318121824421) (lf 97318121824421)) (node (lf 114362699792520) (lf 9150548947436481200212) (lf 114362699792520) (lf 114362699792520)) (node (lf 140203773485287) (lf 96767358402586) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10182981059645284696068) (lf 3441023) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 62126769446957) (lf 6862999526919656341528) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510256153) (lf 8781442887394336833544) (lf 6510256153) (lf 6510256153)) (node (lf 16443416757) (lf 96767761055776) (lf 16443416757) (lf 16443416757))) (node (node (lf 6241624093) (lf 1135039056821846128) (lf 6241624093) (lf 6241624093)) (node (lf 138001394393243) (lf 9150449837458353291292) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612375) (lf 6493992581253686394892) (lf 140202699612375) (lf 140202699612375)) (node (lf 140204578824415) (lf 120958896275516) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 106113677910169) (lf 138549740404776) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 1080973873275338796) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 6493974567954688507918) (lf 15906676901) (lf 15906676901)) (node (lf 3195149) (lf 8707854098070271393852) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110511187370117) (lf 3178845) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538393350157) (lf 7084252369413516525592) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302181903) (lf 5903588682303826657288) (lf 5302181903) (lf 5302181903)) (node (lf 70926084186193) (lf 7305757414586021543962) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 2214797321) (lf 14362435670) (lf 2214797321) (lf 2214797321)) (node (lf 864788446912544936) (lf 1026930676404617240) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846151899) (lf 8707854069482969071624) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 8707854082677108604960) (lf 16980599003) (lf 16980599003))) (node (node (lf 990895282651873420) (lf 123155503644696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570860061) (lf 900812295054360606) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338081) (lf 140746884644876) (lf 6510338081) (lf 6510338081)) (node (lf 70927023743073) (lf 129756331606096) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 15235080355) (lf 105564793733166) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228421268288241712) (lf 8855446057362144362542) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315742819) (lf 120955809267726) (lf 7315742819) (lf 7315742819)) (node (lf 3326229) (lf 8707863110767084290118) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 140751448047696) (lf 1335431)) (node (lf 99517413499013) (lf 13423345728) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933327044768) (lf 9150539925943575281722) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507057873069) (lf 108861181181966) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 85771370446980) (lf 3260781) (lf 85771370446980) (lf 85771370446980)) (node (lf 1062952877965025420) (lf 8855148807692109463576) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698602707) (lf 8707556831907562078216) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011597390000) (lf 9445723842328297963546) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120409073885339) (lf 1116978478823964700) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564839) (lf 9150666008041444212760) (lf 1564839) (lf 1564839)) (node (lf 139103053766813) (lf 8190993956846249820172) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180221) (lf 7305703376888051138596) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 105014032031887) (lf 136349911810076) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021037) (lf 9371810772940340330536) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345474257) (lf 8707800028486463782924) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358904033) (lf 8117459201921619902512) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1155205) (lf 3391803) (lf 130857722298476) (lf 1155205)) (node (lf 11745419427) (lf 125358553464916) (lf 11745419427) (lf 11745419427)) (node (lf 118210990497927) (lf 9298276011418640646208) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129856897071) (lf 8781713106670514438158) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 221203) (lf 3449251) (lf 221203) (lf 221203)) (node (lf 1071961176731410574) (lf 900814493674995736) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609976533143) (lf 114358336749576) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566549) (lf 108862389141536) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241361947) (lf 1080969473014235200) (lf 6241361947) (lf 6241361947)) (node (lf 16711622837) (lf 6862999529118679597084) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 6051252709085342334988) (lf 69825364418591) (lf 69825364418591)) (node (lf 9335178535360133824700) (lf 9445732855025110859812) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53330676293663) (lf 139648580960286) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298010295745849426076) (lf 9372080988917983051816) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504007331) (lf 9445795892225754628108) (lf 15504007331) (lf 15504007331)) (node (lf 9482770504547611443392) (lf 8781650074967428808752) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 13355835527) (lf 13355835527)) (node (lf 97318121808009) (lf 136354743648356) (lf 97318121808009) (lf 97318121808009)) (node (lf 876635) (lf 9371954913417183887446) (lf 876635) (lf 876635)) (node (lf 1144046262788374758) (lf 122056126218266) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5838675991) (lf 10201686040) (lf 5838675991) (lf 5838675991)) (node (lf 11216124835161333678120) (lf 9297969744653746339864) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1549304248956272664) (lf 7674737322161552801800) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 141303956283577) (lf 103364830920736) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506840682651) (lf 1144052853146370172) (lf 121506840682651) (lf 121506840682651)) (node (lf 137451571470490) (lf 8855401011470265925660) (lf 137451571470490) (lf 137451571470490)) (node (lf 1144037465621479638) (lf 8117306059743079727116) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1153061709118554302) (lf 130854501072956) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 123705863938201) (lf 102266124582956) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325087) (lf 8265096202707324796972) (lf 12819325087) (lf 12819325087)) (node (lf 1612349146651181094) (lf 8117288046444081840142) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 3326221) (lf 8117504250012521594950) (lf 3326221) (lf 3326221)))) (node (node (node (lf 900812293645844612) (lf 3293533) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477723173) (lf 8264843990133075312664) (lf 59927477723173) (lf 59927477723173)) (node (lf 1712209) (lf 8190984947447971807240) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323242032) (lf 7674737332057157451802) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 88520954929289) (lf 16107266160) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080969475564880040) (lf 8265096191712208519192) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 9224371956933029675162) (lf 8707863076682223829000) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816699) (lf 8707863089876363362336) (lf 17114816699) (lf 17114816699))) (node (node (lf 52229017165851) (lf 136349643374616) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221912093) (lf 9297915704756752678942) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321745) (lf 8191147079233580695564) (lf 6510321745) (lf 6510321745)) (node (lf 70926889590881) (lf 1802332) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 55528357437477) (lf 136351119769646) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744817) (lf 8855274923874838855732) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846266603) (lf 130851414065166) (lf 16846266603) (lf 16846266603)) (node (lf 3277083) (lf 130855172161606) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p41319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45840d98091011a239448388ff1206456c70583d30dd61adc2ca874911a2235446988cb118e20fc8b6817521ee238c477837722df04441a9516d86c61c54389860d11d20ea41c988e311de04e41a95161838206cc048808f0352154c8b088f711e20f643d981a71206038c26988dea2c306cc0e0833111e14566048808f22870c7418c81a6866302440479142838306cc0e08f510ede0cc488d89068663458447241c18ece45848ac81b30122023404788e5223606a429989070dd645ac1e4874911be23440e0833111a6238c425817506c60fda8b5c0910366023c8b4c0e3034e459e18c8106a2cb04d409c8d7ca2c7212c46988d0a2c345641f481b3012202340bd8171036d43be87783f6a2bf12344795159a2b2457c2ca8f5103761e045dc8902a2bf45648aec8e51c170244047915b1cde05f4705515b8122023c0bf81851b8945660d98091011e446c0d485951ea21dbc4835157a20a25028aac3490dc5454e2758187022545460b588f111be0d0c826914f8642107a8a6c1e10839452e3ea914991861fe48a3c0bf0225451604a80030225450e1ec841f063a069a8a0c113227f41743ea513d89b6237a89dc0ef22731264262513790ae22dc3f2484f909e214446751358366024401180150036023c89981a90aba0f9c0d38b1711f6071446f513391ca06fc47d41bb91ca06ec46f483d91a620f2898c1bf121544be0dd81c5124d24564a881c5122944b61f182b8a25714940dbc8e3036e2392688c091011e02346a58d25030e3442894c8f112061dd4483510d87ae443287dd0fb11c5449e1a49076a21b08e417482b8a20f1b343138736a1cb1abc39d494d87ca198249fd0e5129a25543c5893ea1cb439488387871279441e3c4878b129942b63669106a0db0d041ed82f50831254e4a990ac9033095418b906d1031254e8868952a233055c699483387c244623e2c7c510654496478878911fd445e379875c836f06dc47850fb8122023487d8091011a445a875c52503c243aa88bc147222d448e1d3833922431b4418850eb8122023487548b991a622e24abc9570f021df449f495792ae1e244a1511f920a1e04478481b9166206a88ec77d1209446e048808f0aaa06a288cc0910dfe0d8288bcd6d027234a288ac08d05e60a7c0468023002a0bcc314822b0531444e315873c92a725143c58952917b22fc45e51118d9a1cea887c1bd124544363b98775127943de04890f6a2171bcc39c510986720c42883c6270e7120be41788baa20b44144a88781127944163bf878b128506b607183e7034d06a60d48321035943ee87d8155027e3492881c1c922031f5c87fc8c5100d43f6368873aa1f702440468d490276392287cce991b4e04d477a50f787aa0d6244ac8b3112943d6365833f0dc543ce232816b0a5543c62db85eea1df2134417c8cb105d20d637f87608f8f1f1c41a8316a1db091432985f0916322cc45850eb875a05d2874c6d50625439e048808d02e143964a0878d129d438e7a782811ac925764ad895d0ede2502870c2831e85437e3768350a0a71bfc82950dd8f0a256a15fc6f30ebd0af615e831f057d2e5656584d515812c4e5628b150c162c4a124c1f304912e3e45487f28e8313cc094473d8e821a9c39e4b2f965e2e3c1b78b94a1b71be41af50d981ce435e24c84c2a1ab1b1c85250d38d9a1cfc868c6ad0bb5433e367873ea19b09042df85ec88431a9c086c6af09650416086831d0209107621083190839432e39487c10a5243261a48c718d921b9a633cc3718ce1e246354c6f86320c7c1344c39987231bc3b78c70a18f05a401f809ea18b1e8c861c3db0ec143061a3826aa17f00f484950bd8216066c19250bb88220ffc19240a1811a0a5401e80a0a1730d0413590b7863e106285ac3450dd142ce01f842ea163023401f80a0a15f0d2437450ad92ba253c3bd8940a14f429c1908762a1570d041a381ec90431934234849f0aae1bf426183210ec11d2e14380a085570f443a582ab11b222cc41050a98ea2166433184630abd429e26186af0eb909b611e85f084cf099c18d826ca14b0d243734b1781c603842b08b0d88ca009a581d0a516062c342648b1697730d2c3744bb786961b9a5d8d0a7176e2ee42648bb0a14f429c5d984cb1759429e26784d51755429657e8b0909962bfa57ec4cf09aa2bf2592cb251622132c58350a3811e02da850c245213f16dc2f6509d8d8e1b8284dc03304e6025c84cc2db212f1f5c4628824a12b023c05a80b700fe01f407783e3068e4152849c08d0141424619c841aa11f1f6c846c8a910f9422e24d86b2a1131b3435950878bf611a2842c6930929205e4458816a10713d435950818d0a17ec318507f854e41d283ec4f908d1025e0438096a0f7094483cc04b00d941de36286e4a0eb02240555073868e0992429c8c310a541c63378612a0df0c5c416906d91a620d2835c25f00fd41a607b81c8a0cf014405550658d0a124a82bc3e70de6415a831c7d520c3230c3f0505f81fe0c9282ec8c30ff1416e3fd88c50fc54166450888b0fb9204e3ec88b71025415e2aa87950ec1415611e8324a0a70f841b0505187c21bfc1ae421d841a0874013504f868e039c262810900b201e4224504d86860774083504b847a17b2101c32704060de4183504981ce130a823c0610899085e1058217004d) (q (ReplayFast.packedGroup 6 0x465675f91b508b646ac8ca91b90c2946567f78587232946e622c889f115221f47f691a38b0e468a8cad1951fdd46de44f908d0a1d46d623791ab22fa3dbc8d787511ffd46ce462882505ba0a9405c51b199c633a467591ad89da1d448d651af89da46b62ca8562a3573d4c8d4c2791ed5469e2c8848aa34b1b3c39c5193811a464a8d1c1510a1d46860479192a2fb116c8be8615113623144339198a33f00ac8bd517d88e238847e7808f07e246748be80b5002646347f78585232945f67e783f122fa1d9c162841d1dd61644512519d811e3f3c1628d95230a231441282dd05c20a9412580bb003a004c00f805319ce00ac12880971e5a1f744458847233604c40ac81411fde1d04743519b871e0c0c14f8224a333162c2455185811e46148c9c053016945f67e7846d1fee1d9c162845d0ad246547f785972326107477588a122fa222c6ca87dd232f053404c51959f9e055c22c850f10fa22a4435848aa32715a422d86151f9e1d9c2369187058a11742cb9189083a45f46ca814d01321f7c8c8c84910de122a8bec3f108b6464c8c88037007a45f28c9c525145546462388e21011e027a8c7cfd30ea23f428c3c45b1fee461c7e5518d811e462e0b4809ea313116c7758ed9230f09e430a51858fae226c22d861519ce36548c1c02b012d45f61fa85910cfa45f4462889b0c2a339c79682512303122c170917fa26621b28bec867091545ee22d9164a2f305ac0f75177805601b2723c1990342391a8a5c1352296447a3ffc8a90ffd45d63a88562a2e700ec04051718e361c9c359516b80b21144224514591322284461888b0ff21f748a25165a2a2025a8b0c28505ed457e388828302b2457630a915ba0b202628accf9b10fd455e20084130649454682c8614a27b15fc2c68ef2a26b1f0432a87baa267222c414513183321582897c86f1102120c895c4590a19404689590110ae615fc8135011a25640442b59018a25715d42c585812011449682a8448a23f021c01881470129446e03f807d068e041a887c193032e0c92882c03b085d43ae2c3848aa1bb00c404d90590c253e6e44588a09f3301042184e67868e042a705c4630ac11936326846892bf03ac261483587c220d24aec34904d5256e19e831092af024441949558d1212524a2c16b0965250e4ae895512861da44a249558eea1e044af494192ae25044ad878312a9380e03587e18fc2230c3e4494fa2ae441486e894e962f350c0a18ed292a30c7418c81b0927b447c481492b8b2e14b2494c045124f025c48ac7d7118a1f2c0354907812e234624188b98fbe2124437483387be0d62372c3db083107060e0809111a23d44482891503c2076c45c88e311ca10141fd892711de20cc1b089070d4e1da43728902924f02440888e5692471f640368921916e1f3248ac90511a23d4485a891192061dfc47d48d18382103487b8467011a241447788b9122a074c472892106e20dd447688e905320a7c110862f0f62240c48888d09243239420688b908ca02440478e671c0624440c389031f361e742b1491591f62414232852d11c6141c1bb8f989223103445c88fb21ee23bc08888e303ba44f2468c0911ce122e687b88ef012207840ed88e311ca0ddc0888e6686630ae4122865e83833aec0d6c1c1120a0cc40d681b3075a22e420e433191a206b40d98915066222e648881ad03661e5c45c915a922b24440e0846522a22482488c1c1120a23440d681b30f5a0cc619888e491a306b40d98e0b11a2238c0dc81b522ca23ec46f8595068645d2468ce0b035a070446881b3117224141d68797083923460d681c121d6241245cc4650ac624442af4793917223420e2c7e3037f231444d41ad835a06fc3c981b30122023c23281a90abe03bc8ac88fb11e2071408388de8f2707044828793037e02440d9808f0352154c8ac81ad122a3d443d38917920645c446f49158ece41dc8944793a2d606fe0d681c1036602440468793122a245c4a181bf1245245e7a881c1120e1dd40dd8903225e241248ac7931ea206b423285631c16249c491877b12551e4e0d68465221e06cc048808d22b606dc2ca8170835b44c40e081b3162e446c0d689050f2a44aa0d6c1b3162e446c0e081ad0f2a16647058928835b07044828f51225e06b48928902837f382c895859322ca05c448b41ad838206cc048808f127a1e4c3cf894312a206fc48a81ad125144c658b81b3223606ec478493d836624f488d81c1120a457c895c1b3225616c249ecf510b1e44d449e512f869641da887c56322b52446048808f07b203bc0d3490d921a24f48978910921b443c898890ca21f07148874b17a26a23c247bc3db0f42107a0e0c1c111f644cc58b88f711bd2c5e8ad9133038206cc58b515b8366024404781a922b923de04781b3012206f447283d9034e03bc26888f6962f0d0c58b8106a2a314b48b24b178046005400d80e7162d44ce0e081b311f623c489981c522b2237c873c0e3020d070687381c111e1439e8b0915b038206cc8b9917722a2439c4715151883a454447183a50a4623b406688f4a2ef06d446f5173a2b606cc8b99175883e0c840835151a2a2238a8b9d15b1ea20d141a191611c16240c46f8769120e15448b8c4d311ed45868b088e4a2b707048ad88f0a2cb024404691651a5645b60a78e6ca2b71ecc3da87a30ece) (ReplayFast.packedGroup 6 0x1e3c8be854123ba0e3422d88dd02f606640c68f63228a461c30a84791d0e400c8a387f91186208c8ad9005230b16944aa5145871a15048be91dd11ba05ec0cc818d1ec6226c4628825228a456e047876707e20b7415280b70026463404f873d03a628aa8a2c89911861fe47fa8479228e477c7458fd38b4a125246ed17d0a8247741c6808f08b6464c8dd80b50172010c15288dd239a116444d889f118a22a4412887d05ba0fc47e985690b4a143c7f94fd39136231441282dd07d207b407a84591136227c46288a90f9621f476c8ce11f9712b42884ed9805a01aa46ed1bb2326477422e845b08b23f948cd8cdf1fbe18541f48899113a227c46188b711521fe43f8887d0a1e15a40f581ed02b603d473f80bf005a04541b280d08a8315047e78d8504f62116018917a8a830e342a08845031a23740a98d2e91bb05046b44845871a45f48eb8541108a04c47e5808f058a461476c80b9118a1684152882511ba07aa422cd8d108a05048d0818d1cfd3f2e8eb808f033246148d088c5104a21142cd80b903d6391e15288dd87d20b72422cfe51b1a467c66f4541a3ae0e3422d854102f606348e6845d114245144458d2f0fba02622a0c8dd071a45f48eb915d058a21148d08ed907e2391c2d08479092a150434491bf19d53f1e22e845b2006365c8af8ff09db3468472384790a820a7c4f589ef0d121cf2723cff71b22467c67148dd871a45f48eb915d011e117422d81990b36461405a80b92342231402182a50f96209416e83e903da03d446e86151142222c3ee80991b2523766ca8ce7005601aa2a0d1bd19d10e36047917d058a116c723915b071a3f2c7e78ed91f8e46ac30a889b113e2314454880711ba21f42a0878f826246ca2a0c4791fa247247e983f50afa1e3c2a081caa393116434484950ad2167c2878fc8871b456c162838d0262023c8d9c09f2293028c01e829a871b45f48ad91dd1c8e023c22d84591d7e0fbc8ed817b236645248e488c51136210c43c91870c2a0e3423c8e87069e400c8e9850f1fde058c279809f002e04b28e4c08f100e20940e381cb05ba15a41528495016e004c029809f239211e42be857123be058c7f986891fe1477e74486891d15472607b8ce2a293456c8be8e471d7e476c0bd91b307de477422e845b08b245248c3861508f2400c8e491d38ad215f424a8689200946ce1f791dd08b63f847f286151136231440385770395467616e8825118a226c8e6519ba3ba023c22d91b31fc9457622e845b1fca45746c64845a3ae023c22d9185118a209416e82e1054a02ec009801f00a6467412591d7058a117444f88a11152222c42287dd013231f4128919b1ab5467630a919c9c8f023c8ad91d30262391c76c809f002604cc05a81a11ced391e8e991db027a052472351d39ea6456c22d91dd23b605ec0d08ebf07de477c8e98e870c2a226c46288072381477e8ee845b239a452622e8459229222628edd15b23ba3ba41f791daa3bb09bc1388279217e3cb28d9d1b30c29476e22d91cd011e46ce8d9889aa3b3166424a515ba2b6462476c81471b0946260a981491a8d456e22e845b22b63f3c6c2827b22b9456e047845b23ae456c1f7918902f6476c6ca8615113623144038825038e0b7415280fd23b231f28edd1d722b60fbc047845d08b602643ee87d7111623144508829100e185416e81c7054a03f467391d980a602da8c4d18923af09e413b8d94a313023c22e845b230a2314412915b07de0b7415280bb00a6462463e915d19cd46266b4919f2339456e22e918922b6351a8e2c8490fbd45f68be919788e237ca8c7c17b231d465622e9196a2fb45f4236919503323d9a8cad17d02f646ac23691951f963f3c76c81a11cee116c30a889911861fe4099914788ba11648a35195a35611b48ca8ee7230e0fbc44d88c5104a0b7415291c519c6475602990a2a38b46542368ee7230e0fbc44d88c5100e45f40bd91c4a39722a440551c98396472c4035195a39246ac8be817b03423afc1f791d3026e46528e9c08f08b63a1c64a861500a6226c05b88c5054a209416e519588b646548e651d19186208a8cac3ef2329451622e8459228a35a28e7c8c510f147268be91ab08b647248e6c6151ed5472e46287fb228d47260bd889b118a201c75f83ef238b05248e0c0f7038d465644d88c5100e463e2c681caa2fb11c423791ab08da116c22c917d231e388c7108e1d1c4a38448d687510c2a386c44f88a910fa46546ed859d0ac613e46e481450afe143a8d1c24b00f5465622c91a2a31f11bc8d5917d08da116c04791951f963f4c7e78fd1231e18548d6889f1f9222a443e91c11db216748e251c188b2161c0a5850ea32b023c23791ab22fa11b48ca91a12382338c6748ceb0b3a1d448e2c5630aca13d405a91c380b613128e0d19508da47048e18f66a38311bc23691ab22fa470423f82c50e7a1a7c53151c388de46ac8ca808f0b3a470c05a80b900ba016c15291c50ea2158c2b291c789ea13128e2c45d08b6116480191570c2a07b40f588991136227407a813102b6230c46288b71d121fe441287f1017e00b406882dd06ca04528e1cf6b233e35a28e0d1bb237a46fc8d68ff7233e36428dfd005233e36628ded003233e365a8ddc08f231a004c05a519588da3afc8ca91871136231443391b98b1a122a8dad1090449))) (q (ReplayFast.packedGroup 6 0x13b405387070a5220a424888a1034605ec24a91dd0a5a058c89d82c50e1a386431c917d07de12bc22a81050d32131407c855f0f4225ba8c4c239057545f689d8ee8a29303ec038c02d00e1228604788a09053045405387070b2613b429488292277023c2768593033222862b0913b016920a68eb80a70e0e04542c984ed0a5214b4098845d11423bac6ca83ef01321f74445882905ba0a948be808f09da164c2b080bb227712648e148a1814e1c1c08a859309da14b48be80a70e1a475c04781150b261c1c276852d026214a4162845d08b615842b1914907de468489d8d9919d602643ee888b114220a430982dd05c21714152824b04a202ec7718f30a2770b148d687550932023c89d51498b2613b42b084990ac6023c77791ad0eaa44ee262832300b60aec05d4115822a3d8a773c08d02d23b9a875c0f71dcb451c740c1c7101b1fe446188048fe746b43a8913a822b0454053847108de11b43f991891d0220348d9808d0e0e066405c80b500ba016c875871120063b9480250eb83323fc47f98ee5a2ae0adc2ce87510f7607b41a583249d033fac3888ff6901b029c23887f3231243ac0bd81a11ed61c447728e81026e163440650eb814e11c43f99189236604548c991491dd63fbc67383ef0b0e054407e91a921d5452623787111fe23fcc7728ce10ea20fbc8a48e8109f2158c0a491aaa2933b941f7846f1fe21d4416281372356158c2b284f51dca13142c680fd063a0c84073841715cd1fce2368471022a02340538707058a1fcc0b4892b1c3a3b9e8a4918c925713b449547f38fe63b9a406ccdf232220328d5c56901fa122c8d4c1cf230f21bc413c84910191fce2378471014e1c1c27687f31c42388c38691a88fe711bc8d58115014e1c1c3f9817b0342068c4138e19a30e47047778e8b07de04dc70c51cda36211a270cd1470ff2230c411880505c2071c12580f501ee386467551c189da16543a885292272157a8d8c6030c021aca400c2a505ba474440051879dda3a241f78137228e1fe44618823100a0b840e3824b01ea03dc6748e1980a600dc03d47f3814e1c1c08a91ab0fe6209e3868f6a8fe73864237846d232646c4276808d200e3bb42ca83ef0a5a14a40988163094e3a2407b80bf005a034c3f887f3116e22a441387cf05ba0a9405d804300d50456053845d08b604548c38f6522be3daa8dec1991f8d46ce386870f1fdd463e04780b8a31338843888e1aa30f36543888d8e99bf0fbc0e54115814e337c08a8f631dcf11b47b34115a3ae1c1c22e845909da165c29685290262057c2538ee71b1a045473f4ee789da475c22e847108de3b9c7108d191c46372438680991c4a1f547e388c302f62002773c46f23ae117422c8ee70e1a36547438115813200c405f87d50fb2230c45b87f90fe20452773c199234213b4299845d08b23b9c8d8809900561f543ec88c3116e1fe43f89189235a461c745518988ba11647449187817e045608a837101b13b8e009801f1dc53b9e6cc8fc71b2d3b8e14f82289c3346b47b74cdfa3ae461c7738d8d1dc63f848ca814d07de11ec3ee87d71c32222c4628829100e0b7415290a300a6237466f4ee7a3ae11c42368ee71c3a36441f7808f232a05343ee87d711162314414880705ba0a9485180b900a605ec8e08ce2a30f3d8c8eb82c508e211bc8c491b31c423bac6ca900307de46543eb88c5100e463c8c3859102f6072a8d9c47108de13b405387070e1a463c71191a99c4a46762ca91ad0ea214a489dd13b0abd463e8c4846f23ae029c383808f1d7e46741f791950fba1f5c44588c51052201c16e82a5231e02e28cec4ed1b32365c2ca91ad22fa14b28c3d1ad083a0a7c4f0517d834205ba8bac29f166d45168858fe708f23f82885c46f08da3fe2053c0a71ea5211605f80d0908713b48d6910b0ac5029e8d480a6904b1604285438d8b421242053c843071a1164422917508f646740539187228a3faa053c84322fa166c24a8843108a45f41c69175233a11f48d986890e7a27bc04682c508b60a6c01e809f0262056c8e688991136230c46287f9104a46f405391471cb546f616e83f11edd46ce22d845920063fc430a914582ae45128cec08d058a05a48d9517588b611647108615113e22a443e915b22ea386a8bec845108645f422d84591fca185444f88a910fa456c7ef917582ae3f2a8adc08d218d3f1e2ce9174908b210c1c6917d22b64674422847d1f8e476c8de51e38eb6158a8f0c0390202098404251bd858a0a7c8de88e913d627bc4f087670e7a16844f490b513da1dcc4f886f30c9a0f6c2768760a3b745f41c6915b108a11f41f891bc9f8f3f1c8e4c5a1237f115424851bd858a0a7c4f58f6d23771a247b7519f8c9e11a2422ce21108a34628cecf6b1ad2467c65e519b8ea2198a8aec6c50e7d456e6c6815322b9210e42181491d7d1be637c835a9f9f00dc04f4843a3523afc1f7838d22fa116c4218f6b1ec6185444d88c5100e37cc23e80a71eda072c2b484950d12163c7b7484387de210a46ec57701fa073a421c45b233920063fc91468f1f2314421456f8686105a2a0c56f0a1d0e3604782c50a821e3c46e838d0a823f3c22d915b02f6063473b91472356200430a88491145456e047845b08b246ec05a8fc90026424c1378615228b227c454887d1f9523762a0808f058a) (q (ReplayFast.packedGroup 6 0x26204dc0870135220e8a2885188d6442a0f8c85103e1210642888408d4b22fc35247c3917e1f0a424c8bf11211fde42487f68fd721243f54839918a20e2408c8c5102121d6459889290e7232c464483f919620fa40ec8d31039211e445884690c722a443a4861916e21ca42bc8b710ad20de46188368023230c008485f9186229242ec8c311051a9645a86a488c3218c230483b90c2118241cc85f08c120de42e8460862f20ec18b480f90720c5a3e1c837062d07c640781f080231f0c00852338122023c0d4523182b6027a833c4770112419a917c7b12169257e250895ea0db1e84836474181221d02095c0910255049e0488126825b0244096412f812204ba05dc08f017504a6048812881470234051409d811a0272101c6c3040502d604780b4813f023404f48a78c8e151c4538889915222228a0c087027602fc8a0809aa45b0104258922b8bb210ca900c4f1240148a6080826300f5489e25b8461086e217c4628854a44b0ab412440b3811e06343a081eb003a03041fe840f0166488e15683249157222c455522188ae10ba90fc7450c8d44c627685972261037e15986608157014404484230f961f8c42a806b00da02a4055843701be0f3c1188334a31701548c5521d87fa0ac417f5213810e484a8c5c05706492066046918a866b45dc03583351031486e27685970ac1486601692109f9f02340b48fcea42f133403552138056484a90ac0fb10de01ac3e9c8490fa5484e04a87df8fbe21244378484a42303ec035408585023c3a041c08300260212907c6cd0e7148362cf8494a4171c442875209809645da903c0fd0b06073a117c04b23ad089e1178019044d02de047805d056a02da902c49b09fd480e0ce8324a40313bc3595145a28a11cc23a9016a3ff456430b517d82ea26228aec67b1ed543fe3de915d0f7d1fee46287fa901745f44054879a1fe21e243ed17d10f947f614f822ea3cb023c27c81a123c947ee8fd8d451a5a04e46c351fba3f604d40a78e78a3f73b6c0a18e44a3f309ec6b351f78f961f5e46287d6a3eb086413351f387ea3d8283cc02d20f147c602591ef805a475a8f6c27b1eb947ae020842ea3d313b429551e789ae14428f2c129003a02d28efc6fd0ec1477638886148173023c05c51bb87b246ec0d7420b841609921aec3df06b9476e3eb88c50f96475e07e806a9a4b34940a6813702a234ca692d1d702b2051469251d79a920504724519588b611643889194a3a71ab430191d18bde199a8e1ca2d144a1dcc51451c18b12143a05cd19f017146ee18e8416a36f0fbc16e51b382a6055c6cd482b909220aa8d5c1eb03ce0d0c20c51a989321aca8cad1b70c29029e053846b1ee9464600f8228911f007c1124803911e200a3f7c7ef00dd45f645487cea1d712b428650c781c6446a777c0fd00e13b9e0bf857720d13b962868e21a39e219a675c5c51137129c21941159136231443340a79ea6029c08a8cea9b9316644aa4ceb9eca1c447b548dd86861fc620b832102111fbe3e587cd918a1fba22ec8b70f9a01c208ac115014e1fc422e8ceb1b921c3471088dc9d170c8420b4ceb88ba023408a80a7058a33ac2d0859f083a3b947458eea9dcb167c2d0808d0e1a3bbc745c0f907de00fc04f8523085a123422a810515d533ae22e81150fe2029c162849511ba3fdc23c90031dce1a24775841d07de474c51248dd89221254046870d007e431c22a809f0262058c7fa847923be3a2c3448eef11ba33aa745c4791dda33a446ec3ef02fe43aa22ec7f1022a029c22e8dc90e1a2374710c59f1c4a11ec7fd4dc99c4211ec7fb48dd8e1a23746e4847b12aa38926e4c8dd12aa3fea46ec8dd08f611e471148dd9c3a11f47fc48a1896212bc8d8445d9ed6475c3f88115014e117438688a10ad216842cf8eef1b323fec1f7814d01321f5c4628807039623740bd91a119d5228605381150fe21c3424a91bb1ffe11e47fa4829808210ca400c52909621fe625791cc8fe3045405387070b2613b4296813110021fc40b48163105238847758e8702fa0fbc8a387f91186201407c81c69053164c38384ed0a5a058c0b4852902621c3441483ef11423894745817d21d646fc67548a18e0e164c27685290fe61c1c2c984ed0a5214b40b4870d10520fbc0b18131058a372401f84b1095e03e4450817b1dc922862b084c501ce03ac4504ddb81f2034a414c4ed0b263bbc6ed847d0fe63bb23f8c801014e04548eb8f6b0e0e164c2768529094e14b4098870d105206cc0b78091096212bc23484950fe2389423e91b1200d1fc6344809107de45f48ca803101f21f5c3ec88c5116e201c3f881c701a605ec05e8563025e1d3c3aa835aa31b157c07784c4a2fb346423e8d96914306cc2b08563098a1d3c3aa831d01e21acc20b890d08d2170401348298e1a1c1c2c984ed0a52129c29681311052057c25788a102f60e3424a8455237611746e49147017e1fe446187d50fda44ec04d80d301f631f289dc031005a31f2450c59309da0b142b084c5063a0c8407388a1083207b270cc8b70fe137266e4847d1d1122862c984ed0ac21c1c2948499098a039c2b184950f4207b2414cddb02de11f425884af012247347764801822a164c27680a70e0e14a441488a102f647742968163227604c470c8eeb1d0e0fbc8758ce71002475270cc1150b26) (ReplayFast.packedGroup 6 0x20ea9ebc7eb26894e6607e9398a7ab464c1f191d4a7a706948c953d18a8a12d422353cf854e02b299cc12d267204a245fc059117d4f3601b93baa0ff11f483f53cb8e16162428953c9865a1b729e3c32305754df69be8740a7874f0c06953c58a5a14ac36786f50d654f0e003806aa7171c049c553c1817e4da29dfc6ff07c21d7a9dec4f3035e0f7c09653bb82c6027a9dcc1a123254ede4398712a76b0a3c84953b390c621629d8c5c103f14ebe24c84b2a75b202c0e453ab884218129a9c1850ae24d4a9d4c4fd09f64e9a9bcc08d034213e405a918f08d200741579379025d4e9e2e685d30d654e9625a93a38ea2159a9d0d08d08c14e7e95593450fd622029cec26712c94d26016804523ae1f2c3e487fb20c24d22863d0c700f94e6e2648436a73301149aa539782c649ba3fec8570ff91d2e01f874aa72b09042df81f8917f111c45f8448a72703bc26350718bea41c29c8c6cd0bb54e3e23c8836a44702d491190a2a71b1fdc440538b87ba0d6a923c053248d4e2626681c8a70f068c0d28324a4470f8c91153858072014c835538389421312955c57125554e060bd88c8a6ff4dd41175271845e012c23984b724e14df60cf937b88d204b49bcc70106b54dde2768528a6eb1f2c3eb9244a6e712ec252537180564cc4117536f82fe13ac45b536d863206aa9b5c1f306494da60bf936789d6044a96cc14725b2475a9b2c05b00ba0c929b1c04109fa13ec92f8432a407067c90153618512089a9afd30f08d14d76274817d0226203640681c8a3b701148ed528789d205f49438112a6b7007c1155359a3624cf29abc0bd1bb712b46ed5355830a15dc9a9d34526a307249a7d1cb0fcd4d360318324a68b11ec9a2534b820a25829a4c17d228e02a29a3c0bf01a54d160c280a8a687014423b817d026a4d06054906301294cfe2fd933d812241f299dc52f025a4ce61ef86f8a66f175c9585335867a042a999c0fd24914cc63e5932f8fae447a996c52f0b8a4a0a995c92123ad4ca601b809ea64f0a5401e809ca64b0a3c0515323812a4c865c787daa63f38643fe531d84e6025a98dc18711514c663658310a62f0d04132512588f6061c05648b3a24a22ca98ac19923414c4e05b910f23414c462d1852ca61f17fc986c5fd0d654c2e36a8314a61302fc09d8890a60f10e415285dd0cc14c1601d85d70512097c219822704521b5c00f807b02020c42981c85710f54c0625b8436a5ff480435985ff08d14bf619082bea5f718c431a87290d394be635884c2a5ef49b43f08068a5ab11ec96a52f5804a08a2979c5d723d54bc6139825125ae4822977c33f06214bb621c913720cd4bae1398251230647dc8bb52b5a56a460a974c5cd0ba61094900852f25cf188423452e589f61aca971d1f7012d4b86397920108d14b7e1ee86f8a5bb05ec942c13b25094b6e02589158056055407d891501294b668fb8094a56317ec14492b0a5af47dc8c152d5830e02a2969c4b7145d4b4642a87d701354a4601d9290a59f234c03d52cd8e461aca965c7290c5d4b2622885d72209449634385fb00b200ec2289291085a01fc223810101fe4364892875b0562198a459c059007611449489105085a01fc2e6825b0bda22ca963c25101f601ba962c33b25871b5c18852c1851e42c295fc0410bae10ca95ec7c10f7e4aee3798764912b0f8437f8764901f225440752b984ce270295bc0b500b60c9295ac7d9256724848a452b18d0e18c2957c037212549b623e926ca55b1b5c4ad52ab89ca143282fc10120bd4aa625f80f2a4ff139493f52a7a38a0252952c7d5012922ce459844aa5471b5c4ad807aa543151494fc88910b14a762e986350d9e10ca94dc6cf0e754a6642987c8a52f18d42938432a52b00f4143809ca5271274063529188a2016403e528f8ea2157a946c0bf027e044a1aec70306b94a2e07480ed004d4a2683080a8a50f1ffc3f380a8a50b02fc08952838e0e185a940c169014549fe2b5850ca4fb10b4675c6d30bb5082601a820919d6036293dc4631f8d49e60638026a4ef19a430952758e1619e430a5273a1b2111a938c7c910a610da937c03f013d49b6022907ea4d71d943dc484d882a07b241fc83f109910ee33385650bba12d421d526980be0a9405d526783e6009a932c4150d160bfa46dc84111b5498e30a926188be143a92fc5d10bb21aca92ec4f91f8d496e36385b70bb549663a887bca4af1d4c92ac0ff11a5494e01d805908a201fa925d05d09d2492c089525182aa0262927c7c311ad4936253850ca497003c41b52478072491a924c04500d5491e12f807aa48b00ac04a52438566428a920c4b7119548fe27588a8a47b0114054523b84f6460a91cc27b228148de159918ea46b011483a521180be02ea8a9c0452421452e27784f10ba21aca8a2c7d7228300c404b510b8dfe0f841ad50dd854e419a85ec1871122425600380a8a09f17d4153864695fb165c276856291a7096c13183249197014421b48c980be02d2462c0450faa418483a433580560cd2461c0e3217922fe0299094916f022c8a548b5810e4372459c499209d22a60189140914b11ac242489384f247e2448c08b22a51d2e046874a9117136c57e443b884610ea21cc4230871044e0458112815b022405640af811202ba054c089015110de2118436812b021c04a4099810e)))) (q (q (ReplayFast.packedGroup 6 0x11a2ab7c8d70e914c1e028906110a64c1c83a556d852e028a863c053218e46829ebd24100a24f5c42d556b809612dc9508436aad313a409c8112aacf05442b884e5241555960a6809aaac7186c3118b8aaac3162c24154af889e10aa9e8c4e510ba41842b89345030a010c9e848cb90a6418402888cb015212d4a57555f88c618742974439809610e2aaec5930921556e13d8096aab30fd4a9355578b9a174caaad2010a51554e22d82810c255546015814f26fd553e05a81ed00b601748ab554d81de130aaa5c18d11915526227842caa8f01f422380e722354a9e28792a71101551606284a4aa871b3c25955198b1a03f4a8c848aaa830664464553f8e5618daa9ec40304ba0c02a02c4ed0b2a5012a55d4ab013154ee0159436a69b01849a655398062025445c88a4aa6f058ca265535808a4b62244c58b091154ce082888a9dc3054c0a38ee0aa63050485e552f807e10caa96c0490f8d54ae23a843697bf2fac26c8bdeaa53163c2ba8efeaa4f163c0e75525890609bc9fe5523a39654864358482aa3f234404a551d808a4862a8dc30514e55466a058070aa2f017c22355158686106aa89c0e7098954464cf89950996265aa1bc04508e250dc035535b80264d6aa87c46f0cea1212a86c045124f00ac493550b933e13544cc550982f602eaa83c46b2a0b16342415503804a08aaa80c57b090553fe9ad807aa9fb0d9c50354fb807610caa7cc4b529ef11dc46554f592c226340668994a9e711c4241445d88ba1f62a78c18724791c9639787251f2953be0a9827d013553b629086cf0e6d53ae0b6809ca9d3112426254e780f2115aa72c4c311152f0e92f882896670dfc1c1837317f10dee1bd836f16660d9459b436f86f60da41b78bc297970a0c5e54bc9851251825e0cf8f05063d6a59ac46d0ae6120a1bdcb3517820dec5e454e384ee43847a754bba97635e25e8c16b07792f2e13e8f1a978f538c5e88bc706ca2f2aa71d4e317920dc45e154e386d60df45e054e181c606c2232c46501c303940708026a9bf11c483a54dd88e2380e0228e0320e9536e3298448a9b305ac3968530a17b4174830847b21791ffe3ff886aa9af1a0ca3054d5808a014463e54d381d6009a625c22b0d520c42623c5e30899310e36b831293cf27a44f384cf13d9235637594690e2a21cc46a4af99886311c57a84cf15f1311e26984d11895310e6218af309b6311aa68c05108ee02ba1c3c38706de3072a67c573299b11b424454cb88e212126acc27b04ea09e46ac54c9959a2b243048ac6a98f118ca62c6830c5d4f2635d93c88f8b1f1446754c3917a22baa60c83d118d52fe2388e04a97b01440228ccca24b01140364c5d8282026262dc0610891315e16e882320cd314e8928b03a0b62242445cb031116314c26884cd18b5314e62b84d718b9222e26c888b09a6314aa5dc4b71afd52e6344848ea96f12b4a5654b58bea11bc41b54b38cf6121a944c04525121f522a4c17b096a1522a58c1a1234152be0bd8560a95b0554a4294aba11e1432a54c867294520e6272846d1071529e0288438a94b0f8c15d54a38afe120a9a4c1332691528601b93b4a93f1d142a3549d82da526e14580a2a9330d1c1345151a2a2026aa4bc40905f952560af8740a92713e40c88560917f00ec22888bea51b13a49465491895a49faa47c18d0169523645c8486866b00ac0229235015245dc03583cf01ba0b1c1188334a917120ca44c867290f1f5ca42c03102aa0252a41c04b086d52063b1875d06321a9c371547f8ca651f612285eca8f713e40955479804e08fc19246f78dea1bdc234547787a21d1aa3ac013003e08b2a39c2b728e3065c8c7546f8f7e1ef436290a4a8db168424a546b80be428aa34c6eb0e8d519e3b783c907f15196326875ea8c711c4242941320e951862fd8632a8bf1bcc3b0454189ca1502a2ec4ed08d148860209220a8b700cc1408096a8b31a1c33054578ea21992a2ad4031149514e1f3876490631c1c294481b9c16157c1f3875e84ab08041838255103620c299dd33b025102ce0af80b2a8a3118c318544f82be5136279852aa897118c295544980b642eaa23c595251d4cbe9978866a88b1634a1b91d6a88747148975441805650fe0a78094a84300aca10543d805a50ee23594398b1a08bca1bd40b090550d6279812ca867248490c5431a5121f22a17c14309d21432230c461211a142a986c6370c621bd4986542da246089aa15c031027602fc04a87d50fb2214c70c9429886e4e6c26880d2a84f066405a53a1a4fe13949d054258d621812a11c7290c6d508604b94158fae50544338482a83f14a4a0ec5ff0bfa506e2589419895e1acaa0ac04b0faa1f644298921282948560169214a82f03ec069541580d6134421b54138fd621baa08c17b0ac5503e2c38482a81b2194240540b8fa621baa04c587225d501e3a88564a5b300ac96c54058e5214a29b0c5d726c148862eb9220a807215c43454019c42144a9ffc8a527fb22e404b53fb89d220e29fcc199246d4cae016932aa28b12148a288669047418441153f78b6e11229fac5950a594fce19e8106a7e341849ec53ef803a02029f6c5fb0cc54fae22b90b2a7d300bc93853e7896e15129f2c24b05f54f8e91193e1834602d29efc4f709ea4e9a9eec5bb27b708fc0fc53d980a211dc054483b90ae) (q (ReplayFast.packedGroup 6 0x5aee1dc815d06c14ade88792b681db0acc2fd96bb2486198c17d82fd231e03b41f3834120a95b161dc811907815b0e395945ead830bec17e834104d15afe39a816b1255487e23c921eac531d1453256278b4e07aa943c139250d4d7609c935ca497022c925556ba22e58a29ebc6bd2c4d0fe63c083f8a63711ccab54b3388ee4f5a1b7cb3306dd457e275931aa09f19bc827482f810e457a196c32d105d57fe1d995feabdb1674af6524188ee4902ab2c02b2ac931761418c5ca9c70d8ca7150e184f64382042c28301095af634a920cad770acca2c52a980c24aa2854c68921515a6e2e0969a879b0f641e65585807256123a4c3c90e91529e23b94a6a9b3168ca6c525d83224972b5cc1a507ca02eab5bc3a52bf15ad601f842c98870cf462156b381ce44e2b58c6c722a95abe3a28a6b94d228b43c08a6aad5b102418056ab89e611a2b54c59b21095a9e279815f0a595a9643396a38b1a53cab50c7352d055a7e2728544ad3b05ec097569b8e0218124a6c94d0cbd585601c9614ad33063c1fe81eaad2f114c1c6407da31601f2b4ac5b720955a4e5c787cf24315a4627685970a555a3e70c8808ad1b03dc068568b88a24412b44c45522095a1e2cf848ead0b13c49d3443988d610e2b41c4f302ca14bab40c15d06aa063c0935255ad0201f492a807ead03015c02a905f11a6020ab3fc19109f20574094567d852e424ab3dc007100e1f3406956798aee12dc2398544acef164c24a506b807241aab3ac8672ce711c4a5156718b1a56ca3ffd5010ffe4f02b37c29b216159b601b805908a6551a90bd217086d59ae28b8468acd311b42b68482aa0311b4a805667808a4d12777ceef0fb159969e381aaa6fb058c279808d013e005c9be53c182664f02b31c2950c69598689787d30fee4f0ab2fc0f72cbb04cc9a3565b89b625e2b2cc97709a6291ab2bc6c90dc1595625785152399594e237866d090950862359420a7cb0a949f256518d1a124ab27c7cf00dd593621184e508e620dab25c6610cca0f9c30185550ec159262e2842aac8f03dc0828964ac8b012c9805433a8661f62b21c50d08da54868469520ac83502c8a454438afe52140aa84ad288552a63eb94a8ac7f113c24953d188f64f42b1ec693092558ee01d845108590d76092835cac7300ac999563788e2503ab1ac47b015158ce210929aac63051c9cc562f8b42125aae4c0452b9241fab16c4990981588602991a10076115424881d900f94e3e272938eaa2b1a3422a849291b709cc04d43cd83ae54521cfc39f25bd0d461e686f106a2236c3a3482fac4220bc9e4526780c6499a980c473260158ae0738106ac531d8c41a83db07793b7632d84689c8b39140c38edc8e2b1bb438a51fb81220234692cd2523f5589e1c0860f0e25589635c8337866e1b7286fc83d21bd213e16c87891ea10fe619986b706d61bb41fc884f0e25588e048835906be0c6435386e6ac431aec183561f8f520d1483b561d811e3752b0dc091011e04ec6e7561985023c4ab0bc16b2c0d585612f8228ac271b1437055f5812257d2b08c6ed06a5583e1f287628e931dbc3758748ac1b0f741b0560b87ba198ab04c28504494a2694492448c8f11f432348139026081ab03c72d0a59581619182c2a6eb00ac022937500d92f263438bc8ac070cec36a821b062557f636595fc8f87013402787c2ac030f6420d490d836648cc48655ff8a4e108486755fd867e1b9a187c33f0d960c3a983c477260d57ee346946c903f1f0c40f82a8abf31b5c88455f78d221cac31955f587ba0d62af9c7350c651e7647d80268dcb0d143ce86e48fe30d0c0ee87f0a12f0b7484b809aabe31b245db55ef848a0b02af6c7550336158aaf5c321098557a65dc90af010522363f5888cabcf0ea420e53e789ca4f9aaf2c14f0131578e01b9586abc30b6c19782dcabbf05b4adf55dd82c60272aedc27702b20262aecc57f090d4c76019931cabaf025c3eb88672a1d575639986b2ab9f13b4ae755d3826a0252a96c0472a5957465db81eeab9f164c2b155cd82a6026aae5d26d054e571aae4d4330fc953c623d94f0ab8f208c16d55bf807a56faae2d1b128b9570e2c38486ab8300f41489092ab7f0a4404e55bd829641a2addc05d057556e62cd8490ab6f0cf41864eef92423bbaadac58d2b5556ce07c81c88c93017c43686491156117c32146478c8e41d2ad8c2b323a956be710850eab5b0acca3555aba65e122aad4c86110d1569e026818101515696365895aa86350c403555a3808a00ac242886710ca21a43eb906112424914054806b026256860bd80f503d1567e02291ee9db3011476c519180264642323c7e91156191aacec01f219a1122acdc4750871566619e8226ab2f114c02c8448ab2b123452c55938b6e17aaac8c471008a1214a05806cab1f2294a059208a65722949958868ab1b004c849558ba1320262a43d4870fc545e62049178ab1312dc5a2418b8182062c094558782ce0272ac2c25903e60892ac1c50f211f423c04c55818baa173c35948a7816a428c0bd82a5114d55fea4694848c9321b443288ab10ba151c2a1817b096a02ec22682a50bba1922abec1d5119155ee2b694ccaaf31034204869c8bc30cf408445b3846616cc2f0557788de19b424348cb88ee232aabac58d01fa50daab9c46f090955c62fd945d23be) (ReplayFast.packedGroup 6 0x534709585bb0ae4bd25e5cbcb1eb96166bf18108b0af097412b8324aad3063c1aa97bea12b05f484a9568b0ab09f47ad585380b2114c2235851800e4c02121d47904860c92c27c7290b465b9ac26ccbb04fa32bac25c31b30956076c0e92409faf054c7eb57f58b265fd2c25c319058561260a781591bb1372e0bf8dcab08f164c8425845896e15d43a28c5ea82b11aca0a5843851a54fac20c4630a5d60fe2378e36b07b476c04a583788e260da8f4c47b2861070e2c991e8837306e40e19430b077532c3349836b0731cd431a5837a24a4f9491a549f88fa13ac0c3949eaabf1cd4aaf5753830a4f6208ad753022a5beac1ac3db0cc560ce096812907be06bab52c7d72d4960c62058300b05f05ec9ec582d850632eac15d0670c7e529ac14c12d018a1acac13c147013560961408eb0a47b41dc37186c90a5d24a64909332837b025c3eb88670faa41842388929247a06f4a795823826a3982c10c59524b1607e142816525ea1d02c0ec8530fa90be620582f8b0374cbcb29581988e2219c43288690fae41844909245247a06d4924581788160bf21c7c70d07e60e3a8d3c677234d60563a191c30eea1dec52c581382ba0792c08c8532905566e429959a9d1b05640a08e8ca57b4af4a3790a50d4e1d92c07c4ff08d1603620a869505f95d4e3869752adbb0a14b6e580b915621b4b29580985023c728b0c40922c1601e3859752b00b0a1417c444b80b2112ac01c6af0e6d60069a684bf08995ffe52d81e114555ff62fa866b0c215fee2d0852ca8630114a1857f989ca142a19ac86510d241844908334afef117c28557f589da232abf7c66b0bea5fbabf9c6772fc95fc61418df0afdf1c348b257ed8b1619dc24057538cd65d4abf5c1bf2fb95f4e20497d2afd310f444557e780b241aabf2c47127f95f8e0f780e303d55f8634a97d8afbf5b2c71d57dd8bea19b430a57db8bea19b430957d98b4a125abebc7e510ae4902a68c17b29a15f560af81eeafa70a1418057d185621d4c33257cf86360422be6c59f297147060a7870b23815f2e27981650a59485e0259216a6ef164c9bb57c982760252b65c66d2d955de602996d300724c54bbc445d84a2117498e57c78aee5cd29c4c4c927115f1609a81c8af875e1468557c180a65b4c98957bf82be5c5abdec40d02ba07a2bddc3d5072e1be2bdcc1550e164542bdbc66f20395ed63348618af670fd40e757b183ea009abd7c30906495eb612285f0af5713cc09757a986120d3284cd0992ab55e5e2379796af4f05ac2984f2d84e63cb2bd2c33906495e8e2369038af4309cc78d4291807a0a42bcfc05f08925e76a35824529495e4ebc99230adc311e4b70579b81f604fc06957998b2e13b48f157978bea1912bcad1590c315e4e009948eaf2313142b3578f8afe5d2c336846f28195e36a019300ab0f045424042918522561abc5c0b728e60ce495b578984f21c4430c578790ce59a2bc2c19923595e0e38881450a1d5e063cb82beaeff0634a4a577da99e35babbdd2ad06221b442985779811e51ac4648197221e5ddea3c82452eeb257c22656d380720404b695773822a1862bb8c3d70831211609b80f7060a2112bb7c8532c893bc61f88ef0aedb1c4443c576b8ff64da2740c17f1d024f02bb4c14901a55d9e2fa8475106d5d963da841caec70fbcb8dc0f92e355d861ed8762aebf052453c575d8e020d7abadc5e9089949a61f791b724d20732bacc1f50b855d5e09b81ceaa13010ca84574b81165d2abaac57f09154fd627693f4aea717d430a526384f21c440a89262aea31d5c382574f89ca59e2ba6c3af04555d2e27494b4a78f0c849e3574987b20ea420b57478ea216543df57458182009aba1c46b08da3e82ba0c5871f655cfe0019568ae7b05b414d517f890a45fc16d573b86460c6c0835739863e06aab9bc26104b20c92b9ac4b70a8946de13c91b6824303a409057338cda3f0a7e2c6771f895cc633a903eae5f0f7415d526982f649a2b96c02504495cae0d282b724215ca61f283d70f75477613c91dcadab0684b6a812eae4f257c013450d89d21432b92c2a528d521e60e788790a25036600680d88a1b04e4286572381c603043a05721856e069405d571f82c613cc297571d82c20a6ab8dc149039d15160bf84eb0a895c660b1971789e604aab70c08b2dc15c569e28468a94b2324a52946aae270f6420b412187be04840d55711829a072ab87c2af231e0f6417e4e498276051c0aa8e48a5eb005c97a53e180b64f82b86c4e90286143ab85c01d025d5c2620483c0ae0f118c319570580ba488ab81c2af231d5c0602f88c90326488ab7fc18d02555bf6b7e814102b23a72b7ece7d02863f62aafc6372abe18d276dc15502a63b6ab7dc46f0ce21222b79d6f31e395be6157819701755bde27484e519355bd6237846d20495bce13e8f5eade3054c7ab40ed8d0e03b2b77c28d0e6a18da9fed3fd09095bb678585791e015bae0aa8ef4add30a34af952ab829e4aaab73c62f08c614a2b72cecd0af23b12b71c47529055b862758836adbf089ca3a82eb21455b7612e96c6a7c7014c9f156db816a067491156d9834202d2b6bc15f031a1d04b6ac01d01695b4e130807aa5cb13f497254cd8af65332b68c4630c695b3e433957aad9b523404a56cb812e11bc3ef56c98332463ab63c309044d))) (q (ReplayFast.packedGroup 6 0x25c2c54c0f712c5629eb348867239e62960a59490a8b30acc2fd9458aa3f00c4a8f48d191a24912c51c17f09d64c6ac50c02d2ae95b5627c96d496b32d641b88b4cb13f4854241589d8d821c52c4dc58d1449625e50a8a0b06ca2892c49c2970139606e986872f0c6d5c9e373888aa96b017c04794b4a6d304d49b454b5aa2e5674b934005800a002ca5a52838b8a4a0c29453ada75a01c2b70c805039150962e284a708614da682e96e1001e4da29c2c151270933b638391648c87190c6768ca5303635a29c0c4570859190e08a864319da606c63d484b8df61aca321cced0c86606c2c6884b026623240d08d36a3df113486685bd004e4e04063464399da606c2c688c92aee21a44908865011e190c8f78469000a002c27194b48c87017c30386390c86113407784c30d5e5092321c58d2aee21a449080f700e221bc413817b039a0cbc43291ef000a002ca5a886d115617746d782c50c85212eabb886f104e03dc4254ced822a33b46528f631ad6624c07b8147312e232408a8105034262660b88960b12f03dc08a81050b5225dc2bb85832011624e6b580f7028e447c3ed91cb3126212ac4ac5bd0bd9624e2b488c9312613b431c860701ee051c88f87db23961f6470c8921005a05ec0d081c707d201c49e1824b094e14a4295816f0e5a0ed434b8300b12703dc0a3911f0fb6472c4258577202562463028468afb7130c07788c8a7031abc302484ba7020722321c57b01ee19b423785f52f2e190c1e8853d0e8a54b40e481cd109605241fb41fd840207f4bed585180565b2ab67c001013509b61369593219a08a2995c2812d953d061a1810a994b3b1cc288f75194a4cac7a09892907320e4b674fdb822a33127a0cf41005e012c8f798910f9652743e6926f2162058c1478ea7108a3f6a7a0d2c11e814cae08a8f75198a19b49955893a16204541478cc6b123012c23a91ef124221a4a07988da5823e02c45c28b216150362c3940ca657012c9955885a1760c02c28c74b194b3294c28577b867a5deaa1cc1a10175508e0258eb781f6249a759c4f9034215826b1c6912845329665281151ac63acc640804b08ea47bc4908869281e594cc428da71b6e36ec39482890bae1a4431b4eb39ac63532418d22d008210cc2e285d10c2248044184d63b1163b1a69fc435244132c63838512994f1ca4b734ca5822a329c6528eb319624dc46ae4ca588ea045469f8ca5265e31e269fc475022a041475b8d3f01ee00b42c6822f24e224846b08869281e62146af988d1ac5329e653943930a15a162779684a87350e4763588fa432502cb29588d8b2a25daa1cc02f28716146c288ec0b0e705fc9e084eb30e56146c288ca6b10f48042ca85290f7a12bc3a786b2affb0d241344ca7b10e5ff4c458115194d622e23a932eb11350743175887822a31ea91fc17f247d5c2eb8580bab10b1644338848aa87311d4a1c488988ea12dcb22874510b222242a151f7aaca47dc8f7588389f206840945851a6e235aabfec115197d5de64ee95b712cd588634a8494ab63108c272883b907659122f5c02f0bd5566638597fcaa0f0a2c0b080a2a7c7055c9c2c7110a254b8e2dc8604a49f12b44b9524789ca4c6a625c6d1062917ae117828125c50456a83924f022a491c07f977900a65b4cb7c825f007256c482f9225055a07ccac985eb22c2312a927c1150e9635c408a938508a2493cacc8ebea49f588408a924704be4f8cacc9851022a097c9238f03249e3bf2c3bd30f3071614607a8f03257e4d8425b8573094e4ab426e986910c63c1c43596faab335414b1053e39d8e606cb10524fa7c60a242eb959887db0fb492756219eea2d9eb108b66822b0454a83d5b11f214b3e88f87d710ce541a863d11f0fae219ca804e9182aa4944607d8770fb52826a488f64822b014c08a803b016a014cb7c8193259e040491148d380a6523a08acf1916ce04548634263a19a07e497c844c84b716e430286a70bb50456c4194a11f1e3b1cc4190b1051609bc937803700a6096c9f096d927a647540b988d305ce01ecadb81150cda3dd208acf751eb60454182858d1f261654607425bb10642c41458475086a00dc029808f141202ecc43807b04c6096c178830d24064e4cc42866d20263d54c288e90b10f49bc01b90e701c60c6c18c81ab279a045c01381f90d621aa42dd84b3086528261458435006e014c17182e700f661ecadb98850cda404c7aa8305096e2822c42cf871eb612dc1828c0ab1072d9cc418d709d6f11d475b5883a18e11d47ba932f1d8d620692588769d6f4cbc75b50c7917e3da25b3c03b08aa431a598cb67166208045a4587f8d5e1ce2c3ec03502920c14068587b81ce131ac3cc2010659081e1828206aa0b11bc997d32f2a09204e0a983051026026ac28c577110f12dc0bf854509d604dc44288870ff6215cc288112b0ef4234a4858758b221202c39c7fb110a151ac38c46f08da36cac37cd89026e353273cc13b1cf13f5e0aa8fd6b0ab615478c5813831a604a872c6ab21c961b63a28a5cb0d30a34c345817851a1a44c0b586b825e04a40ae835ab0d31a44c1857cb8e6a5f2ac33c5530985575639697ca8e431c84aea572382ca5c8ac32cf6b05023c42c31c73930c31aa4302585fa91a025a5e5c085179518863108528b0bb0d0c083584992a207926efd8491bbe) (q (ReplayFast.packedGroup 6 0xf141e18b8c98e714cc8084c3fa1c63c3261ec36707020de46004c3981ca30fc61c8c73187967165e58d6682170c6c191810ab3875404a099344b383173497f59bfa68a504ca66507b805e41eacdec03b08a20164040599199b666361288f18901b05fc40654e3a9c6664261fc743187d65363ba994cb13b0dc4c4e58f384e663cabe4c0312f91489612b9224af6f19ecbdb57318cf65cc2b99c67b2e653f1633d8fc4ae93074cba456ab81225aaaa9ec2852a790fe61e183f8a09f11f482758438b9e66325a6c34516995e663489842a707066cbcc40eb81d64e0a055c4770155229e23c88a6a6f702449bd464988f219229e1c02d27854f1623193c4b3771bec2344c53817e04fc62959b9a3b65102cdbc4ad21d64e34bcd50eb8afe43aacdac2872f1966ce0ad926eb36349bccd7c1312cc166b636984b2b35700b42bf80fb286d66a63e49218a81b11aca0690dcb34f00aca0a9244b34b442c2b259a38ae63d62cd0c0510ea24bb6331865f054a1774976540388e2500ac08c47309d65f2489f87d50a726042942c473009615cc942599f8aea13ac444599d8b361252ccdc47b0112418441b800b2689666605b9473256d20369e0857b026603dc40657978cda5e5accbc5991eb15d9e2119766b32b1f5c4339754b327129c8975991a1c23d72cc7c487094e3b9284ac867212a2192939d63b08a249cc94852c7805e4b1acc6c1f53317178cc7659898d221ca4b839310b30f1214a059248b30b00ac9fe598381f6259aa24d243016e5122b30c02d0afe03ecb3059818d62176acbfc2950c6165f63859978b2f7125c31490b2b2f3160452d5977929a0ae2cbac65f129a477aa5cc5a5297165ce35886a9096565c60288914b2df113c1c653cf88fa4f3aa93c3f501fa549acb6c5232d6965ae261832106b565a6077812eb2cf0184060844701de1d0286bc44518b6435a1a1c1e7068607aacb2c7111ec13cb613d8f2cb2c70c6415c57a184f65e82ac1c1552b0544de89b94f6b2c309ec7a2595f830e4a82ba6d74d0451657632a83e50ebd656e00b801d00fd6566100876d1e7d655e00f801900fd6556139827b1e6d654ec7282bab2a30f5c1f181ecb29f29ac61fcc3f187231ccca74c3f8ee21de43b58c3e98e71e243ba8c72b29f1dc43b48c3a98e71e04639594d8ed21dcc61a42e985d20d04bb855c7ab8e41d2ad9c5772b65652e0a59352b293061c946905b27b1303ea428155181d1f4e025964510b61f4c90c52f9aa2e017c22484931192428c07792f928fd651e20281eeb28b19641229894a73f4aac0a7939f11020004ca1d1c5287d5e36b45845100b24fdcc8356798276547a942d78d090544fe0189285227e5f2294fd301253e59e2ca0c48b10d264fe490951cb27b051c881911eb277058c99254038ae6120ca019240a6231ca498859398b8a54bac9bd52f014618b4297593585664992c99c03b220a10b436999318b72176ac97c6670cc21d4434f592d8bfe0164b1d98e90932111ac95c09108d164a614b94eaacc312b4b30540d8cea4184a0650958ff6418484a5927a0c241fac92d41d08d1648e02c84492d2a01fac8dc7e310aa219cc8d592188aa56e2c8fc01300c6427c217591d88aa5572c8dd82b299564660b091e4b22f5b640d096d500ba5cbc8c759158bea19bc8ee5913820a258ac88c1912929643e346963ea4b3167492c590d811a5ad4450c8a128b9498e2c3867b2b86219c8e781bf24c5642e14b94d78e56535a8e0c27b2bca1f743ed8f9b211a49d422f91c0b2131664a5c54dba9b6124ac83d68b19d658eac82c8c90922154ca8b434386860422c81d1cb240d64063428494b1ff050c92258fd88de528ac7dc02b013563e60b095beb1ef014c05d45bf848216fc2f758f582fa4f629d7c0990fba1f6c7cd908d24c2185a950c47b096e4a84a7b4c418d924eba5a6c7b10dc50dee2eb968886df0dec1b78b4d167e0d9c5a04b4d86f20db45a640e581ca3104619877918d563ce13e8f4298831ddc3c68c4081cb1e243c38771186d038e07180e5016934b66c3813f1a5963c63b48a2ab1df605452e58ed8bfa170abe7c3232f9d4a4e0748117252563ae33b8f60b1d34e9cb4547f389da1fcac73c67520fe504c24558e5a1460f8c05a56ebb1ca5bac6a658e58296638e0a38da6b1c3153423458df8bae010411458dd8e52535ac0cc14301295ece13b809a837b00acc0c826f037916262c497b2b1b7128407580c6ac6b0114b1a58d993a6272416889c2a8ab00ccbf24439a8aa10e2bf3c4512fcd635e02f844882271fec089523588e248d2bd3c7352f4d63560b3956cb1a70c1450658d184a2426ac67c5fb28b96336132807aa9bb00b407d94dcb1972854505837114b563260ad9328b18f23bc476836511e1631645695610cfd630e2bf912ea92f0a34a4b58c18b0a144a22ec0fb08b962fea3180012fc962f6047945c8d4b1164ae144a989521a92c5dc5d7053162e601b967cb16f05b493758b581fa2592503ca0714220dc45154823904646da5ffc37d06d62ffac1dc45f0a216066238802b303260ec24181b9248962ce01581bc840f00d410358b1851605cac57d8af10ca58dab38c1332ce15a96b528098b15f418482e9094a7e34fc43ea583b805611c43ea87d90fae41844908867307562b607e896b12da0dc44c058ab88ae) (ReplayFast.packedGroup 6 0x4ec6d646b58efe267a19bc103074e0e8c31b833d063e0e9435a87b1020e557c18f863703ae1034abc86350922119c23185ff08a651942b1833730f6544428290208a0f0554a42932101b50f3619e83cd0a0e310a1e6c10307460e94aaf8f7f02060e8c1d2833d074e18dc18f82f50d6a0f3428146b583c61ed420f43cd82060e9c1d1863705ea0c7c19e83cd083e1ed428243cd82060e9c0f1850482070cf41e681032b6e141e12c810886a71e7448184d511e9040e8918102866f14ccc3d89b282070cf498c833706a6683c50d833d02060f3418f841703c6683c26a8a1486a70cdc19e8103079a0c7c20b81e32b4a10643b381d706a6142435f83770dda1c5446688c7117a20f418886d50796141c26a8b7b2c4a2e22283c103067a0f3418f841703ae26ea1e5c3cb22dd0d4e19e8103079a0c7c20b81e314b626fc19bd2ad148a0cf408183cd063e105c0f192ad147a569419e8103079a0c7c20c8767082e075cd0792ad0a0e0cdc5c38c1f079604441bb86ed06a6210446783110d6a1c5219bd5a50a0e0cf408183cd063e10643b3841703ae683c95686b716f21d9c28386b7066e22ec4398a130e2b0ddc38a4b7996f22e5c1e5811106ee1bb495d8714ab4b569408183cd067a0c7c20b81dd03c64ab4d0ec999343e26528fccf4323f23d72a85c9a113461da44cf43cd879a040c9569a1d083a078c0ee899521ea542ad0fc4d5133d687619e9157020d68562b8856d1da168362798528aecb078cbb24997899e265a1e6c33d34420f325b9cb73026e05046a04b7396e634a289ec57322795dee0fa86b2879b04c4bd283d9079a683c956833d0622448cbbd86ab0a0a6834093947b002e027c82489b31eb2054c6d25a0d82625decadb9a0b1a5914160989a150a0963ae0a98e12aeb73d0c0ac81451a5526fe26a8a66936763ac29d89bf0a6e26cab0acf611eb215e47aa453b8a7214ec5285119867a68827ccc0632eb52dbe5b58b6d8efa1da45b64103867a04245b7833d06221aac06386d50d963e6488c95b702064ab403c807700e6041c1fe961520be0b941078249341a009c48dc91b123e132c48e511996de07740b7874b2b6d2dbe19e81072b6e683c95681d703ba4d8c0954103b41e0cf40989a1f16de6874adb83110206688cb7586d507fa615c88c5a1d826268725b7c131343a2dbc0f181312ef634b2d11c33d2ef668860f18106a233049c97a95b69cf307cc1144d2da23234b40aa8e789a5b44646965a1fa55a56dc1108828b43b4a54adb5a1b8b1654ea3d8c7b121e968666c481551fa93e66adb92ad12b61b547cc58eb94ba291c29f89b4b0df3d74c758f5496df2dbcc378d3696df2dbc73d8b73829a392a5b7c141026a3b7a5b5cb6b16de1dc45b951fba3f62462d0bc531215a13c429543cd87b65e92081c3cd03ae42ec0f98102af5705e4bd5816ea233054c09e9118ac2b0cf4084905f03e65852d0ac5090a0e28f2d09c66d20554ebe1418711275d684602e80b4b41f0cf41ea83110d4e0d6a281c5051332140c4ca4505934229142828a5ab41b10f42624103867a0c4408186d52c2908de11d8236af3700b4256979ab41700f404f5a0991961f22d03c4eb227d681609996e182fa42f4b705a03889e55242918490b37300accdc5a01830a15c427292a0b3ff06142b896670fce472cade465b88c6159c705865b07ca16643af59fd8c0611a29c5d6d52716463aca1d943110167ee2cc8698b3f300cc48351e789d2479cb8659f78b021c2cb8645418e161502310d41d0c4254bab3dc18526aa59ecad94ced99da4ddacfad4031eb150aea159678a9b7017ca6d946aa3d306148f459f3a0c64d12947c47729ee668425a8463251d67c6bfa87c8a0af17ec05b82b328b243c48c7866320ae18ba976c05108ee4bb2362c6e1213a1b1431759ef830a4f3acf6d3d929ee14e42414237846e009acf5c6fb0eb967a6342848eb3cf497c5e186b30dae08b2a90c08f210d5006a908512a793161ca00940ea76f232405a805b098d48f61a2923c8d771aec9e493b7117501a60178068b3cb3c64bb5cfb504a233d2443c473110d5cd675181851b9d22162bb84eb02fe11ccb9a929f110a001cbb550d18d4e43428ffd1ff0a1d603e2dd81f8ab6330441b28c3496471ac435684fe961f11ccad847b38f6616aa2e0c1f90d621ab42e0980e960b2c8c58284cb161d530ea3782fe9c8b06140be8ea091b3530c36e48b19c8a37623a3c63d0d01110e4af8027088603c426346818e8e1a0445888d8a6bf4f7c9af480b82724d740be80030392202c99958af88e262bacf1d3df0c4611a230ec61d08d165760ca819b2e6d5da62cd819927c2463c24a976932ba1312cf0c6630cbe09142f757878fae5e1acefc45520c967760159270b3b70f6420c505ba612416ca7859d9ac8a4c0e9819490b3af0c147b059b7817e13a401699b6b3ab51043ec8e19124203dc0a384ad2785674e2bb98a2b3a3052cb3059cf9196118c9834929805a24a443d59cd830a56cace5c593091d672605f813d01a5671e07c965cb2bb1abc27a995d0ac55da62b0856509ee6572a61d4c30d014aeea608352a1c710f42f883232271300632e90a087130cec192438387ca4aea1bac37506da0e141c18b5086eb0dd459f838918010dd61ba837316952fe61c2837517f12e3607b9768878b))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c20c43cbb1ea0f2cb2e5713a2865c4ad2ec65f048a198aa77c5d70c611a8601994ee8b9716fc0134241864a615c1248241044917262e486a10b95696e18f81ae919f0cdc4678d72a3f347e4a7182791ac90cde4678336b4b300ec2165a57a4025482d2ac2930c6d694e246842ea2cb17d48b25a51852661dad27c4f10dee14bac2fc47130bd693623685790cfa121ab03c5a32c0d574636495d0b497296c52c878114495236a46931ca7ef58ec25784b12d16016422884f127ee1acad24c6510f75691e33d827b27f9691684e96570865690e2069258b483025cd1fc7d710ce2cd2005d0610bea20dc005907e848f17c48768247214527663a289d8ae2b4804b8a5685ad0a5b42d1ec7350e5a1a62d1dc27b124d5686ad080a898d70acc17e4c3798d631b43c08c36b4731a1ca30413b82763982d1bc5e32eb168d690087f8b4670c7418c81aeb4630ee45e38f42919b1cd44665a2fa7be421a8cec4ed233968b619c8341045568ae128802f2e49469637b91a4b4530c7c18c826aaa9b1564aa65a2787b206bad12d77f031a007405d5a238bf61a14362561789da585ab1bc4710152504cb1b5281903251b49409a2180260b9c851543b805e50ead0fc4f90251590e2b684e52c854be622792f8b43b615c17f5649894e5922451c27b20e222644519061238a41fc000955ab42b15b4abf59238076648ad07d41d2595670638a8d40b30f1084a97596d89ee1d3c2b15955a9e2061c27580bf0227044c3f1593989ea11a25add93116ae2d6c3b98b52b26364c45b8877b16c564c63ba878b16c9649e344920cb16363940d55873895e6702c2dc0630bd21122c12c6850cc55e8625a9406af373b9424057978d9e5cf624d84b2ae4b011489287e120fd426eb92909aacab19ec9ff55e38afe241aae3c0e1020d56de0a9951eab4b4854242556f808a623aab6c40b0f71557e291851d0a4e2002a74c5fb0d0e5ba2a69d0b1316249baa60c281230551962589654a6bf5a242db9906a6bb06ac1f38665266b198c2de85eea0af1a4c84282b328d6415a993c66909154c8686c844c81830304c2d53198d06466a97cd90525f14bbe4c3899d05b22642837c3c720de0c1a371c3450dc545ce1ed91de860f1b041be8306846f00ec11b9172a57713dc2af516f876643f2365c6cb25dd20ce08c8832a2571b2c19f831281e303c4a695119893253a211dc23b042d43e699385d7257e507429396629def129cc9c4ed5a1625cf49374e4b82da55b261fc453091d22262ba8888983f105492c4b97817e4d725c9c28129552e2627494b6970f1774bcb4b7bb0321f6470c8b79817e5e6a522c0f7060a25aa51fc04512292876272929e943744ac0544a138e8a61ca462c8c5230527e615d918e9057460c82c90708f870a9c4fc46ef854e11f4ae3400588de226442f88a310564184153904f20fe02b416e95e10792001429e87c30dde55ba507c051324d26fe1828b9293631e047b04841889e42ca3e3d329237e1154cb6479d8c5242c2298c0fb0a09128601893fe879b283c1b28a1c874b059c93743538b163d42111c3cf01ba1f1a109c5d326bd04462ab91de8207296452d876914b901de2f0911900ee040c1d283a7067a4fcc1fd90e92c06088c088821300e61282109c5310446580c212807e822301dc19e93f321d2088cb01810302222104212805700fd04460818077137e44649f9833d21d2084c11183532c060fec0eb83a507220e9c1e684a102226872250d18b00fd0446039879d1362290c51e8a130222009c2678e99094228ea3ceca1b14b21e7450a89b50996044452384a11d31286e26484d5149a009cc6d84a1894251ec8244353ac06008400d807f084a0d4a50bced5342a3b4a4f2c61b326126ee18f8264936f04ec0a38e4293270a047c748cdb08257ca45ec76b16e10bb61eb82ed083d20f66b68f4904e63c5203bc5e102060e8c03b8c43067a22f43bfc03911990f2e83087ec80ef0cf40838103074a0e9c0f183cd00ed0cde61f82751aa901de0818409066e0f2c41e80771ada0a443bf4077820601dc1d189e2866f20f419b810327e6078c1d283a7079a3e023bfcf4904ea3c52283c0310a0d1c56c128ec8879744641e546ed87b20f5cc7b43cb937e040c1d189bb02060e941d383cd137e01dc41e833702060e941d38a31132628dc1e581d70dda183c50d8a5e8ddb20f419b81471ded0f2e1c883630796183c7c043cb94be285c4db877f0d6e1bb41e594c10e2926fe3658103067a26fa03bc103067a01dc36589bf93ca1b8a282c471330d01de03b9119137e20f47a4833d0a09286e26a8a3e937f040c1d283a7079901de19e810902064fcc1fd83a300f201dc4df8e792f4926fe08183a327e6578c0f1883d066e0e941d389bb079a65544df49e5881a041a4dfcda904ea357a4ddc9e9136727b426a89e488cf119c01348d58ed2235247ac4f309de031a41ed1191079233ebd08c3e907b178408183a5074e14c462183a3007220f4466c2591cf120f6081884127e50cde19e8103066e20f445ec841020d140e87c85031a6e053c72545038a0643e2420c3fb20bd20f619b8103266a0fecbd24337867a0cdc282c1030812041a281c139028635321e6c5050a050cde2f083cd02060e8c19b8c4303e600e4114433782060e9c1d183370f6317ec31a46bf827e) (q (ReplayFast.packedGroup 6 0x139e7638f1909ce3d3235dc305095a6c12273c46b281e21bc413886910c2219c3e691cf0b0e181c0a584ad01f243ac06a93c909c2162427383050d756c1e7638f1928763312d82c0f901a9671e01a99c6a3e70fbc8f95083a10611a2d81c69d0c6d4fee04593fab60311c48a25aff8afe55fad79c68735e56bf601d825f35ed60c61429830b5f75224b395af9a77e159ad7bc289257e175c257941d0c6a1c749435af58cd26bb2d79c28d0e3e5182d78c46b2bc56bbe2b98906b5db11ac04b89070faa15a4ce75aeb8cee6baa625c9a118962632d75c5852d9910ee0bd82a508756ba637b84feb5cf13bc2789ae5a74e4b2ad71c42f13c618a45195ae187ce6b7e2ad9ab8b5bb09ec75d5adb91726062d6cd45126716b5e14c8630a2fb34948be5ad58b7e199a581cb0325a96b4e152866928c54cee0b180c52675657e275995eb5a3219cbcad1cf2f2963362fd98ccb59f1c3c2c295af29e5633634199a0a7d7548427784f1274e4faa071d3cd27aa014c01b9193016e023405098cf03560c7407198ccb59b464ca90811b26516b2e381835eb59348b4047842f085a1744d1a5ac790f6386406a5ac58e5a4672d61d58d24856b0614594eab21b115cc865abf88ae5ad2d49c3db0f2e517ac60d38726c9621e27784af2a89511e2769446aee7054c92255878bae18da6a1d4431a85482e02592151149207e0ac920a849b1c4430a91952b0d03760228471005e5644282848528c60934129886520c202a406e881eac8705ec0d0928d1c8558de0fa822ca95b473cc6053b982be14ba943c229044e07d436b86b2a4fb1b5cd49423d847a43c28d4c5690d221ca42e685d3240214a425793a7235215cc7c351a9b10e10443a786e70f6d036670c80d8a34f49f48824f178da646a2710d8532b2e5a24d2c969521b266f2615c4e9116d309eabf845929591a963858677184e129c352861508b6117c2438e210a151a9644f8f9b211a21b4352850a984f19dca9785c52ee6469a09bc3f3026e2d4a612cc2b184e133c61243338ede1dd453340db81b6379c9dc93291e2e04c40c0c4ad2c85036e2c180512d4658dc433886510d221bc0c091cf0f9a41844298861104e03e40a584ad0a26419ca5384e1039e08d4199906f01ab036c00180d48653014423b928700064d0a12ac32904a96af614f8ac4b5770c7cc2d8764b573477ccdd8760a44f108c2729226b56f06ac9b252a1830e15d4950516dad1269bcd2c4b17962e04d48b64b17962e390ad24da490f812e1e02f946b054a2e1c226591f889e111cc8f8444903f0f3c40f5ab582764f0ad59d98d1f751b061be86c0b563023c15e5aaf881a1f02491c12902751e4e015892331f51b7635b83330dba1e4c3a45aad84721982745d0291f6a19bc81547c5863a3a2a389c67d2a711b0636083070f8a1c4abdbc161312526ee1a09a67043226ea889c3b522255bceb798d74a0376ab47d697b720356ab6b989aabae663f02d54cf47054e37d2d53d5c102e56a9618e832304d56a8e26280ef0ac50fde19783c306d60fda5c6c02d1719204e01a88129037118c40d560782d6581a60fc68b183d57de14695f6ac2f1654b0b5aa180b2111a5fcc38117f166de09f99b6af8f11ccbe35a9d8ece6a72bf7c0312fdd4de6a839378a44b01749125a5988aa6962d30c7a334c1553624f954caf030f6cbc05a9f811a233a055c02b0155668623b99a0902709f440957b980625ee2c00c31d300166d614799b4b2f765ec8585a9d88fe40426edc14b1bb51fce2ca87f2ad1b00b4b46532b80664caa321c1b30c855fbe14197ee908b00bc4224e8182663a02d4dc1871c856a6624685b0b52f0f5419c839108316a561ce910ab5270cec189583587ae60d2d48c3d705710afe1f382bea16f0c6c85b4307864e0c1ad47c5c706820bb43335a8d8e425a0ad45c67b0fbd6a2633a93fcb0574184429982a9c0700ac7015a878dae0c52d42c3651ec16a0e43489212b3d425684a95c2b50300341025a7f849603d403d5a7d8cea410ad3dc167013d1ff698487fd248169e604799fd89ee67f210fc2791e8d083e107821f004d69de02c80550989453e18e914ea7674ecc26e4b59807613d488299ad08592d465ac836506fa2d42cf9cf19050209fc6c449278502249ac3fc09109e6421ac12c6ab30fd4aee95d819522715e56274813f21d558962fd9824a69f1a3c8ec4cdf88e601440c280a9269e337a443c577110d58063478fd2ab0b0c6c1889584a54f4cf42614edb89d24a9a6c3cedb0292361aad4da5d21e2197a9ebcf6104ee3d4284cc31f0bde253247bda2f085d2306866909f045522ee2f785f10b7a1d6c3314875ad6a42cc25385c52f2a1442377c66f04f61bbc1538001213121cecf9911e8d7b11ac26e95a909051a8e8a196008c1f149c94d45c786820bd447b41ff83fe183c35e9625118222ec43a88730b8e1a8c9eb5a7587d219a416c98d8800b19bc00297dc9db73b6c6c381571a912e565ca84d709b62f8a769ced30afe3b426c3da75028e052c6c35a759db63512ba2c09100aa5d12d39c3d907ae463a1fbc78305b20fdac33c0ef30cd69c6b5a9a6fb2e633aad36c527219d69ae1ce8832b4d30d041778418b4cf0d041778416b4cb0ce41d18416969b1b1c5a65a6389da14b23efc7df01314d969b280bab4c315348b95a5f8672) (ReplayFast.packedGroup 6 0x41d693d919a97af0a745eb443b80a24184429907508764f62b8bc00d1ae159d613d9a8aaa471cd4d1c4c8f88ae6b220f8ce350fa6323a006c1f1272e00328c3d9110b2e0644a3d80eb33491af6c88945d0b2e06440758e0a8b6b13942b695af2af50e2e01691e883e3024c21a838b336600320c0c5b503e100360c086bd0e9606cc0498435001906060c08f4c9bdb456c76346bdacea3b1a0c0d5230cf611ac2429675030237b44378827086a3b1c049834f2bbe1af473d4dedaa4619ecb3a8ec708d61214437882710ce1fec30382c503024f046f695df230e3d64099847f01f21634b3881cf02f6571c2ca91ad0d36295a8c3cec70cf6461aa91d5232e2e0284753575782da4ca2a91d6751d8e0604b8b80a12bbe3d7423580f90b1a548cbab5717886a59d4049800ca30f03e42c691b9230e5d5ab3ad15b0301437e33e9198918f627486f88c6accb218427055778c6218d4395869ca8af0b14a05418183023dfa44bcdfb1f224fe47c345df82ae59820f8c1f1112e177a104c03502ae09c41829a8104e20c14104543b82ce624a0c0d4572876024c21a838b2aee4ca40988dcd262a06047505577a8ae49bc098966119211b5636a952ea8af11acd6894a2a87750ec730543d86320c32a1dd7952ce9504ed688484a8170e94b3753f58bf667f431a846907661cc427a977b04594fae01b967d27a705cc04f51f19c56045467a4b0380a22c0a875d8cf19f93956d158cc49ca71c44bfb91dc9b6b13dc2344cb58afe3302652c41d2b8e287a435c8cb20ce529c2d882a50bba1fde34594568d7b1634bb14591894e54ba1c5c34f1ae23b1c7bf859103f612b41c5459181423e3a1c5c58d08d6120c43391cf270a21a4430814b01f24f2c3fb832d09c10d3e0068d7081b716442bd8db4801b036c763834f194a00341c58b332d4650ec43388650f9a4184c7a93d902f61af49e68e5e8d7b326c0b19b090e8243ac7ac438b96665a8c432886920c22484c7a8e5302c6567c9948cb4801b00343038ca508d63b1c2c6848310ca217435e838b1c665f1c9e68dcc8d7b3b1c78c943b194a163423f8cfd08ae12dcb5a84a701f21af2006cca51d8e395478c8b3320663b1c599858d007e11ac23f99291eb247c467e94a11f7609c401a80f92ec60c14403880523961f34408906110d661f4833848b001a0b3c10251f180ce00bc07e84572862391408281632ebd39566528ec71e3239548198e3927d20e2c6814e55807e329476399291caa38cc70a84b7110e37340b184f3326e12c4b168149060a0c545a24e5588fe50f407193ea994b3b1c2768e55007e3294d6096a310ca418442998f527b253dc0bd84b50ace442cb8c8e609cab11fc6528dfb022a6432652c08d319e3b523c7c5fb25950d3e06d8ec7069e1e3c78c943b2d46219483098f5194a4f347304ca5807e4eec648478f8f1e3b1c78c8ca50b1a55dc433886f037e1f344139b0f01f200d413a90712ec61714a9784a72cba4f34994816d1cf53296763878f1e3250ec23f8e55197232946464e558b1a55dc437882710ce1f340df827520e25f742e287072a5e129c01a80f92cba1af425a84b72ec6322465d816d1922330c27981a127ea6be4b8b478f9d8e1e3c72a943b23e24f4c9e68e62a7a74f4cb5151f196665a8c680886710ca13b43e6906131ea4f64650817b02c66c240948cdd21d702f407c987c9cab5a8c01f886520c263d49dd8e548f1f3b1c303878f287633241c58e3a9bdb181c1628ed48f1f11ac7638ded0b1a120c434892123e232dc1c5c1151da90d3e7c780db21d63b1c23f834f07161e3ca50993b1e32115c64e96b5006a03e425383ca8f1f01442c698e71e990e2e7638f19005e4ccca059ac2869f3b1ca09834f294234121a7cf19007e64a47e18fdd0b1a2ccc13883ef206a13b407c830502925c6c40388050f9a1e3c830987d071663d49ec80bd069e5a74754541380ce4f56763847f020a03f4c5553d3a82663d2875d3d31e326c2c71c847f27aa045487553d5a1620a6c0b69329198d4f4e78c90b1051e6c2cb328dfb279a4f4c9ea5665851e09bc23f8d0508ae335401f867535c5571e8f98f5107e63d0a9e9c037011a4f4c02991d50576462418d823f2b8e01ea9ead19323aa4f54b3259bf811a5172c57c7cb0f9a0352a06c5910af640f279fc5910af63cfa273cb331b5d036e27380db1ae1498e05e8dda8d4b03ac09740db9d8e6c1c7bf8f8f34fe036cc5786a51e9a541c9379b0d1eb51a96028858708d6503433d9263296609d4cdf88650d4a41849ec817b1f263e447ad8f8702c213e43a89a1f01d6159ac57cec7315e398206dd8af01b63932d3fcf8f1d8e3dfcd838f1934fe6c44d898e0d2a0e49bc70a9b0d82626c32d89c11526525c749575b1188d6498c7ad8161265169fed3f9b0f9bf604547a65a7f84ea161c23594b310de209c43691330cf637ec7308139006e014c8ea9193054a05ec16d9a7f03916c3618287f6840f00341035b0ba8763b1ad84c16124dd1fde2c384ad01f244bc3fb80d4b60b041407c897c904743741538822aeaf0fbcbab50eb994a3422273c4e721d652846b853ef802e4fba875c4e7258243ac7635ac38b1a08bca07848aa87b0a3cd61540fb0561f22926d52109c6023cd17933f29f6140c92644e789ce3dfa875d0eb287631ea875d43d18f1))) (q (ReplayFast.packedGroup 6 0x3b1c89796fd11a638bc0ac8e16a25f02648e2902b2ef244baa04d409029e05347ec540981324714a04902aa95b245c00685d72e2e0a4c3bf94ad288638baa56c053259f654c85151e5a59e5c5a6efc6692a71245e006971708d6245c6ef97c123ca5c5ca2198eaa3cb00342eb891708d65c5c6ef97c11fb61c1c2fd92bf094e4794a77826f01324714c618e2aa3cb5c5c23586690d0622943ef8867351652b49eb4fdb8bf65c5c235862f0c6a19a413791449bbf17ec95f84a70bae3b1c7ed8ddf29ce1c1c8f28e2a9fb717ec95f85d70072548424d8fdaa9cf18bc31a866904de1f7a7edc14709664a74367826f0c5e19a43ef4917801a4bcc2fd82930bae3f6c95f965700724a7423f84350966126c24c9ae729ce245ad75c5a72022596248bc917210d6b9e14998df0046421ad71c4b309365482d6bc1b3338605348f9841d1eb223c4c675ad182a61f7ad61c2771ebd6a7e4e882d314496a2e13b8f56b5035f0471e5a558e6a6952cf3c4b534fd607e2798041050a0594c0f87410256174401280c506ae679ad3fc4ed01224d644509544b3db13cc0b284690c0246c4d1a80c5094a4e4c09459898bf66622cd2c2933071662639a82930bae18d2c9bc2931fb5345668a93f91add1e3e341878ea83348b402084332eb25062aaac6832aa94bb63ab92ecb2371c3c7ae591189a628d2bfcc56d2ff15e0e2749782b21b05741ab812ab1eb12bc95f58e7b5fa4882a81c0172a0536d62ff8db4b15708b4d528388b13b003469fc47f1a7d5d7e39485a3082a1ef43a9803b2aaa4952b2cd4e7215e596452c55238b8a548aaaac7290f1e168c2e985cd084a555289bd1ad288e05ec25a913727b15abeb5f918782be461aaa7c46b0fc6215443399ecaa7f09dc3ef5523894e53eaa0fc7d72471505634895f7283a23329ffc7290b464f26b83941f0c651ede25793a70e9a1edc3de84130dcd4a1688f8ec6a4cb168cbe551e5829e4f227edc6832a7d37ae2fd98dd2dd23d824c9d6850a5d044e08993d8915b02f4c88484d89e64ce42908017086520762d38a56801b0034b8b423582b23c52006cf19046a0034d7d8f7e801b00cc0068f7f103a0aa46628f87109a0254c0c81311bf64794730484d8066505240ec2a9250a33121e7c0970fae4ffc6f5991b0cd24084d76902a85530b14d874235aebe00cc426823504fa0aa4a0183ce855309bc00682a9250a0f3e7c396bf30a90aa640e82a9079d2076a9180ed1c290f3e7ed8e152d7e38ca154c46b0ae6120c43387d7012a04c466299890a66045401d8e3b1c2a38f4d2284090e6a55acb574235909a181c019800d058a11ac04b890727fa1f543eb906110a6264cc8d94a720ce4f6411a83cf0b1619fc456881d0551264e019846b27fa19a4483884d001a10d4a108992a4af38f43388e3a932715a42b9858b1326045467e8d07033244c4a0296b32a9d264e7198e3d2352683ca02484d93260034a108993006611ac04b890727fa1f54334906110a662749ec94f7305614e44268d0535da33f2426c03308d6241c04b87d520c24f6442994f70a72529c2ee817b20ce0a949fe982b00a21f6470c86690ad262acd768665206619dc81b926524ae2132c55c46b207e40d433b939b09a213b4821960730763f72c4ec03308d6241c66281151c724cac2b98896b0eb13ccb03583b860a054c06a57c382765b32bc2c0bf16055de671d902b262a15b481a56e38bf66b5ab2ad4431f7100360068f4caac358b45175313860a5de2978c7170f710036b8b8f1904e600cc006867527fd0036b8b8f19263a1f5c433827325e200cc006846b1a0a4c4c81593ff1bd655844839731206a410c2b4858d0e5213b4763852d262a057c71d8ea900a250aa989c27300666bc294cc711307620ba8eec4b714953f1636b84b2996b06fc8e7871123ba055cc1d434fa5325b8a006c00d069e32d40478f19006643ac7e28fc10bf6633c2348fbb09e213bc6f593a704de09f4c1c8f429f8b00cc235828127fe37ac4838fc51f761634bc28ec6a1d7510c7da4cb5869e5954706434f801a0d3c2358f1900664c7413987d710ce32d487593ff1bd65584d2389070cd216347639315206640dc2fd9ae72a4143ae98e87d710ce09cc9788033011e11ac6f59561348e241c2c68ec721d65f0c67f4cb59e3209cc978803308d632d46f589070afe16347639315204132d62358cb5120d0d3e006965508d610d41a78f1900664c7413987d710ce37acab09a471c6638f471c8729233941ee0189a46869f11ac1a7803304e6578c7154deb88d66bba1a7d4431bd50036b2a800d1aca10d41a7800d1a423c6483d8da7262636bc8989315096a61d46405313801a41ec6d3808f086a14cc25b857330ea320401d805323424c4c0cb93930202291c03d85a303b642bc6dd9ab9144629343ba8a50a0f70034235857f09062194434885d124241ec6409315234236bc0bd93e6b0eb11ac83d929929055fde33b9874af8f050cd75579588d600acd235655a6325c5c78c805108d65954bca8fc1280617ec7dd933d285639c2bcac46b263a1f543eb906110ce4f640bd94031f0e46b4ab08f92acab3c6401982812caa500c9ff9af51f75595678c828100665952bbdd05b1ce15d7e9678ec6894319ec13d84a092636a7c14e8930a633466c7bf527b8bf64c628cdd4432e2d) (q (ReplayFast.packedGroup 6 0x4a6c95f517782ea47ea778c6f30f2a1cea707c8e711fe0b644784ddf8f2a517a104c7cd1022082269fd9770cc1323e27d8c6b915a54bc4a6d5430c5d248e89682b90aca0c8489c48ad81224ea423447e1a63e4a32389d9911e851af67aa95c71de23b42127c24f2a5d128637b873a887300347ba42f9811e014c8ea9193006e4ca415a811b02e64c540c982d58b82009c25180c68303060465f42a98bae4afc127d7970c5d07c6c8187ce837b1d442cc8562837309c47894181b31a3eb2064d98d1b0102cecb9952e81570c7c878894c8023010495f85fb253a6b8a006d3192e2e377c008800d0156491409d84352e2e377c0de8ec701221af4a018f86801b004498c97171bbe0034025846b25b23b1c0c080c90cee19b48218e3b0b4602cca158ea88303377c025800d2e2e4b6476380c90cd25084303826f178237ec2048c6a80235c5c6ef800d2f2a3d32006c1810fc211ac6ef9717002202ac922802b0e26120c0dc8ec70262460c052800d03e22f0409d956909e6062cc2b88ac83e31f842358ddf2e2e004405587132306121416a8fc08303466c3f08f80802300446ef97170fc24dc476380c903020be40a9813b1eba13ccb03903f0ce241020c0d19b20510046008919b1bbe0aa4b8b800d08fe10d469f93711d8e0604b0d813b049e248c35e81f105666892127c0411f6e323c7074181a6e23b1c015846b2a3e3f048148e390ad24fe40598181206503269058dde80235c5c6ef82a9001a11fc21a8011094203220c0d8111d4d03269108f5c802310d431c919b001a0104154847f05f2004433490eb2052323c71c4011ae2e377c015804b010e00340fd846b0846563c2428439049e2194434892100d603240c08010a1d717ec14994ee9faf169c0f442f985f2377a70bd617230d377e1548cc4922f175cd2a47e18552627216ac2d5059648243f0906681575c5c025800d03f611ac3ea87d90fae4184490886720ce45dc24282cf01551c4eb8b9183001a07ec2358334894309dca1042f9b34e5c5a154c2a92e2e0be40a98f5a85f30034250825f050a0be402887130552051cb8b47139d8e5ab4d6983cf84be458217cc00d09420a14154825f0e26181c033971708fe10d40aa813b028e47c404884f3303e3b1c916960703225ab4cf6869685530aa417c87130c0e5c5c2358bc101321f5c4338031280659ccbf696cb079e3e1c7c991371f210be6154805105f2003448b84a085f33b1c15482f90e26181cb8b8bc12d490be676382a9001a1284142805104be1c4cb8b846b0062447c9a093430faa1f5c0bd8e6120c2219cc0f90672fee3dfc1528f932b8619a417c42a98552128248bc25f050a5ab4d699160894312847a6443b88c610ea250c71309425c5a456d717001a38e409d8153028e500c7ae8ec71c2e40ca389c7131f1d22960ac8f428e27003423f8435114a639c45287130c725c5c006847f0bae22b448b8153028e04ec7a18ec724ca1a74d2a4917801a4afc2eb97172a7219a4338941d25963d42456d7170062003495f85d70e2618e4235847f351209bca0e92fa914b2294b8b81551efd229638980672e2e22940189539012a1f54c15944323e1229638997172a7219d48754713915a5c5c38981151bbe003412f88a5122e38fca018153028e04ec81c8f5d1d8e385e0c8981e922f229400697170e26377c456825f122e3b1c0a9813b1eba024427997d3233e458248bd717028e22b2452c8ad0e26377cb8b88a502aa40ba452d7170e26377c45681471d8e00347eb825f22c20a9414296ad0cd22294432906120ce245a456c713022a377c70b8e3f00a25c5c2358031012a1f543ec87d710a6386443391e5205e500cb51942b2a3e50a481c8ec7115a3ab28f2c7131bbe0454b398e3e9c2f1c4c6ef81152e2e11ac6fe80312a3e54e404a85690cd21f543eb99cf2a9e3e226efcddf001a097c14485d723221dfc97a80392e2e051c763930500f6417cb40813a9bbf0034144825f2e2e479476393051bbe5ab2491cf8102aa5c5a389c7131f1d245e0a381551d8e5f047164713922e3e4400685d72e2e248c70b878f0e263d0c7a881532e2e11ac2c5951e8e2700342eb878f00a25c5c3899ad71d8e054c7b0867d114a2194830885327b253dc0bd84b5243667d2389d71708d61c4c13b94008e275c5c3898f609c2f248c70b54018fbe44be33e8f929c2f003495f84211c2e5c5c7eec1552de1385e2fd800d257e175cb8b846b29ce1b3c39d8683319a53bc13780990fae553c7c349238bf600342eb803905266694a77929d0cd22294432906127b205ec00692bf2e2e12cc24d849d1c2e04c44914e17aa725c5a48bd12f001a5c5c48b85d7257e385c7ed81531fb944be235800d2e2e245c2eb92bf1c2e3f6c7e192bf0bae6b0c3ef86690cfa507496590429fb763d491685d734a1385eb8b800d08d617ec3c799a51c2e3f6c8978f511e86162cadb512fae2e44bc942c1531c2944be006912f2e2e11aca9f8e14a25f19f4d404fdb8bf65484469851b0276539a70bc78f08fe3b1c20e95c711e2633c2d7989a922f5c5c48b9655001a4afc25385d72e2e11ac70b8f43225e3b1cbe08e091fb605642bf8707280144be7a1858d029a547a70bc5fb001a5c5c14994ef0cd2229443387d7250a5f04a218e08922f003495f84a72e2e245ca569ac32812) (ReplayFast.packedGroup 6 0x4924054823104a6088cc6240c981c6032465780c91e2a0324a218d173356344a68bc4390192510c6ad8d172b5a355cb348869331a4aca68bc0c9288617ec6b0933d336e349a064cf7f2886032249dca570efa29622aec55d089903b63ed91cb20d103266b68d17047a03b449d95ad2cd221a449080c92291345e2bf80ed127608f46e98d172a8235ba68bc08f01c617ec23480c904ce345a6e9c08f0bf61a1c1598663242236bc2ad84689a8b12d42a14d17919227442a785a8962f194c226493b847a1616cd58d2085f31c3c2da423d81c631ea076c0ed08723d92076c2f92b9a03b411e857f011e10e42fd8fa31fea4c74d17933f0fb61f5c742908d10ce5c3438393270c5d08f6ae682f901da10e42b6846d127503b66a282b308722c5c2c28687011e17ec23480ed047a138c68b4d45806611b42b6890704de03b268bc62f04de1c1cac14b179fea49ec80045e5b47e4c7217cc4391eca038c21c944318fa3464cd58d8e836b09cc74840e3836a22fc21c8f63036a22fc21c8f11036a04542f280e305f1255ec5880b48bcb179445f81b48bcb06d468b85e5011e10e44ab98cf1fda10e408a8ec71b26023c0198b17263a1f6c8468587011e633c9264b17b19e3b1c7cf8b17007668bc2c3921b08664714cc94957887206d468b8ec71b26255c98e87d710ce54047fa49579b2600cc08a8fa12e8615ec4ab89069a2f06d405b8115011e17ec234954f295917962fd933d0bca06d42fd91972856045421c85fb1f46364c7f68ff504e6161c0a784e5007622b444d94aa9277586ccfc45e5836a234c76341b5836a24cc04680370bca114447b45e58bf6023423494a100b258ec228849b2caa111a0dad229127606d4499917730fe17946a28dd31c863764b1d968b0066050425385c501b124ee0da91771266344c228922927ee204c68b9087060a24ea6a2c5e5126645dc9148147255106d64999177036a633c22888f2836b1794499917730fe06a46a2922925520164b1d845127ee12bc2239087209224940da890ea55361fc9fb9339210d35169548d45126645dcc3f85e5245204ecc67987f267311440b78918a55335148bb987f0bca390c77e9341340d3516499917730fe1794721845124524fdc0b78d45210e04f448c44dd81f21372939c0230b8145de8bb922992660164b1d968b08a21734223985b1e2e6bcc948907324a545de91485e5126617ecb458451232e45dcd175229926601649395197915a5a2a84ac5831e6303e45cb4afdab8e26424d9c3ef2e21265e2388f9f212a39a24abd61b1ad117962f28fcf298624ca251c4a309fe127c7cc493388723da23acceab0eb205047b048b3832a4aa23acceab217a40da307c2711ac917968cb85e508a20164b1d916b27ee111cc2d987f095e421c45995e32d7e63a438e85fb05325184328870512ae0d6457e95ea8bcb465c21c85e51ec635a401d860f0eb25afc788803320023fd470f8fa30ae609cc33e985e8eb300ec3078d6910261d6478c492f80621ede13b97e48eb363cc3ac98cf0b2e0a64499892f0b16675a3acc03331e6025c3eb886720023fd4d268fa28c1f1e3c34195550b461ca42e987b7085917968cb84391fc61a1c2fd96e9102600ec6c985e5319e165c47d88ff11da5d7cd2289030f0e675c79845e59c3a3c6401d86872ebe69142fd96e900665a8c4d984b1095e58b43ac862f0e3a146c3078521120e1acc2f2813b132e267a2f2c18b2d324ce400e80252452170c2f283248eb31a1c01d8425274e495418f82b10eb243c433249b3806653ec2e985cd2402241c2b485290c5a26cab51c27d1ea5465ea619196acab616caf1d0d9337a099418e84c29dcb15b42728ee52af5530eb45963b08a2016422385cd2953108478b5197a32e10e47b1519788723d9421c94c32bc63c446b4933f006659548cb94a9263959567028e6935b659caaf1d4c32b9a10e478884391c3a00ccaf184392c3709cc7a255cd887235a2ae1c4512522494cc2d9072a98710e4a6188b31ec5530e21c88b329863d92ad9c1771a5a238a255c5fb08d268bc25554c3887222cca218d689c3b11b42388e1c87ff0ac43a983ff2985563e43391cf2ff1562627281572f35553e05b9473011e234c98a8053234200ec0c982d502d623d4013980f29f64adc82f9465328d52b62fd808f08d2234c98a8053234200ec0c982d511ea009cc0794fb0a363f3ca56553f8d5e031aa9cd6bb2e1125364a881ec895713d44a68432895312ac254551f9ee23a447b94813862a1b5c2e994fa81b30c14350881301b21f62a68c2a529a21592a56c2990c69516614996c6a8771bdc87e542b89e65482950c4eb254150a61f98e80a84305bc4715409828a34c25abc78716ad500e2639588a8030c5436b872f0a5d038e7e780e2a7d7472cad953db883a26b29a0c18535354c6601895cca53b014494e53058f1e173e2e785d534ad479e0a191e6a6076a9473351e38336478a96ad9fd21050be6d6693eb006e50ec17c9520a53b5f5c96a528d80664d0a90dd819287e390a905cb331da147ee9819240a3e300347a3423d8d0e0acc9f685fb2a4251640479a2f115a02ac11e90f123be0c8c18d9935356d12862fd929d0c6218d434184a0855317ec1549520a3cb09cc789519f8caa156cc7b519ba7b62c32251c4ff0b82128c0135187a1d6)))) (q (q (ReplayFast.packedGroup 6 0x2ffc609836518450f3650383cd06d60df450247138e263d523cedaa50f3a09aa401c3e707c6198a0a2c1451ec11e7682a9aac828b1e740a28dac8f3b05640a08e9e8e273a34a048d9a8d7b175c03145e9a5ca04a22e0c0230449155e3a8859d0f7d03960728c6718ca1dd46184145828a34f2255cb630ee22d92251c91f123a134c48440e380c60a24071444182a6055c6d642d585aa2f1c5fc8c0706da306a1dfc3bf088230441bc8c3488830e141c08c02877f2f145f6837d179d0be6d6c863685ab0fa461e8bc681c71a1c15893ed07b60bf2064d33700c7018c21c8f6301920b54046908709e217ecb5580e3052e05b439a983905f20d8417c831907aa43a41e042f9877e0ef419c90e881c703240318f5501c60b54220818104ce023484384ef09e217ecb55915b274e6b2c3c7952f0d7a1074aaf84b1062a2cba16ac0e300c632fc17c80631e260b5403180e311e60604064803f005e018c7aa8df5224a1f2c7b882091e8d04decc392052a5d018e21c8f690192018c72580e3026e32bc064806301c6110409b82671e1a6634251413781c6331406480631c9604da251c0c9011a421c2fd80632d561104d6584ef09e2633c01f93a708661e3c258955f28ca146c90084a30c5e178cc76801f188e4124aa684c3104207a418e97710ccd04de064808d210e17ec03196ab088213bc27898cf22b600fc9d384330f1e16bcaaf809d04de04dc12884aa826f10747a18f511ce23eec76b8579026d12ae7c38ec70af6571c89791808883023484398cf0bf61a1c1479a3931ba4b842f19974887f12b477243c58e6218d21a9c70306b5018e0318f1885f30be4064406381920be4031432bac82122a18bc0f71de50be614b90b085c33eec76b87ff1ce1018e03189328313563cb34406381c6018c662406da216582c1ad40638192023484388f312920b5403184f509c6038c2fd803f345e23dc9e982672a5e128425584b332e61a0c36483171f3207e4036998d33ca1c4c64682f91ea101b67cc86830c5609bc0d9808d210e6b2c27a802f0bf6181c0c4819b057201b42b28667251611040638b0c80db19a413781b30ca21134021806d0fa22484899886909160d4c17089c713ae0fe44ea4317887e10f42ab98db2336199a0c4c6690a6600bc04690870c0e15a42a7854b0916219c4348811124201b403891250012010c0238049040a11344ee832b0ca646041e28317100606245ba8b7f07f22df20cdc19b0eb61592251c41d138e275c4e489d108cb1e141b58f6085f36b3c706406381c623cc06480630cd21a0c17c8949011a421c133846500c2169c25142f9991a0be2251c5c109fe130c353842109451706355849f0936128e3708bb088cb03244a4803f00c6023484384650945110e3b48f92849f38347388fb518a63eea031c0e3019223cc4a482d5007e17ec0469087049e174c133844300c634fc220973d2d69110e25186fd0dee197cd2e8663272a0ae4221831907ae111c37384250f72169c61c8f5104a22ec216ac0e311e6032404690871292017c13385fb007e0b54aa0972b345e13d4a9784ab0966041434186d70d9210741a685c1089a60042ab98db0486199a2e0d72b0bd2194cc6042d5819200fc02f8949011a421c25182d508cb1e74cc342d581920234843894900be00fc25186f70dfa1a9c2fd9a5d0c5e170416a831d08ca03c4ccc9517084a16a4b9342f9b31a6794d59871305f23d424a4c0e311e6282c13386830192023484384fb09f242c4314952f2022169c25986d712913236cc68c8c9a27663476b4a0b94160322646cfb502ae3d0a505c5fb011a323c84349dd860a3d0a4a4ca0b13a2080452948f3a5820322330c3e728bd08f64ee89df06ca2782064c0c91ee9088e01897c281933c640718223087232f4111823d0192088c0718d170cc2344c67e98cf11e6349c4a48669191a374ca2a49498e6a633c01084ed0bf62524af984250ba6173429784a5073a5d42693d8f3053223a2689c03308da349c689866927fa374e1398cb89a2711b401985fb1a2657ca693c46d006663ccd7746618066032411180e30d0e53a4330984d348233f2330c5fb319e13b44a48661004257d42e985cd094a1c74ba84d178192088c071808f2a4256b4c6784f109de33f4236803319aa4e9c139878f27fa19f46834223844635c2689c26f35dd08c607d950c844724cc06480e30446344c118826730fe345c69390869a2f13bc27885fb1a2e13bc278846d005e460c9d389070faa1e3c2bc90611c7a53c475542318192088c07182670462349e47382511e9908c62fd8469319e13c427782309a2703241118d1308da548427784f10bf6345ca9084ef09e200bc2fd93fd0cd24e9c31787352dc5344e064952109de13c411185fb1a26345e13798f3274e60e2689c0c90446023cc679ab3256908c67dd931d274e1f5c3c7886721be40da111c22329d211b4017985535dd088ead6822329d21a1c11846619292633c01085fb27da19843ab85e30ba612924a4d8cf004600842fd862f0e5e1c74cc584a589da1acc25c84af094908c627698cf0bf661548c187d50fae41844338dfb08e20114a6594f3246a02a42b482a502f649ec33085610d8a10f44a487871f25088ea7482c51eb21a843eb88670fb224843ea9061005e181c31c8e3308e20114a659235224a) (q (ReplayFast.packedGroup 6 0x93c06480612172048c0eb862b130e1bdc87e823b3452421c031947502221cec35590af0bf64cf415c835d03ca43048248f9886bb361c2d68b5a85730d7411e8f550b4e208211dcf61088226444c683791311075e03085fb019268a43ce831b0246093c0eb817902ee1eb4464823a83cf23dc0f387890ef229a211dc06305724fb4379918683af01840649a2902461be40eb41ffa3663d520f3ca610eea29920ebc0610bf60324d14879d0676093c85790b903ae34b44ce8991133e26344c787893509075e03085fb019268a43ce833b068e0c6c091824f130e1bdc99e929b357253d43318d87178e0ae2091c9870bf6048c0bb81d7023e11a20ebc12302ee03241278061215e68a485c898700c617ec31a85fb042a4cf41e69ab906663d82091c0c9049e018485790b9130e018c30381d70666442c0918d2d15fa2dd20ebcf610882075c4c889a1042a0df44c64123a15e68a485c8063024604aca3d96d13572085419983cd1ec1075e7b08441132226841c089888247018c2fd8635345242e410a9087079a048cd6f8f6104762574199407794c629843c08a2680c303244c3824f00c619fc5a080611772256c0f387f103ae5d948d5832107b60f5403b84432a06049a0f3c24f00c22ee40f38177012219fc843811f0bf64cf4064806300c2093c5a081df03fe4ab495f43d9942a28941b58a5a83ff4d6c4e486d90ca24c820f3c06100c60324127867f1682079cb68822725ea1b2c0ff8d2d025204b40ec81912216271c220899a83cf018403180c9049e19fc5a081b30c0e079c6968bb911c62dd4d65908683cf19fc03180c9049e2d042fd933d2c4e19fc04890870192018c030824f1682063c1ae812335be079c19e934d041d079e03180c9049e19fc5a0806103b22ee45b240618cfe018c42480610c5650b2030c84900c60324127867f1682079c0bb81d307b2018437186c9257d0f66b68822725ea6a5c09740618192018c127884903ce05dc048914d0bf6421c99e811f09f645cc1ec8b4f2bf20184a7243d9849e2d720f3c84900c60324127867f16820f640f388af2b66421cd3090b5088522be45784f90b4d0f6603180c9049e19fc5a083d903b6106419c8345044e4d6c88a908706ba04445b2c44303222d765ae901131952d767b096150205110e69684429093018c064824f0cfe2d045bf8b5d03da05dc2fd884896bb05dc04885fb16b9266e7a18f612c2a6a7c5b24987812256ca0ffc991130e266c4d0899f13121e040ff4b7f80c60324127867f168207bc0f28b7f1a5a06442d34b7f849e238c843854f0b4d2d0620e8d8702f2264447195c71dbe256c4d0837d131a1b2c4cf87811e0d256e315943b044d2376a218d808cff093c46e817717f219fa46ec24f00c619fc5e788e317d922be094812b352e540a424d33d0b4d1eb62fd880303220634a2f9a5d225a198a127c24f0e9b4b2403145c98f8a6172127c7ad0d0603242fd824f068e68a43ce424f8c72181c03181fb01921d9c34187ad0b9217ec12781d7080223245fd879711e5093e31c860700c607ec06487670d061eb42e485fb3086093c0bb81df03a202443a6872316811d3634194c70f821ef436587530e9a540cc35424f8c72181c03181fb01921d9c34187ad0b92610c2fd8bfb0e461c5c4ad950300da093c0f5880310922dfca7095b325a92126341871700c61eb431c860703f603243b385c930865504a908b7f0f2b13fc24d92be849f07643ca859d1192049c3318d2d054a4bbc127467f8bf618ba2e4cd8702f2266c46e9303133a4bbc33f88af109217223d6c06325921eb25aec11b08d108f648e823c8f5b2fec3d6817701221c8c2fd806330862d023d6cbff17f61a0c06485fb0f5a07bc0f3879734ba2d7433147ad97fe2fec34185fb0f2a1eb4d2e866303ca03245aecb5d22592ffe5fd87170d061d9c064806303f617ec6c3817912c22ffcd14879d06920cec1a08c03933e26344c8832d06ca01b44c74bff8d0626744718723308617ec4c38bfd25de0b3c89187970f8a262c9ad9a5d07ae0ae45bf92d512ad2ff666a80f71dad2fee2fd94c49023204460c8c0506e230ea503cb3f140d2f3e5e79a1897f3018c0488bed8dee461a5f5cf551eb216d47ab4bcf9fba055c6d34bc7819268a437c90b92dfe063427c8fd6978b0054011822896ff17ec391871725ca01b4c144b5d811e1bdc2fd846900c6610c8c3872321164afa5a8d2f300c52d3e04885fb041e047423446d98122610c2fd86d916834b942344387b1b6009a1bbcb41070e2fec1bb8c089697442cb058358968736ec8169443203d2d065ae8b4f06e22d0a59fcb51167e2d2c1b58b4094d70b344c34a0ba17223a48948a0a866729ac19998f114512df60f399db03dd110e4cf89a10886268a5bac98f133e26841fc899096cb2fb45f58781179d2cbe1f39ab8946f12e427a844d0ca2159a505d3d71aed0efe4eb83be940f3d547b0858b13ad281627b975082231944088844c8abb19442ae49c9879a27224eeca37146a1da451c49d7986e6534634876f18650efe1df8f6093933d844e3d81514d5252697892cd0f71247e2c5857f2059247648e836d29f9247650283791421242648495b118412426484837d06e2305a484cbfd06d6300a47bca2714521dc451648f3b4ba0ae433148219eb23d842bc98ee9023) (ReplayFast.packedGroup 6 0x18c60cc97908b9f1af4317410382061af45fd4417943e272c51982d91f45040e03180a10efa018c1fc80610bf6040c029952109e2173c31790a321da5062081c0630c620a4c3be83f90072032403084390bf63dbc3c592bf0bae691420b85fb0872018403182930c5e040c8a685151ea60e04a8588e30c991e2e3be85fb00c6175c31783f900724afc2589a4506661944bac893d3469105eb0a841702a61e2c2ba8fe08f173874a73438182a635a2081c8fb0702040a3c0cf9d1c0a265c767477d80c61af403084390bf64afc31796570b4e404480086b502060e04d25474d9af222947cf46318d7a1ec22eac13b1b1e04fc69745c18bf608b48869ad48837106c7a944a593da27bc3b489f08837106c7a24465b522199220dc2771ad1105e6c885791b190fe6030845716a10e068b9864c84770c241dc41c18982222a071d3832d7e018c5e4841905d9036e06d8d4b0aea354a030c74d0702018407198cf0476008c00a802100c6610c2fd81c1331243dc50284a50baa1e3cd16841d270610621c0c06101c607041c0868330410e060308063245a08ec3c0806101c6633c47895c700c60704011802130fe610c2fd84a5140a0d64d1486e10f2a637a176d8cf2d7e165c9c188fb06b223bc478890508ca1a0c92c41c180c2038cc67802100c6610c39781c08477018407198cf0042018cc2192b1179217540e0c71d0949038e031806107f2038c1c0987f308607ec2fd81c10ece1a0c982878f31ba1ca4c1a86310baa08849008359082e421c1a2890304760cb447641c180c601841fc80e3070217ec20e82932be6106c2fd8381083a66942ea82932be61cd4c2192010b82421c17681c08837453cd14834120aa6a3a1c0c5fb0d0e0a24a7492b1306a63742ea841b04ba1702071c0e300c261fc03198430bf60e04341878f31ba1ca42ea8293043208843be438181c60fe4030987f00c6610c2fd878107024b8491988e511e2571cb0e8e43030e3b121c0c06300c21e0407183f9308617ec1c096630f3a61fc8439521246623c447295c71c863444458814128410e06031987f3086175490090872a4248cc472890511e2571c458837d070223b411088e88f030184cc4806281c70184c3f8063308617ec343828929d24ac45e48b4b31ba038c2ea871d25c21d843709129060223a46f5821b12390fe61fc80630d7a1e0403085fb25621e3cc21878b0e3a4b8431590c3011e1eb6c1a88f28f170184031922d0d7a17ec030862f00c64ac4cd2878f07f242e43c098432402442488a908687f3018c35e878100c261fc2fd99a525621e3c0d983f934521eb439790db0f151eb61fc831900c21af43c786e900c64ac4d1487810bf666940d9922d0f2b018c030987f308648043c5908720a257d44a188eb11ce23c41668f5087f3018c35e878100c217eccd2878f0366610c3ca8215215e0fe43ced22d24010fe6c3f83590c0e421c48188ef11e223b41fc8365120a3d84315945f03cd1e5603186bd0f020184c3f85fb334a0d64958878f036648b43c5c06300c2610c30392010dc2421c48188ef11ce23c442783f911fe18ac482478180c601842fd99a525621e3cc21863507c24b8400a8023011a08a4d14945f14151706c2183392402421c00a85c08efb2d2c90090870476383c7a1406180c64b2403046f997be2b1236cd3411b963772318c2930bf61b64319455d80b2616c82f8080878b0b5c7a843b398ca316426c8b1480c3018c0308293308617ec1e280c90aba1af4c9b83e10c6a1cc438f86310df20eca318c6b3097213d47cc846904d62f121d9c5fb00c60a4c31a871f0e6218c499f984306121acca3a84f5146e11a41d98555225101de03b877d0f061e24533477d94521df4515455d878a018c0308293308617ec35e86310c6a1cc438f86b3097213d42b084690abe006c2ae46f9868251621f0d0f5215e089a165c9e9059627ea1e2c0c9078a018c030829329ae17ec35e86350e3e0e9c861822706820f8235ac91112090f1603180610526535c2d383c500c6018414985fb0d6a1af431a871f0f2a0ece2fd8063052618d4a6b8469002a008c046822d08820ecc47143c580c6018414998430bf6024484384fb09fa4b94ac083c48d6b032403180610526535c2fd86bd0c6a1cc438f86b50df21e5484346ffa3866054c77878b14d11be600a802312a608a4d14945e8db35b0c47946bf8d7e1b645b4878b16a91b663c68b568d7f2d8c5b0878916a51ad687a9155044d19fed5284c28b5b1ad44d044418d7e04ec69e43e1b4526a9413590550472199a1edc9a1133e1df44ce437fabfa1ee21b9ca170af65d02163c373058d0de65308a650ed2298a1aec40907720f8437f835c86e70da4532876d14c50da63c3877714d10d762049538858f24ec52d406180c6028403042b980b200e40408447041a03c4b9b424fb3463d520e0c8e90382239c16388ea847b289c50c836b14c508ee47788ed06e22412030c0630bae01820ebc0172e59048e09181d706fe0dcc50841d793be0da44f04123931e26241b3899082232cb459d82d9166d01863a6824f024603244c381d70dee43f4843862b0cd21c1c03090b90bf604440988177023e4cf411e8bea8223075c06480613452261c0919087049e18ac03186f721fa51d408890af217208ec15c8d2d1322267c3ba89a28573))) (q (ReplayFast.packedGroup 6 0x1ddc5b84683a22e1a0a072d0110b4e0392365d1f11e891b0e0068f52818763643619a7501851b0e51382cd13f90b1e16385d7257e12bc916930f0c5d1afe29481e10a5d1af644796d28d0f0a24ac346838b4e0da2307d001001a407a2e3c67d0ce23f0a163c0a10022171c30790b52ec23e4c1638bcf2a151956586802721ee1c12310c35332560d62307d5870512004415e85cb00ee3d4480f90431c7a19d415389fc8b97595c95f45c78526561a163c1e1058d0f163c183c486d3171c1b48a610ee629922e3ca5d14b21dc452b423584fa08d22e0c4ef2675095636182548b7f0664b2142ef85de26ea2d6c4ed16b1155ea0696ec87c342741f044bb84fa183a250c7750db9119627993b88887688c00844178d165f421fcc46b1c39018627a8060874f023432686890caa6b848c743818c0e47e2005c08900150cde303833686ef0c9c8374345811e557a176c4630c410ba6008992e859f004497d42a9863e22ea11bc057046d085e2129922842b4d7cacb41b186465c120bac6db16dd040eaa0976881e71144c9640e383be020a064ce0f1ea1030e16789f680eb1e343bb8a2c80c74a2c0d8406181864dca008c06301c600443418729055217ec008868301c601843cb80c90f590186031843900c2038c00886830e561af407983f905d217eccbf87170e461ca43b381fb257e4bcca778075042a085c081859d267e34940ba8c028207129c3838102842f08543df87532216085cc638fcc842f5cdc10b80c309650ba607980e300221c8c85240f380c6004421c806101c61ca438380f3257e129c08140f38872018407180630192004434186bd01e617eccbf872b0e524cfc2ab8d2502ea4bbc7d140f38d7a018407180110e561a0c03185fb0f2203cc01c865f0b7e1b2c11540f38872018400886830192115c20b401180c60284008806101c6018c2fd9337257e01042eb80f3011e548437b851b230e4a6c1a2862b074e0e0411697c10b7e6a3a079c06325e6175c02092bf266e004403080e3088603cc91087350a4e1484c67912308ca0512079c063266e175c020801100c2038c1bb862b05da0e043bf82e9074e03cc2e385c08887018c97985d7257e4cdc03080e3002217ec22192210e3a1cd429385212186448c23282270c561eb2232c41d068201e45be4443887201840319337257e004407183770c56169c808962d0886106c4f444438c564bcc2eb83a72cb2089a1c0c5d70082448c113822d06826a94d14936a86ef4cdc8c390eb0d5a1bcc85b85ef08c90d163158227074e256a174c62b05d241b48e990fd0b8103ce01c87310e3e0e9c1fd963701e50516011822a8023018c050814501c6018c1a2808f34f2633c8c3862b00210d160318145257e595c99b843900c2038c1a28735319e148420d83770c5623a21bbc93f1edd0d1603181450872018495f96570d7a038c1c0862b068a110c7b7434580c64bcc21c806101c61af40a2933700824cfc1c0862b05da0fe403c866909421e041a290fb06ed1286cae81e4888701042218023225208b43ab916e888701049fa84a087034cdc2fd91870d5a1bcc84c88f286ef17ec23484f51b6a4cfc315873127ea1accbac90ed0a0626244c882c913150d1620d917c85db17ec11382290da2008c0fa8db52105098635486ad0e75051621c806101c6051489386bd00c617ec95f82610e3a146c2908f6f0dfe5064328893f08d10986031814500c24bcc95f962d35d5051635e806101c6018c2fd81450c56637c2df82610e3a5062130c06301c6051431598df00464afc35e82270da217ec259819b893611a20c4c03921ea41dc9ad834b00f5051635e843900c2038c03185fb21d63dbc95f96570d9e051429385210d7e65fc1c08fcc828b1cec2d390110de60392081cfed1fc606247fa40e380c2018c21c85fb02060bb407186830ea260d4ad49a5d0cbe598c3c794c7326e12ec31b85bf0bde1ab4479835b237a699cd32822b02f200e422b83771f99038e17683e90206018403184390bf60fe499f8bc90d7a598c31786350cd209bc149841d068a4c5495f844304960984d34906d01c60c840a29139033615a48a6950b0e9a460438944438bf6040c17683f900c600e45e486bd0c5e18d4149841d257e16b4221875b0832697c9ad96d28b5b006c9519114888717ec030810305da0fe40318bc90d7a18d41498b51257e598c1a2933f319e11a427a85cf0b5a453422145ad883a4c5485b80391246199c2df85cb045668b403996b716f912ee34382890c6d0d1685b86e30dca0d14354977123a10bb608180610bf60bb434187512b5218ba176c10300c617ec1fc86bd2cc612ec176808f00a64c54c6797210b621df4857933f0c6a69e4a908361052608548cf81751a4a281a176c4bb0d0e018c2fd86bd2cc60fe4081806108721df45a88079267e18d414990af0b5a018c2fd863505264cfcb31806108720bb4cae814503da0ccc49e98e081e703cc35945ad8b5a633c47895c71d8d16b6d4c814502ea34942d69a4a8efb018c35e85fb0c6a0a4c95f83f9020600e421c80610efa006c01192a3045505167f48e251b32051423894e68efb17ec31a8293267e4afcb3198cf08d213d4d6585cf0efa3f149ad477d841e34b40bb8b3f1f99173e7e29502897717ec2e740f384c20964b9b995d2316417c25d80c301e5) (q (ReplayFast.packedGroup 6 0x282401f8a15000a3e1c02781cb07a2375c9dd87ff1b890f460e5803f07a206141ec93bb0352268a1ecc8e714210f462b9846d007e120c93793bb10ca04c485e8e4283973b44703857724163e744738ccf01fa49bc09881632dc239aa027c0051c1a28542d48f87000a28240278ed706e6061493790b1136a06a4d199749361204647a1989722420f62027ca15141200147c38ed11f52381c2b8804f1eaa16a4d8486d8809f11ec2b884e52ace013c43b85f53335013e0c284e52ace054443b888120c22174ccd8827268a569c05685470bf2072c027947707a20fb250aca09000a28548ad8f48942b00145048f510d9628547a385010d96191450bd9ab1bdd28564738cb89417003478f4a09800a36045048f87141600148638eba942300347a24a099f0e28240028f511aca23dc6078fb4941700147a34a09800a3e1c7a38d6508da3d0c2b995b6940f12b4ac4481f82b2139445f8f9d0ad6207c43b888110a64714b6793008b6b00347a18f9f0e9a1c442da4a058cf65462026d1331156418402649f1ae6e15724f7c0990fb6472c2bb976293db54c43ea8c5c93d7003468c49e9854635644f549df853a414c1de49bb866e0a745c04539866e0a740bd94952f7e14e441a8bf30a7e26ea29cc17b292a168c5f485391377257c5f249b9a7d61f9a4d1c0f93225267e07c8962907704c404f478788e620ea0b4c2a70f0d018e03181ec801705a4005495b801a3daa49dc0fb01f232aa322c93b281515ee02f94a52f3a5dd49334005800a3e3a1d6c3ad024d15161538bf4800b3dd47c38645000a256c4cf97571f9e3b1c33d94cd10de209c006857b0a89267e4ad86451f0e3dd4937813108da00342b994b310ce473c5044645800a239c4ad4545aec63d4a002cf75000a14f60068f688523663ca974169a09e14f49e74005800a3dd413381690cf6274a0b4d98d198900164ad803f1eea19ec7c3846d133e00149378645277604140d4897d13724d042b994cf14ae2194291885d148213346ea85451b8500164cf895b011a3dd47c38291134605a491680a304de15cc23694b310d2248433d8f5b1376332c64485a316c204f464884f3289e5a9c2578707239a001466449bbaa3a37ea4d1c95b133e3dd47c3857308da52cc43381bf239e0a444dd867b1efe268c77b8e5293773d5c65d99ab1be1268e33d8f7f2f123d6a4cfc95b133e268c7c38f750ae63b1c23694b310de209c43691332bbe19ec7ad83ef236e0a94908817b0292072a4d1cf750c8a267e4ad8f750cf63e1c937957d22b6295c49d8c72933b12b4729499bb60a31da4cbc00d1ad1261e9c993b692b73dd47c38d7112a711b483d4943b31a320249fc499354123de2d1816b081a23dcae894d8927b0554a4848ed91da2ad249dc291011a0104bc9805f24de42c4a3588c931ca55f40e9819312760844013895f018e11343578c0121fd24ee0469987026e43fc76e87648fc31f845bc490582b2241249bc08d2c5a131ca97821101e1248e01d96b532e6469a48ed62d09822446389952e920b423c40f48fb9e32389c019981d2ab523de2d1872d355d23ce7f184b71616318426c8c548e271aaccc0418f831e0d5438948ef853a24da476cbaf019a2e42473d63b2d1642c492988e7042d23a607e950c91cf0864ae148c180a221ca45dc52324dd22c63e68921278522be07e810512ed22965bc938d2921223e0a4951a8db306a436c89b4911b68cc87340d982a60362427c88d2d3d0206621927d010109d613a827b1ab921268709144904368d48d89a36901f117478c47f18b6e33aa3d8c05921b2636c10e99bc8f3b00ec02c84512a8d1e569e393648f1f665491d478d81f625f23c5c20730f91bbe0068f668c8b19ec2d9c5a9227a295a026c27b0cde17d4153847d11461bbc83f904f21ba4f3caf08645046616cc02683d3101d1e1e15e8bf68f0303dc4be477daf064e6c28841f1809605441f781f1258d1ddeafe90c904551dd639f90cf24551dceaab96e68eb73cbc1828fd08e3f5a2c10b963a8e2f174c31740778e2e1d143388767002201dc88b8a6480ef004433887670e3e2994bb080768e3f5204532471780223e4237cc147029636aa371c13b1b5604fc69d4649b3d61d7437e84688a93017c3a2846d0af215220a6c14d2489152643286e30c92217415285dd2422152422646edada61a0a371c05f0ce215e423c874510da219432488ab10ba177490f844d08be351236ec4b718c5065e3b1960f032e63da35ec76710391a0e37684188c1f0af44fe42cb9972632472b40af88fa061ca4f888d015d06260508188858f2e5437c418983120b2c964860e83130b1c34182cb03121b8c00891170d7a448c00883690a42149436e85c7141a033c5204683858e0b2c0c480110d051af600882c7222e0b2c0f381898d7a449c0c446bd807218b4b58907721ea1af22e3c5c71ee90b2e16382cb0e6a1c743718011057a445c02085d7257e172c25785270a420da47a8981b0c4a1c5c89190b721722304a0c4717818607bcbe790c085970b1c165829321ca550c95f42cb8dc6004415e82c7222e172c2d383691ea240441658a568e27057409546e38dc61bd614485d7257e12bcc0d46e5985231343ba8c4e8dc700441639117257e172c14494ef0dea4a6c20480e516851b764cf899d0ee2268a255c4ab0f0e) (ReplayFast.packedGroup 6 0x5b4c065807d0ece172c98a8011032e171c20081e7122e1a0a07fc0cb002203fc13a931510a201f403b85c7262a1d9c00684010b163cac7e7948d132d09d607f80cb002201f42e3827481ff032c008807d0ece171c07f84891f9e0da448b8f5507e2407419b80530dda289a19bcd1b35520cda1b4c0cb091200ec03e8767348a03fc00885c71c4e014c98a819706d20de40f38735216e078c98b807a891303fc065801100fa171c3b38df508034c54808881c866f09dc0188153212d03fe05280cb002201f415e80fe84eb003415e89fd1be609661538f6c849b521c86e40ff9ef20a9c33989fc81973e3c12680cb12660164228929124a65a2cb1d96d301fe096410b844721b24e0c192424d80fa093413a870b1f6909d603e876704ea19dc5318337049a284413acf47049b032c01d807d0ece19e47ba82750e0e1c2c126841300b211442c5840114ad104e0068f6488031d9c2d383790aa2111a13ac07d0ece24cc19b827487a3176439b4337ac760a8e36784210e6d09d633c8a62849b2ee487a90af213a53fa065d40b01950406126919508be56bc24040cb8196359403e8101019609d445f82a31bd200c419b97f285475a2c2e2867728b61f743eb8f9b10ce554c24442758202032c505807d0202032c01982810cee0034a2d87d72fe6219c70294cf262a3e82080cf4701975e34080899701950406065807d1e324c743eb88670cf24662067c47108da347a065cd9d1e3201f433c840108a20f4480580cb02020a8c0b5803b04ea10cc38990e92a265a447f19013096e302c62a80cf16bd09d603e867904ea23bc200845107a2402c0658079054605ac018842518863f8c598841302764c540c690130a7226ea151c67913d1032e200803b00fa1d9c1e884512016691433c827511de0a8c0b5854501963c622a2c767348a10cc3899691098223cc80940cb806600ec22886791fc6104c029931500f658b4809927d096e2c2c60580cb16bd104e47d901312562284383916520390a8e13a86791eaa0a8c3868ac917de2fc426d84d917d214845f0440184ea01f433c8bd687a309d403e86791b3a1604bdc845f296d01f67ba807d11ce0f44200807d1eea1b0c98a88e702d110067a686c31eea01f41d288e7262a0034200801101420af44a3881313fa2834153875a880300342ce8fcf22ba295c2bf8f6482d300346f940f3881a3d0a03ecf750d864c542a2801100fa3d4471e9a7d001a410c1538f6f22d65a2c9ef90a101e624e4234407d9eea1514008871f14221514008871f0d863dd42a28011001a00ec2ce9315128e236c0b4857f1b1e5afc27694050e524c44a0e8d852d4e2044317840108260774212807c82d3365c0b48d1891b73dd42a28011001a251c36188db2ae6219c3eb8031290a450404a826f04ee04ec9ff88371f910f6625383d8928f19d47ff45458a8a3d3c2a28f750d8636047a893151c1a284402c8a1f08a25ccc01d8031128e5f941c3883721c115167ba86c314ce36dc4ad8f9508a245ac2d69315143e57b4af78dfd2e6211c453485452e6240bc01896171eba09dc9fe47b78f6e3d72533cf750d86299c4cb8d7708a216b48b593152bda287caf78b2d166e3474b0b91052c761b4c2db909f19d60a7cac24b37a2d64c54af784510cf615146ba4b2da62a348433d8a1f0b3a15fc5fb8b15854e36e2533cf750d864c545338e010d863dd45338afd143e00c413d93152bae37fa57ec00d0cf64c540188a691c36585c0539a4694d312b42bf8c2694cf09ec33d9b0094b70644bde43fb880a0fec1924a5988e259d2519c2a7317d0e1e223959d070d20463de87c120a257f44084a2da1ba3d8a50ad283086520de206859d14291df6388842309d24fec41b885510ee1df2515c7073485287e2ce8451143e616c82f85ad23c5287e3a880590b3a1144cde844730b651bc25f9156942b0644504c15d03d524de86e901c915f46b40bd93151c523f943f993d929b21f8c7aa88af00621f5cbd948afa4ba04ea3ffc27b1ec610ee3a8859d08ee013c04c817b0faa10ec7e346c38ffe239c7a680050022220c7ba87ff2652059c7e780a110261b0c4578675001a3f24c698f288d874ca40b381313192236c49b86c2940f3d9c2bf8a06926f19d425689370afe5e6c2748e5e926f15b4ac4491d89d2139474148db801a3db2457c00d1fe11ffe00280110e3e1ffc4cb8d6b0fff00143ff88db123a22bc7a8491d80221c7c0068011123a3fe47fd93ff006209bcaeb491d801a2cd443387d7228209bc9ff8f6e91b71ffc002800d11b6530c7fa48db801a530c6078f648fff1ffc002901f115f168c39488f727fe1dcca0e98bb25951ffe8098c0f20151b6601988da87db11c4c1f43d98b8a03621e8c00d1edd0b861dd83bd05260c4a027d3f10131001602780051e9d07f67d781cb801a3e9206bc2112a5d013e0028a151f5a0b8450a804f14123e1c00281cb1f5a284445f8ebb0ae611b404684f308d217cc01f95dd04de058c0828f5119aa2ff4241802d07a2219c4349445037e1f344908861000e01c406b932d2a5d035e01684a728ca2e3427080d71f8607f419643d18a5a29fc39681491e85072e50a80051f0e072c75d98a71f69072e0278a09142a00147c38ed11f5215c42d481cb1da222bc66741cb807e22fc9578f9d096e291c49b891c809f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7f47fe81ff15fa11c4d7f41ff9e52515470d41fd87f21bbc2b9800d291a3c420e5d3f72c0d0566b40855c814f05ac39685a32d4e029a089d25f283207acd24895118e1029e4ef829d0f7644ac1e0407b82ba103439585d705261dfcb6883c1031e062cbd740219e9a3dd403d807d0196168c053869b0e525a9c01088bf262a220c7e78113001a361473b824f2cf1044e7ba807b00fa029c01088bf262a220c7e7866908721b0c6b440a780fa008403d80cb00a6023c01d90a32342193c0c9846911ea009cbe091a1032602dca3985a3301e53ec82f9157068a07ba03dcf4d004222fc98a807d00f61a6c4418669014e49bc95781310c523dd40ac8f5902263d5a0acc413001a281a089c56d09ca0a42053c021117e4c5403e807b1106029c0898d8928863f52089c6690d86044c3618daf02ae10fa089c00d1b1d029e01093151eaa35ac13b951e80f701f40109315117e19a4008807b014e3d0c0fe8259262a3ea46bd8fab043e207a053c021002201ec14f88d301fe34b40bb898880f75f04b374021814e0084053807d00f6530c34d407b80fa032c05388e700f619a400881132f1a06e40e581591ac9072e0e2925282b33d0c0ac8e091f6e39b44f68fb282b3538cbad80990fae219cabd8f4a82270044053845111ce01ec7a1803b00fa19a47d48faf1af61c44870815900624c648a887dd0fb6117c7cd908d0c32509428840a782263f3c053807b00fa19a4065869b0b461ca4b538f47039638146bc87b71cd1072e03d91f08227029c03d807d0cd2019c34d8f4708d6044c93790b1026218a40068f9f0afe0a4427482ca822701ec7a3846b00fa19a40068d790e9a106c3ef40a7814e3f3c008807b00fa044c0e5811308d619a400688491af1044e06580111e86381c7ce8faf1af60144870931905d2171c3ea40a7802201ec7a1807d0cd2032c053926f319204c4089846b03fe3edca098e7283ff42c40898f4904de1bb2089c0111c0e3ea47ce8faf1cd60224028871108ee12b427499490efa14447d585f30415029e03d807d019600447a1866903fa029c92e811308d607fc6be8d2b2bb21c44bad857f09d256ba0ffd0e1001a3d0c7cf874d0dd9044e03e80cb002201ec053875124ba16740fe8f430cd2381c7d48f9d03fe35ec735808900a21c4423b90e109d21df42f98113113221dc30c95230a21029e03d81fd00fa19a4053807d00f619a412cc00d04b1029e7a18fa91f5e3eac6bd856b21c2029a12cc5b51f4101ee03d802100f60964a61869b00f910ee228805908964464b1d425980f601f400880cb11ce5e3407f81b9053e114492981c51a5a05dc59c41c588a20164223895f01220874b45402188a24414b1d82172c7612bc25893f700b200ec03e80cb22d6168c32585e30ca24734359802100461c6438286552c461eea0dcc45100b2111c25f85ad2bda12220cbc1c53229029e417845f120901ee03e8669019601ec34d80a703723f3c39485a32d4e1d6c21d807d0cd201ec34d80a703723f3c06585a30e525a9c3ad82591c46346401881968eb700343ad8d851cee1edebe488b929951d6e49789968d8709dcd68443b801a38420dcc07d00f61a6c05381b91c3e096600680a6837319a4238800d03723f24a098a691cee63246c241b9801a19a40dc98c9014242c440986290c560af412c952f13e62804210837106be27d20dcc997001a09dc5198a691fe1029e03e807b0d36032c7aa80a71f9e1ca42d196a71bea35ac7b18277006204ec04d87d520c224da053cdf51eaa01f403d869b0cd2029c6ce98c9014242c440986290c5654bc210835f1ec606e47bc83cd054e0fa462b40a7a0163d5413b815901321f548308a2d1ef101ee21d807b014e3f3c4cb40a780f610ec03e86690022029c361875b31921fac3db8e132826371a3f5ce2d2826373a3dbd0b104de49bc09886ed1c551d6e03e86690022029c21d807b13d61b0e00686c324de632485881310f6e1d6c7e494131ced1ede7f794131d0d1d6e137800d1eca1bb6388857f02011b0e0068d8f1b0a3654b39857f10ce473c0df899c80f710ec03d8fcf1b390ba62d184ed235a46743f9852b03a21e9414f82c6841721dc2ce87510227418442994a729ee177425a94d105d101ee21d801100fa032c01d86c31b3e38a48068fe524de632485881311d2613a494e80bf202a044c2ce875102f63f1c2b284f501d6544c2629a77161a0c74191820b00f51b0e7aa86ed1ec61b0c6fa46ed826249bc8d946c380fa19a47aa80cb1ee247ec2568cb50fc621549ec8f7329ee05ec2ce97a08a731facc17443b80fa19a400880a70a8a10ec00686c31c2200c429c46c38cd26b4221dc07d019610ec7aa80110a8a1b0c4578e291fca4054028803102a64b4498046c39eaa00442a28e2702a600c404b87d510a61ffc80992411fc510ee7b880111eaa151403e80cb0cd2056404c87d50fb6214c846843b095a4a6221dc0111c523f9421d924120291a7e026923888d711aca5f46838e1a1c3c7db45c790a64c047d545518c3e11a21f6c46d07d9151613b91ec8a7311c4d2387b6891300e44f84401860a054c06843699d524c2481a433784f6013404b4275962a02b20cbc2772bad03fe44994e31ae5032e34f80110d3901363ee804d0fa901f606580110e3e01f47a2800d1e8e01f613a80ff00a6) (q (ReplayFast.packedGroup 6 0x35c22686590ca619742348645000a04dc84e80e481af00fc4af84c3004e126406b409d88fe16142da841b013a6aac34d81050ada03ec2378913090221947e0974b1ce102762e3803f0b0a16d41b9841b0ada03ec04e99af31250276237803f011e14047a1817302ae0274cf184832a5e219c43484a71161171e2c285b50a0205c42818105081916d602f96d906e5106e280847f08350dce1b9803f00be51acc728587a78e017c04782bb06365dda1b9c58508fe14041b985a9020a25dc07e8d428b0b237401f9541032515b6cdb8e748abb68a48c4450db29e3d420c9c05f011e51ac46498e503265294bce831b089a257c12144bf8b3a296a244d945214255da235c95f098613ec094441b8b0e3b4a1e0c101142d07f601f809f1192017c921874b011e07f21bfc7d70ff65cfca1f410182023312131c1a1119108f6261954d0d5e1ac4c4841b98c12144a091c28d0e561a441bf83c08227041407c8960820314040808639022606e4047805f024642c401f874b25820a2ca3588c9013e0b9c1728833059608f40fed379022e07f4013423d9f1e19b411e89012f1e39ea091c1010372044c131812280fb1c0403e4263822606e413199d1119263f443387fb0b7d103607d896084c711fc08981b904c614042d4913d020a03ec4bb4291876e0cf40f74263aa825c0418e85010c72552ca35829109861ac435788c92a9a023c131860731210a4602f808f089a51f4ca2840c84c718e4aa09701119205ec18e846f096a257c261954d0d62126420d826302aa0a44a5142638a025504b80805f28d60c6c18e808f08fe4afc234947d04c6635c23384292f324044a45441baa8218e402f96f92e020c7426186af0eca126435886ab119255344af85012a9651ac18d8409011e11fc20d92bf08d251f413185f331ae119c21497992022169c37088f914ba295447e86ff0c7a20e481b436f86de189459f429190ce21943eb885d248a0a446d8440d964611a21fcc5d307f10d6e432886f2496209c721858720d1048e09185011b0e5982185c35b0e021882156c31d0636098a0fec05f28d62324156819d04c5048eaa5805f2df20d64b80840f011e14046968177081a26444c7831d02460d941b5898d18962684185820f051254fc39f41b988d607f414581b883fb11accd581fd33a2177c6ec41fdb36607f2235d4430b0910fe9958de6881b66dc72c41138a0211fc089874b2582115c2064113822635c221cc199016a00749f084f92daa61ac88586af0c61106ecdb8d38881b69c485943f9a61e22b2089c113290907fece88eca820307fc08082e9b3a23b1a080c10128860ba219ad46b055a552c464954100be023c01f874b24de49cc01398db2526113484f952e85d335d4cd999b71cc50a46236856d2d3d0406148810102b31d2c6b8410188fe0a441749237031a05ec9fc94732b5a0044052808f0a02056485883a524de09bc09881d503a60b2c19a88970ada13940804335816e1a2cc9a97fd0f81040623f9ab9066a1c4461a810118da1de47c943359ec2115cc37870b10e905666c98d3702b236ba174c47f00223e3a165c6f734da434ca974291a46e0634921805b27f251ccad6829105960ba4c2b993485d300ac0068ff51d0a400423697c68597003423f801130ca460c3eb8867166a3fd2148c00d246e06349fc95ad08fe00447fb8e872f0e63fa0ffd9ab03fd096619a8906849f11fc7b080771eb1088e00b842e843f00b4a1b40c1832213e4b3f990d018a497c14284f9031e0304b3f420b8d1641d20ffd9b1288634820fed9b71b85072e286938d2cb907160a59ac7270906e6cd780a2830f21dcc524169895a2bc209fc13f32a90566274856d2635044e3eb886731f9033e13e9984814f552cb06946a80fb1c0c234407b8cde208a010c021074a01f40658f7500f6029c0e58996814f01ec7ba807d019600841d28669014e4c5441b80cf298601f43348021074a3dd403d80a7262a032c41b80cf0d3606e4bc640cf801a363c68c8d2f08e2504a053c07b1eea00841d2807d0cd2029c02c88bf08a2530cbc6869b02b2111c25a8d6d019e044ca098d34822715b4abd886510ba5a7c08994131a1d044e0c38d28814f00841d295cd00f73dd4010807d019619a4053869b00f6044cb5f9265039600c409d8883001a3e842b996cc822701f403d80a70d363dd433494c3001a29a47cf407b80fa032c0108f75001a01ec0e58f6880f701f4053869b29863dd4006807d01960084334807b262a20dc0b48471038901ee7ba800d00fa029c34d80cb004219a4441811300f6071624288670fae5f2472d4113801a044c2b98ff482270034abf948d1e51029e7ba807d0196008433480a7022607145348f48822710340b5872d29b2581cb0b846309e25f0425785a32d4e044a0e2cf75014e004403e80cb004219a40fe81b902b207147c4846d0ae6088a0e2ca6912a63df20acc45100b2111c4af803b038a05620fec0a72f823dd4006801100fa032c01083a503fa49744ad85d514b22bf20fec07d1eea0044006866907f207f47f79a151fed07f67ba800d12a63d9a053c021074a01f40658011014e5e340fe86ca814f103405341fd9eea00340088f2d00fa00841d2803b0cd207f402988d3053a428c8d085d513120a940e891a32b1507f67ba800d00223cb403e80cb0cd2) (ReplayFast.packedGroup 6 0x1f5c4339501206910f6303808f2e02232418e823d1f22602c5c341a38c0e017c04784ed08d2161402088c9034606841c391ef034248b402084ed2a82017c04784b90aa610f4c6d8531244a5ec421293872e2a5b740b74585aa8210fcc048f0523061f6c8e588c902f60684b388ea888cb0104916805f011e257cbd8920108ca11a22bcc04100be023cb80946b11920c7411e844d219a651401388f508d1048e091847f0af235043218d748af35c0418e8d750cda2324303808f047a2e1c455886d2ef914c65e186f70a51048e6dc95410245119630286af2fb510fe015860708fe11bc321866d33824ff2091c47f0c863502054c0a90a790306c9f87d8815337ec04e8123015235c40608f7e831303ecd0d40c18182062420dc02b048106260c48f8e818300ac7c780c1048355d476340c1ad7e03ecc2a950c815335c405482411bfe11bc060932f1ba90306b2988670fae491420d80c10275090621f8dfe815335c401584650a62090405495751d9502a6336804508e2181c015847f2ca65b2cac8946310ca09bc12582a520c20bdc17d80a90d2e05ec3d091ae84833e442cb922d008219b4022847100565b2cad1959128c61414137840907fa103c884824b054a03d49a6824103ae22ca298d56f008a602475b4465aade3e0a1aed433298106262cb804105124afc2eb9af70dea507494b82f504ae09740f588c303dd048e04e818902450c3e14082831e4906261ae830f031237e41f684650a624cbc6f2453188ca19b42b995ab1ba911966ff965310ce1f5c9228869124221b4455932b083610246f380fb027601c4c3a824b0cda17d4303847f0d2e6014152921f1c79106e01597f12d9506261ae81892ade3e2a0c4c3ed031219a41b4c02b166a15cc232435d9a420fb4022835d0cda36cc2b9989e86bb0d740229215299d0d76ab78db2861f684c6fb8d6d031300ac298414d8e521a44343830e8247048c0a6835d08fe19a40c48db7005619a41f68e390902241c137836883130a3448b96e92dde1cd49e485ff283a5a84466816b0b5e0a342059817031258341dc435d8cd20fb41ae841a86d30da4241441b9b5200ac8118e2d08362cd4232c90704de0da21aec28d0cd20fb41ae846509050d76146847f0ad244f480884090e561f043de95fd06b911967158da70cd20da20a6c1231efe35c40a684648adb50cc310446580560fb42408bc1120d0da6434892110ca41840159836829b19a437a83ed08ca495c0228669049e00ac78c86a104fa1f543eb890720c2219c2b498b3015205ec763856d06d2057cbdf97bb029915b6b538369a0ba1d64b7d836888cb00ac243952508731ca424386332e0e507429783c182622342187c4150b461ef43e08895061e24221b9c66900ef11fc6d780771b7505363ec89210faa418402295a12491048e0a6837302461b2c1e083ed0d9600ac07d9437265e378a1b9c1231f020dcc015847f0cba55a4c3a87630d2e15b41f6802b27fa09bc3298e3f1c6a58a4720437388720f021abcd4d1a6e20346d74189ac0643a4c2582f68247048c1f6847f03120c5c098921306e615a406d95f708161a44c34846321950c5e39a828d282a16bc31841898e6a0a341f6840902d62f440c4802b0c6215a4b66813b046b5a841ab84b1095e4e9cc3b418982d61cd41b985690c61048e6b6828d07da11fc242886710ca1f5c83092450262048c2d4913d0b661a44ab58a5d031204144bb83170e8a051c77c4189a04e3becb338e3082470a3423f8409046a048c8088188846b2254ab5872b0779062620481230b4d05360a68d7300560fb424288691242454c6fe414d9ae208d40a6818907da11fc23284872c2a121443387d716e64912243c5690d2246a4965941d194d119601583ed2f8505360c483ed08fe11942439615090a219c3eb814d2dc9121e2b487290d2246a4c449a0c819f11fc2bc80cf2c291196279809100560fb423f96cd090e219c3eb918304de1614c7a922d0bae358c2d782f90c3a295a0c4c3ed08fe062436184652c2a121443387d72ee5119634891a9341e613a0c4c6ed02be13cc988809100560fb423f96cd090e219c3eb918304de16142eb81890c3a119425884af05f116162da9284846b35c411a865c85f34c3c31a423587da11fc2c290110d2200ac24293fd10ce09bc3eb9245026208d495f85d70d0e0be406295428ddb15a4a2784f301226492365c5730b1a3bfa361c02b2f8519761f68659890a195643387d70c41194e243886520c200ac02294df27ca5642322d6850a5118c6b42852c8b4f0fb423f85a71c560114ad0953a8c4304ec92245c78ae636ba2bccf3f1d7215e475a45b580566154c2f458580565bd4b668487120e04c4432826f20c208d495f997331d64afc2eb802b008a5644054824b02f64d8497a86d70bd108d611a8fd48adb15cc2988e34890315cc81944398ae636c220dc57320450f06ca08d2286e7122c43489212a3a348209bd51d1a4504061ee830a813b040404e8cb881cb59fc21c409d820202741e080e5001a04dccdb8e68826f5e4c17440e5801a510c6bc40038006001ca22409d820202741e040b3807e023c04f80b72b8202cc01380c72526244204ec09d33a23b5a059c1f9301e02ca04ec09d08fe004402f808f0a02237401f97932a82502cccc946b119242c404f831d03a6))) (q (ReplayFast.packedGroup 6 0x87c23f80110483510c6ba421f887a000ca3582a50cea087c6b698d11e29087e237847f0022017c0478003058a140410f80b52f3a098c0bd844d2a1e156423485f30a060d6a10fc0030cea63f4436913310ce1f5c23f8003058a51ac152808f1b6a004402f821f048266bc12b826f09120964226960d2e5e12e41fc933d2f9e4c3c25f873136050966152801100be023c162998d09120b7c22683e909720ef4109872b0e621a74986425790da44cc43387d723060b6c1288d548483359c98e8f0e843f21b489988670fae0b14aed8d5504a212ec16d420babba636a101c2c5331a099c4e941fd8cea36e20c4c23926c9048e0b5828d0e6a5c248bc8c432f4d03ce161832102126542074c0f324b1037e157947081bb095c73c40db88e211bc717409d80be48b4020808f257e63d4a0e92ff08d25ec403ac8f5063a0c8407487948007000c7a6407182d65a42023c4eb253d003614193188007331404e8075000601c4023841308fe00346f9926f068a6afa023c047082501c60018075013a3dfc03895ad008e1d2c6f34071a2b656b46fd802f0481000e03a809d0006104c8ad93d480930c5425886d4800701d400188c928d642c43a592c124de09bc14582e534d60b9c024915b020a01c407d8f5d12de25b4781836b06ca0fcc4c0896b0e4a0c52038c0711f2219b43c040719d9619b4ab98a19144e219c76f836b2fd501260fe833529a5011e8ad98a11d8d000e03a809d000662346fd8ded0e9600fc023993b01fa00b4238943102fa3982023c0fb005a49243e587cd08e250c40bd9ac11eba011c0b18741017a61f478d404788e250c40be8ea6800700fc00183ed01b6037c0248047050e5774c508dd1101a38da023c0471c75012601f8049050e4a54aee813101ba594c43788271c663b9c6e64049aade594c43387cd3582048a023c0452aea670c0178f3c8007036c06f8189041613b494a813103f6037c04684690be611bc336965310de209c434892110ce1f340df858d01fa000c0e48071039e0f1c197988f2d1a0124023952d06ee20b4bee82030c2106260c4820b805a55d471d4189807e6b04b2988691242567c237965310ce1f34091c0fd00063c64c3e8e1481bf00fc40c8de12ade3c1206eda832ca5036ed0990b1050e036c71780dd1e71036eab78e2a80eb01d409182b301b6027406f8ec70b1a03f496c95093279037e23f95ad08ae490c00980b72b5a104c216842f096212bc87891b101bd05360be97348247027403a80db0a7a37ec20d847f00223dfc0918dfd029a11c423f80111f1206243458368829b11fc008814c831306247ca414d9c7203eca9d950d0b162f04b0b904082473dfc091820b1bf611c40158f87029a15cc12c420ba8b61f5c4338145166a38ca0a6cb351f0d048e2998639029a048c44b81891f25053678c85330c72225c0a2c0c128b5036e03a80db2b5a265a06fd473246e0acc047846901be199c3459ade81b7036c69098a11a99036e06d8d210b8e03ec10f40db81b611fc0088db681b7051401680da828b14cc2388d14824748b402085970d16307c20a94470ea21c64ba384b928de497cafe81452b89036e69080fb29ba50c428282a502f619dc1058dba819f612c373407580ea14f2054d645014f12dc9d94075815202747bf8123087e036c0538075019e053414884870aad05362369034819f11fc0478357029a11bc1488569090e0ab40678671265e3c1a156c28d0e6a1912148c47f011e0d5c0a6802b0a62549414885af07825132148c691087108f690883232e71053625884af283a4bfc23485cd09e6145428e851b062e169c17c862f062a6b2c324965705e6272203ac3570056017c04797012a96232418e840f055a05ec2a48553029a5bcc11e853127fa121c32480751f2d08f622c846d227e3a920a6c46f0a62121c32c86711f25029e01580a706e6017c04786cb0906241c433886904de1f5c4909245026203ec0a68ee100e2010412594b5136e13ccc0f8469033a08f422690cd0b7a08a43028425349d05361b986cb0906219c3eb802b120e447c38a40a786e6017c04797010af251ac464831d081e08f42268291328a51f423486ad014e05321b9c46f2f450a462408906829b09bc5e5816b17a2145c14840db887e35cc0a680db06af48b4c7a86f50512175c23296df34a20c4206dc08f087e036c082835681b715a406d87290d2216143b94357811e11fc1ab84f308d2507420885af06e6683430e9613076510461ab808f09e611a4a0e96a10bfe1ca43488f191a9a362407e83050b660c64208830b0eca1ee4afe8adf15b20dac56b45b380be5b6a2d3c7290d2216142979a4f308213bcd724585896212bca0e92ff0b9a4b2a0a6c14d1ae9154e146873502d6264a2a4c05f011e12bc06384c3004e109ca8b446580820974d7b414d8b8e36bc0a683731b761524245414d8d2223dc0a68d88887f10fc21e84648a6319542414465a07e5414aa08ec8887f36dc21ec08f09da11a4a0e85fd09da017c047946b1192651422684b90aa64bfc39785288347257ccb484c282473dfc3038123034610f42bc843f1d96431c81a443f8082181c2bc802b00be023c23f846f0c8619b4c2896531d8a09bc14185730a923af4b668ecd0e5a102c0988465077a113486680270242232221ec1a3087a10fcc048f052306) (q (ReplayFast.packedGroup 6 0x3b021abc2bf0abd0cd6347946c865f4ca4d2c84550a4665ea195c45512450c5e63792bc832b164c27695cf0abe065489c84c500e260949bb4313800635aa17cc0f5049d0ba60be8e5a85c30a9c7a842df82a21aea16dcf430d063d42167c4f3059d03460e3968f01a10ac625693e285530ac41548416859f058c29642b986425812156c27f33890a5625488d681b745ac2f1805908a2111c04690b32d6a3c5c49f99fd21b257ac15c40038a7a000c23f80db00421e72148d78d1ed1093e0be97c481b7000c29e824f01b50a1e02c845120d65e3212ccf5904af051cce6424fa2d6178c02c845108fe00448359906848b12b426e41c5895a0c1407c81c4848345ac2f19906846b5a2ccde85d101cd085e146873508122f4411a81150aa612c410b423da6160c5425894fa81cf1144d50962b01ce0c6c2f6843a843f023c10f94b4842f10240b597091256310cc24831281b714f438f800281af114485982172d6903369ab802681771a7c645400ba0c2002a001ccc5000614f203ac6bd0009000e00180750c0e19ec05d80d701b608f403b80cd24761f5c43387d91c3224843ee8f9b04f600ac12084852fca122c22d846d0ad2162c4188e3301f638f4253925d3569090603a8003005609ec33d97e52fbd08f606d80cd00ea000c91d87d710ce00ac13d867b2fca122c2bf8e2a81b7035c00180750cf6023c06d80cd04f600ac91d93fd2d961f743ec87d708b645ec7cd8e1910ce1c1c309848b0b8a15a4b53823d245a20a425384af104200ac75480fb02764d1a06dc0cd047a000c03a867b24761f5c433848b005609ec9fe917b0e0e1f74899846d2d96035c48f8241048a4084a358e4701b5091603a80030cf61e3c0664241aeaa40aa11ec075000619eccc6909b1e31036e02f946b033249643a8859d237a44d451b856509ee31045e140d780ea000c33d8ec72b6a03366b880bb8a7a02ec2388045000601d433d95a4817737ec05d915b1d8e036c05d95df000601d433d858d237203f4436886f2266209c9348f5a8177036c11e80bb00be666418e90b128d65504046800300ea19ec162860708fe033406b9a9d188e1134a3f8004847b08f41208ef50bbe3b7a120c23d000601d433d858d237221bc413976333a23f5211ed5c101b701d40018607331a0b14a0582411d8d02ee29e80bb22b6036a10fd8d7070e4284a1c40db820a11fc03a860700060b1434d867b0f1902ee05d800300ea19eccd880db090a21948308f8324da37da05dc003058a087c05d823d1efd090603a8a05000508f6aa082e8843f01d4303800308fe0b1434d867b0405066e21084b30c0a066a0ffd2c326b50136026923a80eb01d429e41fd808602d20f4c61f13b501d603a8cc4832709cc65740759f1e000c03a847f0022064c03a8dfa83275374085cdfb054e3e42066c05f011e6664937946b21620c74abe80d7162e295a05dc08f007e15ea04ec503313101de16288cf053a663495c40759f1e017c00182c508fe004404e8077007e01d487c85d7257e0a54cc39973019a113424c867f250d01d600182c508fe0044085803f296a017c047819300ea11344af81e9283a12bc23484c32a9a4f1c05d41e9807e017c04780272a5e0a1c97481e9301d01d6085803f00be023c9ca802703fa54bca0e807508d107f601f94b5011e4ba4850909f03d3058c11e419380060b14133998d08fe004408585a9227a041407d8ab0821700fc0c94077813a01dc23f8003058a004404780410af50336866904b0bda08ac114831b0dae0a4c1884077813a087c00182c504ce663423f801100be01dc0ff80b528d66394bcf94a5278e161c0d5831b0216109cb50830d12ca273406689c480ef11fc008805f011e000c16281e9048207f403b846d30e2117479e41fd901e07f2120c2c52dea20f46d58241330907a623f801100be023c00182c508de19d412b807780ee507425884af08d2480428a851b0a3a1734318862f053255e4122844d209255340f44245811e507423484f3096248049ca82450bce1524908831d221d01de00182c504ce663402f808f04b211344af977f214611fc00893c709861aac35784ef2c1a11a412785690b4614c434e8076849f14a4bd387290c3a189418a824f17322e2c1b68b90850f10cc9ee802684b311fc00182c528d60916008994528fa428412286a9059e0aecb97829906320f5c39a816b05c1095e33a82c5107a095a10fc09d043e000ccc6847f002209042bf832a848307f478c85e52069087e001998d2c82543a0ffc47f0b5244f44e8409d813a028404e9541007e11fc008808f00060b14cc6826703fe087c1208259337e64a4176941d009204142ca869d11d90966a8c8ef8848311fc00886690cfa69f481585852809087ecc6803f08fe004404782c50cea087ccdf84ed32520bb4a0e80490b2a54bc34e9a45083a4b9cab18bbb17222e6c5de83851361087e33a95191d8507fe10f847f002255040ff421f813a000ccc68675043e4844a8788670ff654642df421fb31a0a94858867508de09bc8bf409d811e36d423f801100be000c162946b043e010404e85d7257e1574cb9947d089a12e462092870b9e09bc93382bb2d720f5c12c82412056095e23799851ad9090612b824084b311fc00886690cfa2524d3e42579ae25224a87421f88fe004421e821f2056) (ReplayFast.packedGroup 6 0x1d143728c510f1230ba31dc47d0112014425b9227188a18ec624415582aa47ea057c0af0d421a4cb1f96a90dde1bd67f687d320411bbe0578cc08d4318e4350963f089e647c34a95b9214e28e4810874520591a8678c8fed19ea40a407d8051124d02be31c916d0766648422a968934b200ec34997e12bd2125c2e984210ad212cc92a875d093a0ff4810902d329e4444a4b96811fda0a940578e988d2332046d78d93014f591425680fb0ad6029a321d8af00dd16ee27288888b47524c32185628a6b00841e044c78e2201ae8f3806a84fb333419b8ce6842f00aca18400baab61f743ea88ab20c211f4827800b279e1d0c34880ba831f09f435087dd0fb2205c70c983b2c92063a103d4330d41063e103818e81b3036410b8f19198a100607d86d11e990f66cc69724842f085c2368ec70d2651b21aecf590fa63f3210bc0d91e32140410e846d1d8e085c2d0840902d607ac0bd917901ea00cc23e94311989085ecb78033042e011407d835d1ffa1f4c92499f12065085e6818cdb19ca5fbc00680511a0e1f5434a88532cee4c0467e418f8066100206cc0d91d8e472401040d981b20f6410b803b02ca13cc0c7835b08aa5a24c8e91a70b765d1488d801d3065063e279818f0dde11b21ecc0d91e32140410e83d91d8e08f4279863902be062c38f91c90afe10f40a983052d5e500c23743d98066131c1ad8edf2d120f64d2c44c7af1a08f4279808902be062c8e4857f0aa610f4bf7800d02a60c1423287d50b46385cbb38b4708de131c29a8b4481b33c64280821d01b21bd410bc2170d3e0d6a37ac6f51c860d6c781991d0502457c77e46f582d61024bc6813b08da168422a9a59323a1bbc8bc81eb2fc258b45dc83e7184a64c47c940d99e32140410e86f506b65a24d2c85c5094e00cc06c8ede8deb472423646ef8076115492a46bb82c615fc35d888e8ddb08740018d708da300bc022825125ed1aee18a86d10dae5c7a2d3c417269211fa068c1850909000e0018dfb00f706cc31c80d10d861d2c07885a72b92577c66d8ce521f201ec68145a78e963354a5e8fa316661bb490c420b8aee5b82068c1b30c721d2c10580d1054e169c9e6991d1c8a06a415e89a68b4f577c2bf843d21f201ec2a940d18e963d32001cdfb0d7606cc31c80d10dde099c31c8003057a169c4e146ef81e23c643778e551e311bbe66a8fa301fa00bc9f492490ddb67c47dd432f9e3e2ccc79140d19daa0cbc01f8ed5325215fc78c863908e20a9c1f7881301f200d40a4830501a212a40b182bd167903460be80bf01a11b560be84808d774b0435d46cb81f20c1454746bb8d7652740d9810500923c647ad8a4519891b0e01f93bb0d7b0f049a484a88d7718e42368411806e424c9dd9ac12652647422a9a592d1208f42ef852721a2125c1af869505e6427420846a58082647c2279549097266b48f5469f88aa58f234ec44921ae004caa446978d1e4832348c17b2b9d1a0e22791eb0082647caa485d10932130c19185ed18b51a062738d928cff483c33ed94f05aa3d8233dc59f2ba919760c2865c8cef1a642f2c59f09da11548f59a59095e497c3a785e50abd19d6d158d808ce3163c4e8466d820a199e14e88cf12cd19760be8d348cb3113cce546558f925fd46b446538d2a5a1a323caf327262a52322c44f2ab9190e9df86a48c6b5fd43e493328c6312dc2bb8a468c43164cd31461d836615fc1f78149131627dc3e2904c830300b479a8f0f1ca203ec0c045e78b26070c8d29a628bcb44e407795ce815f014405745df91765ad21abc3570ac1171ebfa99a88b7f5f5c86e45b58cde17d4153805121ba191c3f2874310ae53e42af42bf8b425fec15f978103d5060605f813d33924c7c4484003800606022d9c00323c9169e0019aa88b1b000c340458b800623622c3c0030e8d161600196188aff000c7aa457b800636822bcc0031b3d15ce0018d308abb000c6d14559800633ba2abc0031fc9154e0018f768a93000c7d8453d80063ea2298c0031b3514b600190088a2f000c80c45058006405a26ec00319e112fe001900e8977000c7d544a980063972245c0031d2512260018e94890f000c727448580063a3a241c003192d12060018e7e88ff000c735447180063d1a237c0031ee511b60018f7488cb000c7bd445d80063de222dc0031fcd112e0018fe0887f000c793443d80063f8a21dc0031b1910e60018fde8837000c7ce44178006333a209c0031e250f5e0018f3286d3000c6bd421d9efe08741eb836888231d744e4436988220da46a040f1811a210401f991f089e5524369959d095e03c4261859328ba672c30d89e50b721a64aef925f278a1d3c38c81632b9e450cb8986e70f7510462088ee91bc232a402887d3243267c477e44119a824ca4b369a590a460fb2073d5972d165a542db80e733790f5e8ad83d687db6964c8e84552c5a28c451784d1099e25c4af88a3487af08741eb8d21190265bc6c980fb005a49243e487d307d90f5e10e969707ad0fb6bfa8dae87af364cd2c991d08aa58b49698dae843b0db41eb835a8417016401b808d2d16114411a85d104320874825820b08950f5e8ad83128783000c65f43b3b24238821c3c08d006e016422998c9070d0e1634a8fd286ef2104c8f803f2a920dcecb994a886db000c7b84369807e680c937435b8006)))) (q (q (ReplayFast.packedGroup 6 0xa9c2fa866f209e1854af082dd28ce458c3a44483ab9202940d985cf012608742df8559322a226444f885f211a413c3a18711095a055c15885110ad2138c27485630322120a308c5cf0b7e1844236859b333a0d0c1d28669014a06cc049821d0c323d0c280863906ee49bc858813104de3f04022847d011217d43888615113a386431f877d1ce118fe5bc8e688c330e1430c43438b36064427c815b0317062c1a143d9895a0f6230ccf8f014a06cc049821d0a021cf4cbe8f928c2316fc66245cf8366029400745bfb24211b2165c08d0595080e033820281cb098c07245b580821dd2211c4230f0d14ee0169416848b160c122449f88e64f9a230c44f0d3903fe16280fe879f118ccba43bfb3be00420d8c31b03610e0e27d95448623589400842fba0ae004217bd08100210bd6cf4801085c3640400842c3a0ca004215cc685002109f6048813b1a2202340998d35011e0614687426d8a4a2132116c4b134690896239922681eb0104d6440cf893a173a007c3831ae211b40078639019e1a0c112837b01ea08b42df95c919c908b6ae48cfc844b18e434182bd044a085c07a422588aa1f0c7a642178c721a0cae481eb0b7e33f207accd51f461f4c7dd40cfb24203d4067421183d632e40a2c05120fe1f8ca0f8d02819f648431c80cf041a084415e8217028a4afc97985d70b36010431c922d09da63d4b5f930f08d2008c112822d0c5623ac35a82e0842f18e415e8cf5245a13b4c7a930f042e11a2116c62f0e3a0d5c8719418842f32e415388ea842318e42cd8699091e113cc9082112b923d32108ccc109da32e40f585b51a0507ae018827c819f648406785d7257e1a3cd07814519e9033eadc80cf0c720af42cd8041089e0514276961729c60a7c13681eb10524ddcb4885c50ba21c1c38c81310c0a63ec23487dd0faa24b449a8f9b2fea0a9c31f86191f4907ae2769617245a010421281ea819f56e4c90859b0082113c66080cf245a13b4b0b85c5053e20a40f5c4af044a008c0fa84690d661bec95d996c828b57247da40dd94be596c52940cf99aa228c681400f88da35c4007838280af1bdc39b400f80ae1404020847d011218e40a2868303d60e1406785d705124afc349868729de037425384210e0e550c94d85f3210a127420497d32a7a525c2b4824b05720b0c08483e32d02079409893750a265bdc43b846120ba108c0078ce311223252106d657213a20a2067c057028a18e434181eb147e033a0f5c5010c721154b449a5906f641ac2ec85d1032b006c0cd4145b24203d651f8cc4819f051467240658b02275a02bc05700ca06547bf85d70bb218e402085a1041a0844a2780cf079e51b407a840905ea46d207ac5a1042e05ac8bc90f303d6254407a4217978208b2067c4150d2a033cc06821905fd0846212838c841b16842eb86390d06083410881f301e6458417b821705f6603485a9a1703ba222c260849f304a1afa10bc425092103cec2580f2832b015c0ca8f7f105201042d0922d095e085c112946d05e20bcc11592ad2faa0c420cac82900ae11f40118385032a1a4c34386cf0dee51b439d8cf5292e03ec1528e02832b3dfca3688290b4248b42578217004618e434183cf0329085e20496dd128a61648bc41958c7219242d096572c5a4694b538311044e0bd41df847d032a03ec10b86ff0a763e32188d2ad062257e44a643cf84de0a14116c231032b332c66397ef19750196b54999d2b721a542278065084a3dfc9bb819500e21bcc907422584524b141164065905256e4227999d0d2a5aa4020863900ca3dfc0ca84ed044a0afc114822d02d64b12032d99d0d2a56e44149657089e5aa42cd805700820a1417882f3079e08ac36b92ad062207b40f7831d06364a4caff8065041e253c7c943cf90523dfc112c1f5004648b40ca84af09da212c23440f581c2042202bc25f08aa020c07a804120d6015cd2c84a70c725a242e2995732b60dec377828508120f3cb568225058619a418183dd2d0204ec06a87f51f363e3c2fa86110e0e2f447bf46ef9f1e5f847c997ef1eb51b9613d85528d4336ec69b85a3895a160438583d88a17064427c85a2815f02bc6a04383815e3b1a19bc44f2c7e67ec24840d98d1e6672057c0d908da0e0c6b8847d015e0a9c285833704e623146624337866e32ba285c6390766142c33acc0f1efd142e78c931d0faa283c7fa40af815e3d32200c68f2fb10f662748b79271a142a1c1c46d324202bc1c183d90cea1004c908cc48ceb648451f8cae87b364841ec86750c77648464043d99aae572463c438381b235c41c18cf534563d221c1cf2119660cde01583d8809b679431c8e8b009a00cc19b8fb504e6572a19bccd1066e33da026cf371e42013465940af9ae211b406c80ae819f033c3df83830f810516028847d0112340c0a28cfc87fb113caa4842f0fe2435a0a2c5f5244d02be05783fd028a1a4cb54963f0dde65c46624145828a58fc33486951e3228fc3508d06828b0514cce87011e321bbc31d86e50cd665c4681470188fa18e42d28415062e0bfc18082a504de23147488cfc828b1a540a246ef981e3fd20a2c6691e321b9467281451ff91b9631d99710d43340c2fa82812f7118eecb88d0687fb02bc31c916d0766648422a9a5900761a4cbf095e9084258b492a83fd0c721d747c3863b1ede) (q (ReplayFast.packedGroup 6 0x2c0448d71042218e4227955d032e0132044c00b001e041401c8483052601ec31c85830112320c33780f9133667ec4bb408980f600e431c8145066e07aa005c039014a003c241829300f602246b882171e320134019800a8113003c082807b08fa022405d8c8318fe17d407c814b095a23849d040bb80f6029434d80bb19fd002e005893b0cd9120e01c81ad0526003c31c848309420ddc22a85ad08d264cc07385b30c3b19dcce545b380723ed2250cd71092f0a4c01c863906ee388407c81471e8a01449aa8fba890700e40d682930c7214041bb968934b245b42ec85d103350dde03d803919a90a4e01c800f0c72029434e82a709061b5438f82931ae20db401880f9028e0af44b4898b0c3a05941bb87e30fae026c7ed85b28527120c01c80a5001e18e434e82a70daa1c7c2808583092e175c15e89fb0b6216a429986d90e560a4c50086370f3e1ebc3da8a0313fe12844fb46d98a02052c0bc898a8dab0294342c639020a03e434242c1ae760b04368c32122cd120e01c869d0c72029415384828d7f01ec67a46b580f633f2352c1852e9d1a6e0a78583030a67bc9cf869b0fce472c9c4469b88fa061442799ee8c1f6ac44754497887a0c4c78c90dd029e418c36c44838d36183c31c901a86ef437436a93ce81a305f4068407bab92003c01c8ebb0d4a1b441bb95c9014a01ec01c8fb5014a01ec07e8067001e18e42c18105032e0d0c01c8fa3005a125a1bbc6d101fa1a9424186b50d7e03f40338039001e18e47a48583020a0ddc1a180391e323e8c01784968da3120c6b846bf8da23c6235ac0a50a021bb2352d5c90d3b00e42384685857a25a231fc147223e02be0c293eb0fb500e60578039198902be0578483aa6a120a148d1db2ac9081eb188f88831f063c7ac4055808a3b847ae9399040e3cea01cc067052200e4236837b1f1d00e623680af0906003c31f814f0b06097c01c968908aa1714835808332ae4ebc02a8f5b27e6582231fc0af090611b430cc45520d6010c7bf991d10e63e1a30ac70d22a10a462368291198a02bc2418f7f0c72696422a871f094e3da49cf83291f0e398427c80910d3e64cc234461188725d4c296429188da3314057848308aa6474148963d1f1d0a46303829111823e1a2e7c7db2396093a2dfc5bf193a4d0c67245bf814a1154c8e8e45035226ba2ddc031268514d6227842b085e507428a801508d110c6825969508610dce227954906e610ba218d9730861125ea07822e815f35c49608d711f1e02bc241849721620a2c1c38f5a892f02943768f7e8907003c76344158afe0e1e2c1892905610c5698583150dae54ba1adcaf70c122bea1a1c97d065725c4246897683bb05e46c3896082b3665c7b040af82b202ba0cbc6a50d0502be057819703ba31ec96090b10516003c654821d995e160c68181c519b50776280968934b21b4ccb9869f0bb5065e05783c1032e52841894197801e0c4cc45857f06b6104c2c181c50aa503668e78cb1077102be0528d710dda0db46608063a9420caa007c1b3014a065c0d980a500c602bc050800e815f18e410e80a5036602bc15e838700ce077406c803f04ce48c41a18f4b027e39c21a1c2a706850e1e03183870142173a1c3c483070e18e40528415036602bc0ee8501007e0ddc9188c91329232f21c3c0a5082a06cc0578063319218e41c392af2652077428080d92d12696422a86290c4618b4210997b08021b143ae81e1329e3994ca48f6e8907036466180a500c606cc057841501b207742808639255e4ca4b449a5908aa18a4311862d084265ec20086c503c21d74ca78f8c882b105410e95c908e1105629a821d8366029410e874b001d087603181b3014a4b0405741dd814a06cc10e81978126003a031c197014a06cc2e78093043a11b40ee80d9007e48c403185010c720ddc18b90332b920b7616e8fa480c7173c236874b032e00fc91880a50366024c10e8501011a077406c863906ee018c18b8f6b1f2a16ec819431799ce327cca48cfe82cf059ca4d419788da173c9378131007e48c41d280a50366024c10e85f50a02077406c80890c720ddc18b8483082a3d647dd819724d9120e2418cd4862f18e423685cf014a06cc049821d0a020ddc858826f007e48c41d285f5011a077406c80890e9633140318317082b2c3c7b443179eb240dc2c0980701e7227c84682b080c7169420a8695062e0bfc079831f047e5f3c03142ddb29239ca0eecf8f014a06cc2e78093043a11b49579329006e69ec7e782dd0bea09bc098846d01b218e4b449a5908aa45b42e285d90432129c21091e101c61b9c39f8083092e077433486990c261eec44c889f0e86217c846904f24fe3eea16ec74b0655036605286390b7e173c16e86112d52028413380d9054e0af46628343b31a270a06cc0a50366173c049821d05ba1844b5498d51e8603647a8870f0b0216fc1a18cb902ae39c42568b79271a144a308c6112b9216fc1e046118b7e173c16e8611008a02940d98093043a185430c815b264a11c230cd2c108fd18563088b79171e1f3c90c8611a582105a16ec5bf0c220b7430a95c9198d185605281b30b9e024c10e85bf06860e9493781312b92120e66d99150e22227c8468fcb09d2327216ec6110366173c2df8533090615fc0b380a304de0f0493687e30fd206fc89988ab0aa6) (ReplayFast.packedGroup 6 0x517423481a90a2a14745954215b4b2129ca8a82150526160c12f42939e424a347cf425f826a0ca42748b931e3d0966a8a81ad34b2129c22a8147223e18fc3ed8e6f211a64244508f51279639b2057c059019a00e4057817d04b2034c018863f18564d0c6698cd10c8a333212cc05900720334057825f0d1a034c12c848f089e00c42df425f8d1a034c149844f04bd0a4e0be803118564d0c670425f891e09662b480f90b9e447a057c259028e02bc649425984b21a3412f911f0c7e1f5464d99cb089e5fd464a425f936e02ba12cc105012605c428180af1932160c60784ad01f2447c53f8c9b0fb6166484693cb1945095e248824f8d1216aa120d9b91935033601c805900060904d2c8455094e093c07380cd0a0203e401886191cea0f2c7d340cd83f6024c00180a5028e05c412b817d04b203347dc425984be26148b4808284af000c0668e9c849f01641209a59094e000c8b680f90062447c31f87d91c325974c8e8ea48483000c042813502fa09049448cc8810b4cc4042424188b222da11ace9d269233e20ddce9d19f2034e09a80af805660f2042c0032c72328201cc059007202bc048968934b2545404280d30ba208b47da40d3ad126964369809122da13cc3fc408583760212057c03900b2000cd2c80af01ce06ec88f863f0faa034c30c8fbf2fea3e9a069c091204a02f60a2907c815f016422a8091000618fcc99907d20690216280916c807300e404280592a6a06ec07c863f015e1a3466a40afa23e1f5442987dd1f36010404880af089e33d491684f308d217cc30080bd0b2604a4c16822d142902f667191b129ee12d4c4340afa23e1f6c8e587d91c32051c0188041085a123c253856901a6072405e817b1982148c3a04085800654d46644039815e18fc01c805901f254d40428cc3198204a604881651142070a042c10501260214150896680730414049803901f2199a01cc059046a03e434681050b06053c109817b2bca1f6c84691cb0fb238640488093006212b4a5b8ddb0a26138c05e870708d204a401c94c90c0233ac560423585020332057c059000603e408281eb048209340b29809028e447c05780990faa08d453c424d80063ce467c82812a1909060018147061e09042bb818504250906001830f028e026410b87d5012608d41508abe846b113ca868ce92fea340210bc0032055084e8818098831f063c79e41eb800666e468241e9800628fc6804145b2e64eaa02cc0590aa5025e21b885910c6137a02cc097028a01640f4847f0f3a00c49a1841a83d35f9c01881e90879016604b81450006084c02c85490a7a1e7488f922d08361f54599885329ee679c25d4059828e447c3ea87db2396673402c81eb001e48b4429843d29ee12d4d3f846e83d7000c0f584be80b3097c048823506da48b4279845100b2111cb1d84992399084e04b81bb83f603360a7858301f2447c25685070fb6472c84681cf03920ac49e58513064e0c1c0c190ee812f11c40a2803b0062025c066978d037607a69a184a88377051c88f87db239667343ec8e190fba3e6c07c843f090210e4225828102fa671c12784ed116e129c2b4845f142903360a280970b06033400781e9065252dc24381bb09c60a0410840cd88a245ac1208501007610c406641e98b063cc424040cd800607a424440978062051404880cd2f1a003c1098585012e1f543ec906103d638642798165087a4f640bd8741017a031407c814701a6129ca7d96830a561b3439695c50b5d084e049857f05060a8478c80f9262503360a280cd001e161421e8213042d0336018943f0fb238640a780910076114402c916b019a616c2f181f924c6009a066d59d0199085e018943f0faa2174352846e842713e4108c14f0a02579402787d502f6214c46594f7274a16c20f5c85320c2184421c84f910d507a60be80030b060ca41bf845b100e0be4cde41bb89022ccc242419389124d0c22d4145aa6a0f0203dcddb017a00e6280858302f207241ce969c801f1174001c00f00063b1a005c00b13f61664ae3400b93f627dc2cc841c800700e431c80a508da000c22a82bd0f860512001c00b00f602940c9800319e9064e007810500f600e431c80a50b060ddc15380f900021ad41a186731a0e0af42cc8ad4800312b40a580f93296000405d404db4b25a24369808d006765cc0cd400b9ae2002c149814503260dec019804d1ed1064e0a282a7014a003c01c8684828b00e47a6404d814a002c149800f0072013403d8639323e12e40a282a701ce113c979991f0c1e58fc248854b08d20af40c981e8828b06b4109968919a901366b886390526002c0269a5906f638842538497028a00ce86e8f190fc600cc13987d7304d051601881471fea02ee07c967a809b18e400780390526002c082804d01761ad42bb818533de1a6c3f187e70d7e1f5c8e589b3263a3c642eb922d31ea694412c40bb80f600e4669808996663332026c44f2c7e124434784610b5614d42e985cd0c36427c900846906360c7c91981bb083e23c2005cd71009a0a4c00596890b8a11542418039001e18e4451808901ce02ec30e9028817764748b64089ad1217144519a590da61404259849930a609347b5404d8526002cb4485c5090618e47108d711146013486e87e72396095c819404d9fee0614cf781471371002e149807b0072))) (q (ReplayFast.packedGroup 6 0x34407c80e130f604dc2bf843d110e11ba09bc485090e120418284b717050386a4e857f05262a3c070952f21a21c4c1af84c115220aa40b483650f522a4a070c68b0a46149c1ff8359055101ce3a5949d047a00dc84999b5279a4ca404680a509da67f4a2e81372abe0d7c3009933348a54bc90787130a5203e4156973b00e607e40709278855b15fc05284a902fa0aa435198670aaa2c1459284650ede1da457642a9951e2a8c1b88a90834f068c0d38128852716bc54d85770b1e145a0d3c6c300b1068ea8a80590252041434684952cee5af43a580a5007e49bcc879a452776148c0d4952f0e26130472280f902d32a8454b84cb153104a6094951502d104de3459447358a46b409b919c812f12dc04b413781de069c26282a9304904a602c803901f204a464185790d1a00b42bc91e92b3e36c43e499cb2fea113c6ca412980720c4c01c80f9020a0164052868d025204dc22799cb0352197454a41378072016409b8c7d269234ba09bc137166631fc9a48d34826f5fd43e4959f190104a63468129026e35a432c809109e611a4301868d089e123ca329549295e004c0208713088e65ac0d14137812213cc273805108d2180c2c988a1226e5fd440087c90e72483cb09922d08660a8401482c723ae0ab463c4129826e04a40eec09109e611a4300844f045a5a0caa4842b0e420104389412998fa04a407e838b1b2104de09484e680b304dc02c8fb4826f016409b847081b7036cbc640cd819a105a09bc059026e0774149804d054f1154249824f237d0a4ed2c96890da612cc25385c508aa4abc1379329026206b4c9c91bf092617cc2cc86691ea23f04309825fa2b24f2a0eec059026e3f0408280f903ba06b412f95c11e861c444c082858dee16d212fd26f02620874a5e93531f75077607c8105035a000c0ee8cd72692052c2568e7520fa0e1c7a18161028a29ea0eecdc903ba3d42122c7510b320a1210ec03f108269bcaa441dd820a160c66a80fd04be0d0a09bc05900c700e46c040598072016409b836d0006018ca8a8daa826f016401c8003026e154c03195151b7904de02c8039026e0774c45857f0e96160c0e2841283bb00e402c813702d1061e9a893d882d300e41894137826e018e3a58062826f000ca8a8db880b301647c08059007204dc2bc855901fa160c405848b2a0e15fc0a884ad2b3e1f2c3e791cf0f9a472c28982df01aa481c384870f0d8104de02c8137127604143a590b10516331c7ae926f026200b492487cf0596472c4c0920706d60df44b6896b287a0c2a09bc059007202ee2c18c8301fa202c69c8091000636f40528105026e0d0c0a584ad00021f2c3e78db1239e472c43199fd20fa144cade9207048a05ec3c184b50cb642a46df405980b200e405d868d02d2061c3a5803f020a027c849849502620a2c1658cc10ad203f4016939912fa260492486090f9e25e48e5930b039e25ac3c1837d02b1061e01c8d6d02d300e405d868d02d21d2c01f8105013e424c24a813105160b2c10e80fd273209644c041698072061c0b481dc850b6684947846310b614e42b141dd81f2041405d81dd095a03e42c1868d172e0d0c63a809109f241f4300825f190e1d442cc840b0f7a157c57f849922e1097e256814b01f2160c38593cb10f221ec3c4966482d3061c01c80bb01fa04140ee8169050a010407e80450b061a34153825f089e5524c8484210525097e07e858304be12b42cc990915fe109458942a7850a1a3423b82a705261d442cc840b33421efc23186db0abe12d404b42a78c064bb2149c34312ce182c306897907a226020b4c0390176160c0c380fd020a1a34149844f091e64241a1890f33fa05a430085e331c2197a0b4c44f02d253b4675835a852700b407e8583101649243e791cb052634bc12f95bd09f21d442cc9410852700b407e92490f92214c830858306861a349839067294e118c3018601054a177446587f7249e53b46758287930218244bc425f9b32052c256959f10fa4f2a12cc7110e1605620c3c03904be31fc12c818684bf00e407e8045329635ba12cc1850b06217424f8c7d089e4f4205dc0bb01a602343a5803f013e424c1458173042b41f40a281b984b654ba069c0031b7102ee00180bb1b5633e481280cd807e20ec9cc40bb8006160c057874b007e027c8498131051602ec9cc8cb7038a337205dc5831e7a07147ac40af800636cccff8c8480b300e402c83c106da160c07e810512ee25c40a584ad2b3e16c44b987cb0d1610948e7897d037225e202cc00309ba15ec25f858301fa000c02c880b09110166a83841480ab00c40a380ba807300e47a7803900b202bc02a82872a2a000c801991d166640e202ac03900aa034c6814055815e033402c8039042a1a3402a8ce7166659dc67f405580564ccc3e480552fea3daa02ac02b26661f2442980fd23d23fdc751930729ee02443018601096a08b4c438bc3351a015210ac0031a12400c07e802b23d24ccccf89038819b02bc02c8039089e041449d8653321e000c68490450056163c8f48af50b2640e2057c03900b202bca8a8003207d01ee70c91cb00f502be01c8f81007266e4663403980b2033401c80af2d126964a8a81ad04b208542e8822d02fa30ac7da421580b200e406680af04b205f409a9515035a1154d2c80a5042a5f347a8858f3266) (q (ReplayFast.packedGroup 6 0x15a42c78cfb1fe600b49a4822f02d23a7a02cc0591f09068e01f808d01f2113c420954932121b4c25384b309361264c9c8445088e087484e865700862be42b3856902f6069c40388050346473c830814b1435069e0e481cd026256fc8f941a390122484acf8cc0830f0b1422a8dc922da5704652414d8092013c01c80f9006e061c08288df1b9267f40a68583029612b44bb896112e605c4a7684f913021c2c6dd8031247201ee13d87d90fb601ec4b3414d9b925bac0a6418781f25a24d2c84550b8a1b4c253990909661264c2981870b06052c094814b0b0603e46bb8f6f247209eca5b87d50fb6117c83091cb116a419c16881ce830f638c0a6c0f91ada3e1491c91012ab1016633c8342809300e407c803700b20124937813106da160c25681370afe6c2435e404980920166027803901f200dc02c836d0b06052c2568b97026e15fcd8484a880b303e4001879d06da160c0a584ad026e15fc02c897712c216c43b3875113060d444b6839d12ce033613d831280b30db42c180f9172e12b40a580a500b205c42b99169132a2664a5b96b30b62138c9d1405986da13e421e831304f60842027c039009e3e040008f88809f00e407c8037009e041406680591efa160c0a584ad172e04dc7ac9b091cbd016601b80f90072013c0828059019a00040318001007e03e422788412a921b4ccb984b30bb61264223804326aa4d1409881490fca56fc490959f19b1033607c8059019a036c0a6868119fa65c47fa414d9fd6369467980513475036eb1f844f04ad033607c80590aee00044bb85ab0d1258fc031cb331fd901662d489770aee160c296404f8072013c15380db08de00045998438809f00e40279a592d121b4c259849930a61a0431f8f86809f11bc000863f0a6100e601b82c5014a00e4082804f00b20334046806301f202949cb81a9029a4d24b9a8962829b03e467f8c9f0aee6812066c059009e00e408280f9019a164c6e489770b1e3e52066c03900b2331c1038d7280b3013c01c8105006e0b140528059011a0534031c4ed0b264e5c45088012a5e1b34046945d0c0267f42c984ed00c6210c0668738829b4e5c05281a901f2053202cc04f0072041407c80590b2637244bb858f1f25016601c8037014a013c08280f900b206a40a6ce4512c5016607c88df058a13cc23480590d02051c13d896112ce059414f4059ac7e192c230404f809e00e4361404f807201261e09535062500e60c387c7030e03e401b82c5014a00e4b449a5908aa12bc450804f01121d5c92f89308073061c01c80f9006e0164024814d166636bc2dd8ea2829b03e46ca8ff71d0e051c105404988aa6964b44809109e611a4024993280b369642539689014a614cbc6805921b21ec40d4814d1215061e01c85528113164c276918d2b9d01262e8822c807300e43e3803901f2029402484ed0b26013cb449a5908aa1b4c25788a126b2243cb5991690ac1013e2c9959708a6022461f945d267a194448791692b9d012601c80372d12696422a84af030e01245998daf028e09ec722804e8093029401c80f900925a2422a9a59095e061c0d481a305d224920d1da5928ca0fb20c3c09109e611a4301925f32650126acb985308a6178cd2c822d21b2243a01cc0f9006e00e40d180db009212a421e817d026644dc0c3858f08c90126046945d0c0267f445080488347036c2378b33087900e601c879d087a03e489b8313028e48e43ed84652396556201cc79d08de2ccc01c416989f2682209bc3ef2ed904a61fa870b10f10226acb864b187d016604884f308d20b14229959700b25f343258165187e03fc14f91f3083a148c5e6405988a6614ccb3895f277a11aa01cc63f087500de02c80370072022400180dd19ae15240d6802d269239d40b181291f7e164c83e81c3095e4f142dc88410c6a3e9a094c00301ba335c0168549014a49c40788fa681bb000c2a49329279a04c473a966d1f4e64744428fbe8113029402c80370072037404481ad28ba1804cfe84ed272e169c11685932a5e4ddc031920f0d9a210c066c6892e26450c3739746811300dc01c80dd00b20224c5b80a50352041407c80cd026e0614094859f2b8e1074549413799a64d2473741298aee061454d4089806e037407c8039019a01640448163035a028c14d922d09e611a4300822d0b8246c2044d5df03ba0222070cceb2165022619780351e9647a404440cd819a12ea06ec05900721f1c01b847080c705b4aef93910a5d0126a9781632a6e5c7c2ca93912b7e483a01cc063006f016401b8039011a03842768129026e1d2ca4e93970b2659dc07c81052d7a11a401f804921626914bae825b05e20bcca9791a512ee03744b5897f12ca0f342c79878826f04a401f9ac10006137407e8105269212240b192950d760f5a094c003323a1172070c039006e016400180a501c21d2ca4e8105272e06a4001804924de04c40949399315205f475241298006340465b8cdd030a1b2a070c74b0822117201cc03700b200e403980030af664746428105005a000c2bd991d190a03f42c993330f925fd46cb844f15ea194c2c78dc081a32ccc6cb4073800636cc0c280a501f201cc1c58c8480e736cc2bd9a5908aa3884b168d97096e191c4468b84806f016409481a3034e52742bf803721264f34994874b014a66d411e80730352) (ReplayFast.packedGroup 6 0x5c4c3d095ce80f300dc01c8169009a002c9e69329026259b400683ef058a000c05281a9035a26b42e4899e801b000c73e8fd1017e2c0cc8e8f588017003401b8039009a002c2a2800311d23322006c03901a5002e00580bd001a002c0268169007200dc1628003014a05bc0e184a700f2051c07883ef01c204a475680f902fa29b4b898a76825300dc01c8169009a002c00680790a8a051c0b786210e0e02643ee8f9b2d1211542e297b5339503860b782c50b920382078ce7d1eba03e491c80310fb23864b2e40798006362c1f781f8801701340b48039006e000c005800d00f203c42a28129205e3d742c195e522025d8a094cd8702f214cc04c87db239604a41f780f914e229dc0e3968908aa0bbc0bd93ef343d04a67ec8583238203e40ac8a7e81e336f46d581a31b1501e601b804d000600e40b4800b001a01e42a2809120fa164c27c814701e23d7407c803107de026c3ed91cb038e05ecae785610df65a24d2c85b91e2d03c6001804d007200dc0b4800b001a01e40a38545012241f42f980990fba3e6cb4484550b8a49dcce54079812241f407c80790b1e370407384550bca64ca03ccdbd1b1609e42c982c53579003601c8003001a01262bb8f8a801b013401b80490a8a03e40064049809a05a401c80370006362c6d9814919be039c6cb400b8016160c280804d02d200e401b82c50b92052c0bc8049133226442cc91f28093000c0008f59034640e2005c04d007200dc16280030b92002c7ec81791b0e0fbc4c8400d828e084c04c81850fb63d648e59762801705a40268037001664742bb82c50b9201247ac400b806e0b1402685c9014a00e41608169001a164c005955d144a01e416689d0801b01340b48039006e000c052888d00f606147ac8db320720fbcb8d9101001901ee16289b50b3e47cc9ed404d81e201ec05e81690072000c026810b846a425475440bd8072000c371817102d2029407c934b017a041c22a8a78820f1b8c0b8934b22d25a24d2c84550da610842d684b30932159c2b085990da21d7a05ec0a50072000c3718171035206b44c2407b81e200e4048810700f663e410a407b817a041c0788169007200dc00180f90df201ec1f4810b26960ea44b3812b0b0612b44bb81cf0b32201c3eb94851b7a04a46e0412ba05e09ec6d5407b800600e407886f901f202f408384f902d200dc085934b12de0fd4815858312ee16646868dc1208a00b403d9440817b041c01c8105012203c405e81688217024405ec0bd34b1041e078803900063e0c0008f8a81e305a4083816d007200dc16280a5021613b42c9862103861cb41ab849901e204aa085c10b020e05b49948105000600e407c8183814a06a40d68962821705a4083816d26520414001803901f200dc162867b1f2e0fd42c7810b0b262b9c8a78182821705a433d810702da00dc16280a50216453cd1397190e820e4c00b94ea821700dc0018039020e05a40b6932901f219ec7cb83f5020a0b1405282bd02162b42095c4ed0b260d5c04492fd2271041e095810707d205a401c800301f2069c6de8ead00624d0c74090030c8a40e20d3c003007204ac09980f9020e0fa401b81f924721f6c8e581c702fa08f2095c10702d200e401b82c5000613cc0b2867b229e48f4c2e818301f204aa0c1c67b02ca13cc048859320fa18840e183570e660e5c24c91392e2a04b422785b9044504ae8a7816509e614041b180a52ec2689c095874106aa0e4c1cb8391083e0d040eb88cf15962a345668acf0d6e060c46a410782d200e401b8003014a041c6de803101f2069c756817d2686400c22780e7020a258caae81a8834f36f40a3867b034e0fd48224107820e073401b850102d200e410581dc847b000c731420b81f2000cb3b8669041609ec88f803111d21f6470c821102fa22a4b2e845f094e33b2108d91d1941082e0018d3b2692647464241dd800600e409980f9006e0fac1fa80a5035206b40ee4207800604cc07c8d3b041636ca0eec363058a02944b189850582269c16489a5075e0e741da89a91356231c4de41cd820e05a401c8037058a000c05280f903ba07320fcc003026603e469d817d038e201c40287fb20c2451c13a41dd8b2613b4478896f2cee5574234810522d2114c7059a3d2d664dda0e6c133035a071c40388050fae48e469d90bd1b6506b60be81851d4904ce0a381331a75041e0b48039006e000c05280f9035a0fd433d8dc1028e059416289612e460b04083898b068e29aa0d6c039006e03e40d38147058a02944b782c1162a27da0d3c1651321068e0a8858301f212b409b404987de01220c3d095091105a601c800e829b0964c8d40ff8c9611a2024c2c50091038616280ff22e902ee248824f0925018e031902080b3101c1a6404f858a032c33c831314c2290413d84d92a1a0f02024c29f01fe278201cc03701f200e4027804900b202ec07081871b92052c7ca85891012340c4908ed881c3012401c8f8081770164024804f007203e401b8f81029605346e480e10b1202eccdc8d0a829b052c22a990901c216247ca40e1900e1f5ca428d7280b3154c024c04f007203e401b8049029a0234cfe8187020a01642c1814b095a2e5c09b8dc912e604a47b080e114fe058475540e1b2e653b40d1816901c1068eae08f6082d31094143834280b3068c07c8dc900b2))))) (q (q (q (ReplayFast.packedGroup 6 0xdc024800b0006042a005c001006e01540248073011a002c0288001006e01e4024c055009a00040058049317205ca024c05500165284046804d026200dc000816d01ba0204957804909da1544b3b40498016000401b804d026201540b68081000602940d481ad009201ea040c003091215fc07c817d017e0fbc0e388070f9a61f487c83d680ab013401b8001001605c40b7873500aa041407c8073010213b49bb88df3249020e34996ee8103000401b805500f3000c07c8105030501ce00184892692137202ac001009a05c401b807334b2039c253991d0006081c02a8ea50b763fe2039c001006e000c2bd871f0062064a026d26f00990146276859305da11a2026c003006e01cc000813300a2013403c9095010901e600181ba80e7000401b80030266014403c80a508aa01cc09980f9020e29e203cc003030e12fa028c11300a2002c01b800100065a2422a8079026601ca03cc6210c4e672a039c0370002000c05281a9035a2ca2028c0370002000c2bd813301f200c40c9871f269501360018d3b212a36aa01bc001001617ec00882b9006e0234234803f00a249bc0268173001a0a5cc85952f2a9202f4a3040518bf6023423482b909da0034d17952e801b126c006404d8bf60234234851905c100de0058001009a05c42818051006e04140398443010201e41704081857217ec0068499094664e201bc0110bf600dc22a891932710146052800103520134281817100160204082805101f229b2040c011057217eca6180372a2a00ecb44845506f6696435795a901560bd424d90c51bbe11a4a30829906c2006c04083ba80f3238c2fd84690a965442039cdc90021018ed74846880a305f40c2865d04823a5a026c00b00220ae4b3b800b014a00040288079020a004415c85fb0352020c0b78063083a0b84b1f81b708d259ac278804d0c5d018e15c85fb088602b438e8063002a02bc05e82f7086601cc290890c817b56a4055945e815f004422795490a420bd2031c5fb08d259ac03184ef0a360702056c5fb057218bc2e685d3240214bc21282c28107029400081a90016004415c85fb0e6a18bcb1f95a901563914472957080f3004415c920c80e70ae486182e527d9018e15c85fb08d259ac1e7851b2fd20bd2028c00b0bf6004415c8001014a1154d2c82f53396148c28a81a900a1013602695a880a311a448c827d124901363b083cf063e43c2000c00b009a00fcbdb80010006014403180f91992085c001959f1ebe160c256814b0f961f3c8e787cd2396144c06a837d240d018e028800b009a00fcbdb800101220294a5094c3001e0decb449a5908aa4abc01b85d30c4618a4316842132f61274c9c85ab057a018c03982370106099485282ef063249aa039d73b20e61724061406380063ee47df9a011f4d01469cb804d80a2000402680d303d6085a028c05109f2000c000804d00160244082806320fa164cbe58593283a03449bb94052de61894b0982c680a300040268073015a03e403c8003028e02f4028935503d2409203cc04d000201cc03c800b014a113cc8f837300261124057846309f64ea495394af064665cc2f640af889e647c1b980130892257c04884690bfe17f4c4a832306360c7cd5d84c3035e1aac24c85e9025e1b9ca578179072a0e8430d87b90b56123a056c003015e36aa039c001009a01cc00580f9015a13cc04880d1017a01442798003012211a4a0e96a1028e5bcc9aa8d0123ee3d62068d925257d02f60018ce91ff244ec8f440ad801600040268079089e4bccb5585ff000603e40828073014a647ca0e842d2d4210ac009818f2de64e9c3118449030a12f45469a5b312901e6001857b09ba58c4282404d80160004048804d001e5a2422a907d0c36124a031c001001d01360008003009a018cd2c84a700aa3e2a031c0030a0a2ccc38f845a809b0004001857b1b66388406840018122002c2fd82b908d213ec2798c6b000100e61fc8432801b550c38b84b28003002c2fd809108d2138c0268583296e002c99f85fb012211a427d84f3009a00e40a8800d0002160c15c8c7f115a18bc38380631b224c1c3e48877045e144c014889a80c70ae400885fb0c5e550ca57404d80720d8c00585fb012211a427984e3267e00340268da519e622b401582f704de0a42026c00b0aee061402688051b0e6732026c47b0572418442e80ad0a8e0a943a193ec807300e400585fb012211a427984fb267e0b842d580011eb21cac1fc94c68073002c2fd8011012211a4279933f01b6018a01bd68934b2174c259400d8bf600444569688801700e4001903f001a00dc01c800b0346085a006c04d00720382005c037058a05a402680790072003400580f107de03e408280a52cee25bc05e86988253000c66440f1800633749a48e7c80f300e40058003035a02940d4800d1345002e0068169001602340268039006e0b14279816300f218842f380f9020a03841f780f1029229da078c1c30b261f143cb87ab0abe672c227913881c3000c7af4079801a002c0268169006e0b1405280f9020a01e41f7814902c629dc20e87c52376167c23582cf14fe29f4b0f84cf150d01e6001800d007203e40268cdd07163d62006c0a5006e0b140b4804d00164f3403c967700721a6405e9329026259b400683ef00ce000c108817d135a45a407c896e817b) (q (ReplayFast.packedGroup 6 0x166c2d28469089e02f417b8091001a01e2048d1730756008a03cc073002216942cd82b9089e17ec05e82f7015a11542d0843300d6005c1889a5d33c22c8c896812680e700442d282b90b36113c2fd80bd05ee11542d0933701860a34a2f802384c2678200dc00505c20014161801b01c2001400880010b4a166c2d085fb057218bca30844f08aa1094ad480ab23ea1d8435784c10046078403c40239236024422088ff223a240a00dc0e1000a004400085a50b36168415c85fb0c5e175ca30869f321e5944061828d2b5210943b086af098202440118015003601cc696891a81c300142fd8011057200042cd85a501a318bcb1f8085ab5202acd5c406d8022635415c946d1fa6667404685fb0dee4394888806d00c60bdc918815b31920a3c00b80c9024e01ac4018084807b00f422140c9b5261eb2056c39f106a0c42042c331062101aea2f866100d501e64a080c880d70c8418c806a80e705dc0488469023a009a01ec723057217ec3c886e706226974cb140058002001401e8079230a456c1d280730b3640a439e8f5d20821c3ccbc40738002001403c80e1230a032c8ad8073074a1cf401e8f5d007e48c493780ad01a20c5c071808481c3456c070916c81c70004071870f0b020fc4bff40e3a0761f4c80240e1a16249bcb448455237e086407140d1a2b646141d2873d24de02343a5868d2a2a3e5424a80c303c26ae4ca740cbacae4274a9740ada04640c474d92a11fdd01ce039963e810b0b747de40798aa600f6002800108da00f403c80ad281501e603c8005007a000423683a5062a456c10e926f05960214a97940b0d1a125400091852cae58b409881df1e32032c3888305182a2b7c2698c0c81973d6404cd1fb1ed10216858826f24de456c1d282cb22da00fc9189185011a171438990d1213a13fc234940b0be61a340618495357215a40f0994f1ec21c44079861680f300f4000800528ae001401e800108da0e9418a926f22b60b2c8b6918500f202b413382db1e8667944df8f2080f3001401e800108da0e9418a915b043a49bc165916d007e48c48c280852a5e42cccc384a72cae026403c84950d1a099c16d8f4333ca26fa03cc0010ad207842468079329e1d840618fb4813306046594085800a0004236915b007a45b410e926f074a0b2c01f9231230a023484e940b0d1a030c24a9ab90ad20784ca78079a04e3a7ccaf8ff280d704240f2403d88da001400091850e9600f485f9a0b2b8248c440c826f02623dfc7a6806b1cc201e4c9084e90e2212b405f851110f6386429d8cc480f313a438884ad017e144443b905d11223e1a035cf610e1619e42c08e5909d2143c43a887b08aa38645bc8cba809f5d74d6584688043456c00040058042013c236800501960002010c0211b6d013e236800500020084c908cc68093113cadc402180020014236804f015a03440248d7100f200ac03580211efe48ec3ed908d0fb224843ea885304f6543404299f71cc1021601590011d5611dca419217028613a426894aa804300847a8406b8056011400080ad0d120914035827b247654343ec87db1fda3a14490908d098e479c5158fcc80d700ac7348f9f010a60643ec87db12424234035407988da0014068800132420124056804f1ae2335403c8cc104f604ec385858101321f743ed8f9b211a498493a4079800264846658001324201e465e40db93a2275426a84cf09b627344e796b312c90126000800508da013c06d804901c1008673880211f69038606d800508da03440009921009e113c0738cc101c23242073d909199503862c08b8881b70014000846d01a264846408001089e642402786a11b4d0346000800508da013c06080d1009200040569921197248e43ea97f519790346000800508da0304c9094d501a2195490c40d1800a11b431d800081970114027856c818311b4cb78000809f166c048819109f2524ccfe91e330d6013c00b837301d502b6346999c80eb2dec245403b8d56600a010c1430e16160476d4005800a3e24010803b000a36dc03a8c0f205101d600085a1015a416c753403b800a40cc002802100ea36dc01d80c1198e12dc22a956134b103060008ce72392303c7f7403b800200ec6814075aa2a340a010c553000b3e1c0028d7100ea008491d87d510a659147b44021818235c400280750042000466291c90ce900860008021078248ec3ea976f087901d60608f4c809f16840564005818235c400280011f7609ec118803b198500160028c0f1ae100160028001018235c4027807524761f5483094f11efe16840568e6080eb000401d8cc4809f00040278fb50b4202b4bbd404f800200ec66a4005818211c406080d1019600142ba8001007619e447f807514ae0f04101820d28ca013a068c00108da113ca5c403b80425a5c01d40c18182034406d951501bb303c51f8cfc81b711bc0608c0f01a30c4cc8780c12a2a1a42061cc6f24390306000846d2a2a57ecc8786f5198102be07d8096815b0244a2796ab0c0208b2042c7070e2203a2040c70b104901ee01580c12ab501e634482448003000476340739082113cb5a86d3007e02342598373093603fc222405597aa2afc2698bd8807700ec1b9985280a303ec656404d8c9a02242af982509324dda024c0450ad900de15c85fb05ee0ed4317400b863643c469f40018002) (ReplayFast.packedGroup 6 0x48e055952f216200fc04f815f06c602340b4861f0d1e11a428e849b0842048c0b94169811a00fc04f90b1015654bc07980a102be0d8c18a804f092a148c0b440f38c4a18ac29380f282c7007c0fb92ce8157034c04690b10c4611a401f809f0c52125428c92f902be0d8c0b195a9015615348ef8fd3115a05ca0b1c0a102be0d8c18a808d2162188c2348629092a00fc04f85190c5a058c027816982e607841e6416381a60234858862308d200fc04f8629092a14640af83632f26037408d85ab02b2463a0afc03f2cfa3d6a0acc0d30d1e476434b8fd3007e027c960808d02aa684405a972f003a05cc0978463191d05569e380b112ae4b3c08b823f004d014e01f80d3232647541df845500a5052e1f29ab8827f59dc0b94133a8a61d94095c3e5231d04a6967805b035627e2091c0d32f26040c27f411d8bde0f3a085cab9156618f455a4107973e1db45ce40ffaa0e534a07cc6f729d903ce006846881e311cc04b40e98d2a4762073d9432555038e12f980681c31b9423840698da661ca01ac68b0566490c8c7944900b6067cd0e4009860a052401a827104a203dc03480d5040a2e3c004964e80d303dc40a8817171e1f44c3e800700d1037627c81a1011e05849c5846881af399c4b0400180020aaa069c0011bf5034613b89ee819b163cb8d407f86d203342bc405380a604541f1918900fd03260648ac317ce13645ee40c981922b042698be2819313342658aca8187288451484cb1445030605680bd9476293426c8974815b02b452184d312e502b626684cb12fd029625681ca804751043ed91cb0045026e043809b08e612dc2b584e50faa1f6c42e964d211a127c2a185f70bf249fc2a0850f07a60a54a34409996421da458f40919296192463140818362523c901819d0b560974c42407b891a312203cc469103601b42af40758d5e13dc0369aa30abd01b627b99ba80d71ac4302993880931bdcc3140458afa284a01ed41d2dd100c627584228047160c8344021805601d200ac08b0ef9003e96d843c8017047c1e6400592863602001d911145d000600180050002002c02289151f06000c0028001002a011400792190f9201b43e997f51f1500560058001008a001400180c1122a40aa000c015000a000c664800f000264840028003206a000c002800b001e00841bd80010766648401e902b02aa3e9c79781b51ff1005600a800f00421a4c000963f2d52002c00280030046340467484b729ee1ff442a8ca1239e00c449e8cf8806332dc34985a10246057c27996a719ba0cd415f94012c26054c1828d0d09562d22011c001001e115401086932c5e5aa4002963f0016000c8158f6d02aa40d200ac00f00420014001837b1a09002e0058023004200140008003002a4b0401f80a1074a00b47e1998d224a1f2c78e82091ebd002e000801522b6002a011c003000a3324011850100060004002800f00420eccb44845534b26484200965708421d746dc83a524de6324858997b25360784314994f207a401cca48eae8047003c00280010006008cc908c8522b633e2011c003000200140078023006233e46d5926f319204c403d4031a2b636e2011c71f32de33e2010c0050002000c011803f004248c48ad8ead205e01ac684804500910086018802300420004007999d0cd200fc04f813122b648c4d3d80050006002c03c80810d2a3f0a040c4ad1d5213a45bc8e1910f60204cb2851080f312b40228005000648643e587cd196a2de473e4049ad262de2010c00500460084024800100f200fc04f81312462024203cc03f00f101260108005000612fc28280490046000409f99b30911008601080228093008c01f8001013e04c49188003000a012440c809180f6001400180991f1501ee0028003204a3fc4bc28e9c809300fc06b807909b9008e002800300d6008c6de8d090092400c03d9971205d01ee0358003000a008c6848049200601ec02285c7001d01260078001009201ee0028003004601ac684903900f61f4c801407b8006001401190391b7a0304607902e8047005401180310006001403d8fc2804700540078001004656e4cce8695006201140028001089e166c285856c80630014035812880470054007806b0002001400180310046011407d80dd012215b490c87cb0f921f5c8308095026202940bd80ad204a1f4c7f840ad8b4213cc0c540a5800a000cb1a93d91ff10246002800132de065c12640798d060ff2035c00f00d6000422a80790b4a124203cc455000a01ce34c849280db00140018f6c80d700f4007800508aa6964b4486d332e645b40ca906a807b003c00085a1000a0ecc1f6400f800a003a011c0050251005600280d28017085c002c001014a00142fd80110572002c046999d1fa601b4068400b800a005400880a50002008c842803d0bf6004417a844f057218bc2e9800b0dcd008e00882b90bf616943624015800a0054170401b8e6a146c95f8298802b0014161800500220294000801b00f200542d2859b0b420ae42fd844f017a10cc3678023006e01aa011cef1004501ae00080050bf60ae4008801b0b42166c2d280a500f20054227845500e6032405e843300d665cccf0407980f20b0a042c2b90bf6021203cc0110b4a0ae42cd85fb08d20f3c2d0844f017a01e401b826133c217bc18f945e80f317ec15c80110b42))) (q (ReplayFast.packedGroup 6 0x27493780d3034a003c0828cc5013a4f840ac853302e60d8cae0815f29a606dc85883b5075e0ea4059849504ce0854a978713098a222c06586c724b61d9c6e487990dce0c6c15d8001042e6634558821989922aba10bc4ad1f6900065838aad16022b4ccc682330c82000210ac08f01a612549f09139042a156c326814501c10856069855f09ea12cc364834d0f764e1c05b86988167034c0ac800f02e6027485883a9076a06dca69836302be570408293e10b3215542a780e1042665cc0a280b70bde02cc67580b1216612343324213a1625ad4a97848d23ea032c104850c8423488c069420992fa25bc16c8964834306a41dc409d801e081404e80fb034108160ca8104813b003c0ac809c8227056408981a1832a3312089c00f02263bd4089800f1c92390c015932316f106565b380d2822705640698b67001e39240498171022505a60698115269501b606984f901c20684759856700da16649df970a82b303a4035991701a503aea7183811ae503a6069846d040a08240b482b72962056403584f90342003c070864f00da03acc41812f01d20654185839d020a08444b3898112de0f144be421181fa3312105cac9151a2b3455e8acf154e0f4c3758783331a1632104c26301a505a604780d3040a0adc23694b1198a056499f806b09f2068400780e11dba193c03680eb310604bc0748195061605841ce8169020a4f8426286ab0dc2653c0c88966840f4f84262420581a606848c741f981f633120b4cec935ba3502074c3a125bd01ae23680d3011e06848c782b303f2016c00984f9003a05a41218101310604bc02f8043022a331400780e100fa03a4185865b0ebe0e841ca839b096a131489c81050d5601ac95f84330dc227941a6994f049606446dd802b00de1f244298f6f2a564dc478541f9adb2034a0fbc08f0d5e01aa0f8c28b27a5023e04780d283d759ac317415184f620aa09bc151026d0776b4481dc83d31684082946534b107763e98cc4809b59dc2c984ed12aa01320ebd369254902962c180a4839f653c4a09ab882ab023c05a90a324060ad40aa41cdb1ca51e485141cb831a28220e0c745162106ae137823b119d04961ef8125035506f63539860837701ac26241b7889e64120dac68d00fd06be07481b10d1a0acc24a918f2c96155499a407f892a4be40d896bd011e0acc921918f002601fa0d4c07d06c1069eb5e96770b261a34038418f8566463cad6868d011e003c8c28b2f031e198a0ccc6870a424afa0c4c1b10e560a34afb840b30d25c3c2ff8269069249aa081d6ab310e507401c40e58dee4222070c08f08d10226185819f07ba463a03fd64b28ca43c42194049809259aa007c00f01a501e6227807189da01e403a806b098a0224190875e801f11b40078102804306241924015869e4822008cfc11f863ed47d18e711e8617d423a8014801f0044236954127c2471caf683852d920664d08800f057500460108011284d00862ce962108d900462ce81990aca1d5400795bb2d91003e98a8199284e004c02f805b034e4e0489c81a9001e01c40049315284e004c02f93f92816069c9c0999932e6016c89c8199011e00448558e0b25aa1b4c36b935a8023003c93781df03c2509c004805f262a004c9fc940b034e424cccc80cb08ae10bc11082190699003e038942700be00749fc9315035e040c1e0800f28e60392007c01100fe0384010800f0ae6168c2ae40e181c214c20d7d42700b6017c0cc8fc7238e06a20d6c34107120b520d4c59d280d069e6e4810280e344c42cb808f319e13b4a13805b00be066426291390d5601c44218528804300842bc40e1a84610e203fc0e100fd065ec558228832b0f541ca830a832742d437096130dd22aa43538ab706321dbc3b08ab882a705240a98d528323019c07e8050831f06c4a39868d0566180c30087610bde19920c5c463291e063400e918f025e0f74c354107820e1e143bd8bbe80db023c231865b00da159a00dd5210bf60bec15c808f0012021417b801b0c5d061e2109204830b118cb6b800c830715d40c14163811e12c4257806925fe058cc7641838e8a06063348122823b0ae4b0080b72c7e04720bec32300b64b3a0b4c1a52e0504fe173828b027d04060d096d5323204048c7415989f206840de412b8ebe0694095412394ba28e42468a6481eb1a3417f40f3805a03ec32140bf80ca275c2ba90208157109402d801f0082019c05585e102120d1c11540ab884a01048c2810328e602dc03380bf091a1a34055849b01ba07bc0f6851d0236108427f40dd803e68b420c826b23220e8c9ad40bf884a007c8c2820d008251cc04781033572113c05b8067092a51b4cb984210bde678433285fb056653b405f994f345a5e2c135822a817f46146dd40ab884a129c00f8041230a040c24a80b902f6063469b80ab026207bcd169998815702fc29d87ed20ba4d9c6d740a181ea0dca046c44f00be010410f91ea80a704ec8a8400b9b5e667c6c9400988da00fc06992c102be0d8c04680a1013e014c85892f9015654bc25381232f264df406e831501e6041400584950c5e15a42d585fb02b2428c8c7804302f63c640b4817d1dd20024672417d82fa3bf465492471de905f678c817d03e2287467e417d84ce6794c5a8cf482d33b5c7dd8fb5143a3e8a005c3630c3e1a3c234841d0015) (q (ReplayFast.packedGroup 6 0x47cc368ffe823f034c2ba8987022a12dc0828b0880cb034c05780ed02a601ac00c8115198a01942d58efd01fa163c81090331fea1c2caa88daf2a0e041439e8b1880cb01ac0a98f7d01a600940c6918f05ce523c00e840f00d603b40a9819f0ec60064032848d01ca05740f29813023e1cf47ac814d185a2f6c1b38c1c82bb034c0cf818d291e007401280e509fa12348c782e70026054c19e81df024e0d4cb849107085d0196069818d039607b439e8bb900c903b606992f901da054e012815d01a65b5c78380d300d63e34b6b8115198a03f42bb815282bb034c01293972dae067c0358763022a331497c816503063bf42c7815c80f71d1425b807b3089059681a8db91e0a67747ff40f1809603c20aec0d3198a5b5c07e8153820a0caa04bc04b08e612dc04b8b0b0ee22c42090ceff1fee40e407e8983045e25f43e4863d2b3500e6069805b033a02d2012c0d3004a02d400e8013092a00e409087410a4610ca090c08f01a600e4012918f016a125400f8013003a06c446485f1033e01ac3b180190b5610ccb2b80e508c613f42e194ed0242049c0ae81e103be066c36b92b7069a0b8c33e412181a6009405a84950072004c0cf806b119216ac2198019003a039427e94ed2cae0d4c204812081cb023c097807d30d500e60698019004a02d400e8039213a12540cf806b0ec6124c07096ab09fa10942d5979301ca049c0ae81e126c64c2c150867e81cb034c047806b004a02d424a8019003a00e4b5585ab1192038484e819f06a6102407286a900ae0482072c0d3011e01ac01280b5092a006400e80392d5616ac070819f06a6102427d909d11920394090c1cf01db034c0358f8d022a3314062d02d014e400201cc08f08c616e4097807d0c090096069806b0032067c0bd819d031a009406281212d5612540a9813102ca149441480d3022a04142dc909d092a15a43a58763198a181435792f9098606141bc818900722f0407641859f1a36ec78399dd2001054e04796ab0032693c97188288243034c0c68120818b034c012818d033a006408a8105018a0484b55818502a50626782866b1e0500e60828cc5007263ec076c0fd01d9054eb55801902a606f437041858026096c219415381a64e5c00c90a304220b8c17282a1069a0ec4b41412180d6040a062c0d3022a0634012819d00d606c4b6080b1018a040e2d58494818b034c0478115036204140cf806b0ec6006466296ab272e1254c4a8211037a1b8406281650806693c30286b1098611340f380d3022a04146628f8d032236ec4b399c133ba6192062c08f2d5606f4370825b0092020c252819129924102041cbc133e635ca012c0d3031a01ac24a85ab0a46009400e94350112034c08a81b100d606340ce84950b56148c01280b10086124c213809f0a42595c0cf8763198a0c9420182fd329e0bfc1378191049636ec01592d700dd0096069806b031a12542d596ab0926109c00c802502425a6c233402581a606740cf801900d6063424a85ab0422428c27985230926109c04f84250a424be4b2b8763025a009404180d3013e06c406281cf2f4a68b417284a506ea6712062c0d3022a33147b08153032205a2041c0d32cae045466284032a7a653c01ecdbb1e32410478385eb20010066069819f0d264214b1e806b007a06740c68019031216ac04184252d4100660698019007a06340628ee9015f4be4069401981a60bec349819f00d600f40c68019210a16ac06281150ad2331421a9393310e0fe4081981b04da004c85182e51e0e073c36d8f051d8a11d402580ae818b034c842806b007a063400c85ab02f615a43498115033206140a380c4830b023c069803d00d64be49c99085031a00642d58115020a0bec9cb8649198a03f46dd80ed9b2636e46d784b703810316662803930aa63ea01cc0ed1989006606996bd007a06340cf963d0d260bec0d892f90be200642128039001205e49bd8463001900e606996bd007a0674035869305f6067c0d88025018a63b4259842121760c9436f813312910066069803d00d64be49c983830032005c01c401981a600f4035819f25f24e4c1c182fb036217c400496bd031a42143498185086605e4009801926f6428cc76846309fa5144317813305ca1e9c4a4418587060fe201ec0d300d6421434980b5003a004c9da803d0112049c09781852c025eaa0c2c0d309e616ac0c293a9086500f606980b500b6067c34981b1007a06dca9e8324807b1a4c01e96a0836f034c0cf8693016a016c0c4828d210a06dc31985ff031616aa0dbc0d3033e1a4c05a805b0312421408a828d003a06c410a8301293206da10ac3970759062606982fb022a0624c2b9868836f604c2d5419f81a60abc0cf918e834b023c06981b7034d057e2eb826682030404d0540a38146034a0acc0d3092a0bac178958d2145028e04f9a21014503d607a80d28203034c007810081eb0acc07a410182026a9a09fd18f05c60d32059c1950001029624680a52b2a132452140a58996133c51e400181a602cc0078159013a3314000918f016a004c849809f02e604fc07d95c1020a00b40d2815f1cae02947a441a59c9a00b40528f1482bf3314128939c8167034c0078159013a3314000918f016a004c849809f02e604fc07d95c10086390c0078eb1005a3b0c75d8b7904a21fba000ccc501f6) (ReplayFast.packedGroup 6 0x11b403285930d2a5574346860700f1028e01a809d08d9019601a846d013a11b43468695006a005c6d78d4d1b7236ec69b8da70a0617d423c817f3102150201ac46d006a023c3a58065003a028c34686950c0e005c858828b05e63c3c027817301ae0f341869a8726ee009206bc08f01a61bdc28f8739037a0382032c74b00ca3c3ca4e80fe8183035c19680c081af2c74565860b163d030655d8adb0c162b72032c60700c902c6069947d0b7a01fe59180e080cb49bc0698363092a005c0b985230a3201fc070403588da00d4032407f81a61d2c03f81b88103005c0f8909280cb034c24a874b0c0e01acb5e967700ca49bc28c85230372038201ac46d002e534c06980a302621a5400b8115198a52747308f931d8e3d6c13f803480d7005ca694035908a0c143fa8847071d00a6d5b80d2804b0c749b640218056039a00bc01708d9007606980b5231e004c1739092803317d47c8401781a6009434a96bd00d6045466284950b4a005c159918f02f6008400e80d30042005c01c80250d2a125401a81b1217603d41259243008615a4b5e806b022a331483c87cb0f92473c429930100324b640148f351ac20ac4a838f0e8053034c0128695002e490c0218115198a01acb5e84950ad200e40d890bb01ea092c010801925b241e43e4885326023df40e28f592a0e36ba00cc0d3002e490c0218025004204546628039036242ec07a824b003201ac83c87c910a64c047c4402181a6006497c8f6b01a60454662806b004a5af497c8695092a15a42d280172486010c01a8039036242ec07a8ebf01fa092c016806f0f96473c96c802102423ca479595072ace3c3a010c0d3022a331496c8d931fda541c0e28fcc803b3b0c2b492471d89005e06980250d2a12542d292f92d7a01ac00c8115198a005c021801d026249bc0108f031d7e35340438ec302ca03b477e402181a6007401480252d7a04c493792f900d6006408a8cc500420204058814f33ba17ac79a40b1803a04c49378d70810335a40a78fec804300846ca814f1fdd00a606980390362067c19280252d7a1a5424a85a5026249bca9e8d868043331481999dd1b6d00760698115198a03ec06981b10072009434a8029310a005c0cf808108160bf4058801d0692008200ec0d300d6005c00e80250d2a00a4040840b05fa02c408184950b4a045401c81b1310a399c06080d68207034c09988950dfa04ba060c0d3004a005c00e92f90d2a01ac4c396bd2ada0e8409784fb2a86030206bc0d3004a1a5401484950b4a045401c81b101ae6212040c0d3004a1a5401c81b1005242c400b8089010242ec17e408181a6009434a84950b4a0074b5e80b102f2049a014c0d304de005c02192f90362009434a84950b4a01acb5e80390032067c08a8029231e05ec85d82ff04960c94c2b83490102541c93782cb02361ee407086fb026502066628f19005e01bc3e587d731f636bc6c98da7143a3532014c0d3002e007497c81b10be2009434a84950b4a01ac4c382c50ece00e40cf811501620b940148081025e13f40998105021e2bbc5748aeb1526040c572410f858a043c5528a9f153a2a4437883c90b0d043e4be897512f6260c081c53f0c7a40d2040c0d3073a0222014c767024e22541cf87b9064a0d2c5368a77150a2a0c5458a89078e1bac2c3401781a6023c0128695092a1694b5e8019021e04548518017011200a43a5828501020b94171810503f2361c0bc8a75150a2a245378a7707860fdc1b5883f2c21020e3ec886109c203f4763408181a602d40128695092a5af403580808053034c00b81b1004a1a5424a85a52d7a006408a8083020a07e40144083811e034c05a926f007e046c08b802727620382014c2a11b0e05e40418a70802f034c85180b502f64be40128695092a16942b4806b130e5af401c8019022a3314a8380170262046c08281f901c206f410881452a7a096c21980290206092c17190a501924eb4ce041219ab6357c0538d608207034ca9e840b0ad20454662830104de0ebc1a686db0f363c6409280f10242040c77e41259b263fd47488fec820717ac0788dae802f034c012840b03621a5424a85a50072067c08a81030602005c3d383b1020a0d34192401781a6009420580b50d2a12542d2806b0072067c0d88325002e034c01c84fd024a04cc1dd833f0f71005e069811500324be40128695092a16940fc8105020660c420583012a0e0d8c0d885f12d7a0b14070825b028a10cc00b812d07325bac5378a7315022a0c11982548207034c012840b2a0e428c05a92f90d2a12542d2806b130e5af401c8019022a399c1718103076e049407082112a7a5b14662871b0f4e1c9c30286b109660324ce080fd2dd6047e53e8a7b09962a1a081c03906760842076c5f5044903962bb9246804b034c03580250566463c0c6806581a61a340da8102804b034c01c81b1004a067c192806b015e261c07681530ec600640328575023e0534bc9818d081e463c173815d091a0394c09873d01120cccafe965707c20b54ce28bd317aa133455f40e581a6067c00c806b0ec600940a980ed015e261c032811f029a0634a47801d0aea103c0ae80e509fa12348c782e700260cf40ef812706a65c24a76842c82bb034c0c681cb03da1cf45dc89d6829b3b2c03d8ee8823f06cc2d580d3022a331407e81b30aea)))) (q (q (ReplayFast.packedGroup 6 0x3fb200ec0d3011e003c00c846d05f60e14324801700f206a406b8987001604ec349809302ee007401a805f216a43d4362836f1fa900d623683851f09007604780d3002e002c049817708da00641c2813b210a045466286f72536584c8888433002602d40ec801c804b11b400c8385001e1a4c95f8687004a58ca018c0d308da06c400c8693210a0bec00b8034804b034c2368019210a1a4c0cc85d705125c3c0d897992a7a4adc2d540238ed6026200ec0fb023d006623680d3011e0114011801d00ca003c1c28649015e002c0248087002e045466280190bea011c7c68025161e00c2012c0170016024c2208f8d004a3fca023c569001e01ac029804680d7034c33585f50ad202bc4c3800b0126021c00b874500d617547f6891d0a82229c43f887700263e6c9c7959912b21714d29406b8e8a01ec36e4045804600740578065009200642fa8495070a003c0228f8d008e1604029c70b01a6005c08a8cc507b23a82023c00f2041011604780d30c92261c0058087002e04546628045008e6114018c0311d3d011e047864903063fca022c0d30016024c0438017022a331458785d5004b034c08a8cc50016021c5878017114a3a1200cc0d3004600740578065001e01240058093002e045466286e300323a247f888a51ff1006600c8f8b01a6002c0438017022a331458780311d39008e011801d015e01947ff80d3009200740328023004a138c007800b010e0454662801908463e2a012c0d328da19a41c280af001e002c08a8cc50056021c07085f31ffe01140128283008e00c40a086151f19011e00b8ea8804b034c0058087002e045466280251cf9011606980e10be60e34a3686690b420454662800b0056005c204917902d65f8c08497fb28961c1c21296dd3012014a011c023015e3da2011c01d00ca01240698115198a17d40058087008a108c0114045870a02bc00b802309d6011c7554023801e3e1a00ec08f015e002c00e81a7022500760698049003a17d400b80231c8602bc0058115198a021c77e80311d7d00960188f58803b008c00e8eca8047007405780231eda034c0058115198a00ac012813526fd00760578045003900960698115198a002c00b99dd1cc6011472f40238046034c08a8cc5001600ac00b822f0f961f5cc118094804702bc00b8e5b01a6023c08a8cc501fa01242fa8639001602bc0158135004a02543ec87db1242472c8eb8043016a05ec01181c90ad2163cb108ffb00e23fca012c0d3022a3314005802b0049012602480af0aa501262a9806b0092003c819404981a6012408a8cc5001600ac04587d912423c0c09a80810046475c0bd81fc8117034c0248115198a002c01595d31e050206047806b2052069c819406b81a60124275853300160454662806b003a155cb2288550ff64b7491b401d80ca0072035d03f0aa6034c04785330092002c08a8cc500d602047758079070a6ae480285750e8a0604a368fef02862292040c04926de002a035c0d30016045466299dd1e06034c08a8cc5009213ac44483852081012600b8ea6808f034c04796bd0016005c08a8cc50a6615d43a284b733ba261c3248c5f0b42390a012c13503ad007634680908017002c069846d003a490c0098065036a0202005c0d3004a11b400e82b3231e05ec921804305f60194ad6800b0362005c69c8d951a9e4e1c0238db0804b034c236801d2486004c159918f00ca1a3400b80252cee020404e401d811e002c23680171ae20024024806b00f2059c1c281a91eba1cf4045840f014602c419e8b3f03be074400e8494816301ac045840f08da35c41c281670e9602c40ac80cb062a0d32058c08b00d635c423680d3081e0e140b3874b24de42c4065831503aa04fa051cf5d02ae04f474d408b81a601ac03c81b1256d01ae024806b1ae10126069846d1ae2022c004800b002e045466296bd293a4a047ae80fb1f1201247568f0928524112024c0d3001635c423692810012022ca4e8f89022a041466280fb2d7a005c7ca808f01a6013c7ae86492a521d1458d8ae300923b2459383f306e22bbc5709a732121022e00481a50165017e0ba8b6b117a2da201ac0d300be2324a358957006a03bc8234035811e427cc4a81eb0161002e069846d006a0e14051808b00ca4be40078017022a33146dc800b1a6d028e23680351b76022e069807903621d2c0b3838524de42c4065831501460b9c17182e5092a077c04540a381a601e40d8918f03a607540e8815901170d3495b407981be034a032c18f01a5011606995ad035d00d601a8065014500d602280351b5d019601a804508da0194b3b8dae808b0194236963f01a611b403285330122011401a8115198a36ecb5e80790bea022c07380ec8117034c2368017006a01942998091008a36ecb5e8115198a022c6978d3301ca390a045c0d3006a0194299809100f217d408a8cc5011613ac21180f480f335442bb807881eb034c23680650a6602440228035022a33146cc96bd0fc2363a076c0171a6d039e045817f1a922c3c6a3409181a606c400b82b32486463c02d935c808b034c3b3853300ca00d42368017092a261c2b4807908f219ac3a28091096e351c0228d2e80f3034c00b8115198a34ec6a898a31b2d0196047846d0d1a1a540328649006a01e206bc0d325f211b203ccdaf1b72060c6dd4065811e) (q (ReplayFast.packedGroup 6 0x428a006c08f01a6002cb448cc5003a00340118017092251cc24a80b70076092c1339aa521820e24135882921560d040c681ef02620d14210920508d2193c8518043006e51d201dc00b01a6023c006801705c2008c02f80411052666401d91fd255a0a7c771833925ea523cbd881ef045a05da01dc0d3011e017c0208017230a00341068829092a0b84a39801d33320c24202822b26b6072cbd481f5016a428c0d481d1045a193c1dd803b00c5017e005800d05c2008c46780d3003a005c00692f9230a008cb4480d3130e0b8402f80d3011e002c1709473198a57f45dc90b52c2607b40c681a900ee0a74d18405f80160a744f34059801665847fe40539b4e35346d78d930b0603f40544049a4e23fb2023c00b06360c7c20f4045811e034c597814b231d005e04780d30016007400692f9130e0b844aa80232d12331408280fb008a42bcafe820d0dd2584c18c9ab9053a233c00b8aa6808b034cb448cc5001a4be407d8105003a261c012403d853a233c4f3402592fe25dc26789748047034ca97926f068a002c069926f001a255485880232bce54bc253801d108258b424a9657074e5a246629113138e3e340c88cc5004a15ac01ac0a92001009677d86311fe5008e04780d3001649bca97800d12aa1254b2b83a700120074a05815b22b60e941429987240a02e40e989c71f250036069808f00160074b448cc5001a002485988412a5e49bc24685230046502c1d281e128e6461410682853572653c0628f8c80475a2400e800d108254bc9378cc50a4600b40118fed1dea49c481040239f0e029c7b4401b814e3eea006c08f01a6002c00d8131003a5a2466280250b420784abe9473230a075405b9ab9016a004c00f8043085e10cc2469657001a1084cb999e10046062cca781771ea200d4ba68197049600de13787930156034a01ac07719890096069800b00360074b448cc5020a009429185190b3e20a4a579521053a233c4c38267007a3c6406480fb2bfa064c55d8201158d009600580d3003605e401b8363003a16ac34487672d1204140988cc5004a092c1339aa5345207ec8f58829089e432405b8389006a09bc092804b0f2636bc0538da6806b03ec0608f8e804b002c00d817902e200dc00e85ab0d125a240828639198a00943d995fd0f4e1e6c01a8119073a089c46780fb041500d600581790f6657f42d587a70db65a2408281310ad233141dc826f053a47ac414844f094e002c04180fb024a63ec10480f11afd009600580d32d12041400d8171003a16ac3448179006e1d9c31c8cc5006a03ec012974d003e05541848058804b002c14e88cf004a3c6201ac00b00820a744678f1901f600965538acb158e2b24cc682530069006e00d9689004900d635c858a804b167c2d28105198a5bac206401b81a6007400d848d085e10ac00990a30c9e038428a84210b56523c902401b81a6002c047801d004a20a4a578433130e004cc729ab9006a07a400d829d119e011435486e101910116cf098412c26032201ac0d3011e002cc729ab9016a261c2d5948f03b607640d4803133c217ec14e88cf131234b4064912b076d00c6069860100fd009604780250d5a08b42104025803a00942d5808f28c9009604780d3001a008c00e96890b42124ca39963f32e6109cb2b9ab933c2062c012808f01a6002ca3981a9016e666418e8031053e0c241fd83ba8063023c069800b063a06a40cb801f016a076c0e783bd1ea211047b080eb035a0442012c00b053a233c4c484a50881008e04780f8801b034ca9085fb0a2a003200ec01d0b2602ca00ec00f2d120074414952f020a0274047800b01d2003c0e19377319e05bc3969613076a233c163401d811e228405940198016344a00bcac5158e2b3c55d8acd158614dccac400b811e034c23680170032008c03c81a9003a1404005813b210a15a43498115198a00ac04980fb095a00940bb81d503c20a3405a96ad0086092c03780f30f960c0c06c402581a600742568115198a03ec236802300f2002c00b813b003206c4349802b006214ec0038035124201bc125802511024714928826f0602103c95b4025811e034c00c846d003a12b408a8cc501f642142b4803510c21384011800f05f60e14324800b002e04ec349927f004a144a01ac0d3022a331407d801d095a002c00b813b00620354181846d0032008c1c2800f210a15a43ec887b24a249fc289826f1f1a1c1c38797091eb100c604780d3003a12b408a8cc501f6008c007801908da0bec1c286490016005c09d90850ad21a4c70c87cd10f621c493f851309c200965b68f8c8047034c00e850108da006484285690016024c00b8115198a05c40128e4316f212b470c887b285d0076069808f08da0064842801d0d260454c2385a10062261c17d81052d7a19240058093002e331407d80350a4614940b796ef213a2c945828023030900d604780d3022a331407d846d00320074c2390850b4200c44c381b105f617c408296bd0c92002c00b813b0ad21a4c0128a83150a2a2c31e8f011dda025c785401d8016024c00b801d02e23bd4012c0d30016005c09d8115198a03dc0b4401d811e034c2368019210a0074204801700f206a414686932d5a04540d8802504d20cec1db81d5016a010c125800f0016331401580fb00de1f24429902101a6045466280d72c8a) (ReplayFast.packedGroup 6 0xe00e8ec700ce003401a80030bae663401d403581a6003c97c898700ce00341c685a128da109401e803b213a1b1c3d2998d229614a2001c0d3001e4be44c38067001a00eccc680410bb2000c2128035092a00f45db8049147a25cc2688a3a8093012426484cd12ed012652384d712e900f60528a4714761354526403581a6023c00692f900ce00eccc68041000610942ec800f130e17142d2848d213a011402b8035007a400201ac33306f2078c0f08679015a0f6c01a9028807b00ac8209037205a09ec0a884b7013600d651d8509149d000e069800f25f2261c0068491085a15a42d284a70546427402289dd000600d481b403b81a6002c00792f9130e003401d803d1396005c86a90c1000625c201ec0d30016003c97c8987001a1094023801721aa43041358341111602b4061848d05ae292a01dc0d3001e4be44c3800d0076109401e8047939e273426484cd099627444b289d50b4a2ee201ec00b002e47d486a90c1019100ee00589cb23ea278a012c0d30082113c0509516803b002c7a6401b8016006cb008fc08037034c005800f25f2261c00d8fbb0016003c0228f511f46002c444984509ca16847da401b80163f0a00ac00b1f75004e0058fb4802313345d9400d81a6006c8f5800d25f220a401284a7002612342b49689198a004400e8015001249bcae0852300765e4c0a2818701c100ee01d80379dd23bf401b91dc807703f401d80a91fda3ff409b8fcc8077408481981371eb10056069801d0022006c8f5800d25f220a401284a70026123401e9689198a012c01d80150b3e014c01580472aa200847fa40478092408200ac08f01a6002c0208cc5041a192400a9a73008e0374967404b81a6023c00e8011003647ac00692f910520094009848d00825a2466285a5041a1924025801583ce410c8008dbb002a12dc7c640159496288c16c80148097034c00585a503b669cc05a9a1101b900ee0b28ee91a9a3bf425b80151492292c16c86730c7a288c78387a314a1007600d91eb00261234b44967700010046069800b003647ac00692f910520094009848d2d1233147d1804b003a3eec007967700da3b5c7da8e712aa204e46c080092b82004200ec0d300164be40ee8fa28037034c00592f9002615a4b448cc5003a006c2d285990b3e3e8c76b8fbb1f6a554407e8d810b2202a200dc00b003a3d44069800b003a003497c80131f86017c7e0801b216254bc937826f094e00ec09885231dae038c7da401bad12006a02fd6890012006e0058d811f46331402e809d00363ed202ec00b1f4633142c985a11f76677476b403d81a65eb42f8805d2145007600580d32d123314cc6826725f2007401e96471dd100f6069808f001a4be47ff8013001e16943248ff513b2400200ed689198a3c64017800d0096007401e92eb008736e433786731b6e36ec9a796011b5e49c46a6403d80163314cc68267001200ecb2380368077002c004940a806f3c143378f02803b002c0099689198a099ccc689cb091a080a009c491001a12542279689002600243478037007600f400e8f92807b002c3478cc504ce663401e8dbb2002410c4e880db002a1344b2b8bb909922ab201ec00b198a6634133868f0086003c78c803d0ce23532021c00b198a099c0698987331a1a3c78c803d1b72364c03d8dae807b00f44e880db0c5642d4083403b81a6002c0068491089e1254009868f006e19a4b448f511f863e8c01d898700f63eea01dc0d300163d44662800f27c23b5c07e858f12ee048c5dc8f41302900de04780d30c9201d4095401d811e034c00580130922003424a844f048e20a40b1868f0b960104b44801d0086033c01b820f0c5601744e39a7301b900de069800b00750076005800d092a004c01b868f0b960104b449a29002e00741c480dd28ea18ac4e3403d84e62702013c00b331a3f02012c0d322724f84b16401f803e2ac2011c4d709a22eaa00fc2191559004e069800b09225a2400f800d092a1a640118013007e109cc7280b5259e233c14e97cf058e48bc3d280252bfa00ca012c30b004d008e005800d006e1244b44801f092a1a6422784332272008c14d90b101d6009418c830b13ce009e00580eb05363314afe922f0f4a01dcd18402598e2279a011c08f01a6002c00680370922113c2199139003e008c05a90a3259e08fc18d802718e24a4c04f803c8047034c005800d003e125434c9689198a01740128319080e0aec8c7802300be233c14e80331886660a02fc0d3001649bc76a940b02c202cc0944033811e5b140d04025801600dc24a869918e20c9401180d334e60192011c00b011e68f43678032803f002c069800d092a1a640208829004a007c01b802318e2010c02f806300ba464419283a307620196b9487bb07ce463a031c0d3011e073202fc0cf093a19ec063404381a6002c115935b03e64b3a011c0d300160c6c184935b259d007e069800b004a20a40208491001a12542278247003e00dc011809f053e00ee73c9191259d008e069802303fe639201bc0d3001605f2011c0d3011e0c9402e9a1104924a4ca3c401f81a6002c012882900820034248844f2d12331418e831b22724b3c00f935b0eee0cf40114025801620a4248844f2d126a948649139002e4304b448cc5004703ec012401d8016034c00b800d259d005e069805d0472))) (q (ReplayFast.packedGroup 6 0x2cc0b6804c80170004003800e8003065400181b3020a000c0ca8cc500020044cc698b48003002c00685d70006001c00080211b6e068c6d34021801a175c1b18051000606cc0ca8cc5216249bc110817300ca0f34023803b315900060058195198a000408095c1015e0d72000c007000200946c940018016001c6d38195198a00040538dae801700342e88003032a33140038025001600846c98d89005a1f4c1178daf0f9e164c02a91cb28364ddc0e1872d0262549c6dd4021804a00342eb85d10bb2065466295c11f9a1f4c9008f59005e164c02680550c09002e00181b3032a041466280fd008200341b183ef001642c49dd896f0442013c014896b12da48341b887ab1301002e0128003032a331407e800d0bae17442ec80071b2600b40a492010fa608bc6d787cf0b26472c02a81c7019a497ca0d817b1b7601842b08dc900c5001e00680070bae17440208003032a3314015800b004a00842c9805f09da01542f993711ffa005c02c955b2836416450a40218006051c0ca8cc500560254003800b004a00342eb8003032a331401587d90fb624848e5822f002e3fd402c952701a248fc8008fcd0cf63a12005c00d000e175c0018195198a00ac04981b32dd6009400080950fb2248411780590249001e00680070042015c00540218016016c0ca8cc5331a003400385d30b9a480401780490a52186cb1f805c80170654662805b00066754022400780060654662805b331a447c3ec8e190fba205c3ea802b001a009c00384a719d6597c2dc80312d564cf402280210015009e0018195198a113c9b88016800f016c0ca8cc5331a00342e280031e3203dc01382810f1600f482e92d926e2001c00b80370b6e4e44033804326ee5a0c00593c10061019e0018195198a00ac6ed405b800606546628eef00cd0096012805a80cf447c001404d811e0132032c08901a5018e04781ba80bf62f4069405b811a034a02bc08f00d10156047807480a7261c069404f811e013a028c08f0509012e1d380d28017002cd594049811e4b9a023da7301a5011600599e48087002cbb5403d80163d0a01dc00b0add00e60058f50806f635c0694035a6fa034a019c00b2bcd00c60058e70805f023c23440298016107200fc00b053500760058f9e8037002c7d3401980163e8200bc00b1f4500460058266801f002c6c0400381a6006497c800322b6003c0ca8cc51ed23dfc0538f86800b002c7db8fbd014e3e92001c0d30016023c00c800f002212442d280450036536c00680b7130e51cc00b909d071a06546628003003e00740028dbb0bb2015c4ee401f8016034c0478267043647d4860826b0bb201541a0805701d600cc0d59813231e01f4b06401d801e2e945d48ba30996134c5d08aab054607645d38b770ed214fc7c6401b8016005c00c801109221694039401780160064007801109221694022800d092642740ca8cc50006181c0af8627003a2e945d48ba70ed236ea008c00b0032003c0ca8cc50006003400b80111b06006c2e680d3023a5482008c00b01a6023c0068195198a000c00b801d0032003c2278987084a36dc6c985d702be174cb0080111e3202140178042802300442468028803b002c00285d71b6d005e005808f001a06546628003002e00142ec86070032003c00f909d008a36ec00e80310b42123402b83788063034c00f8019001a4274227800f130e109401e8494803f002c0ca8cc50006360406980190b4a12548c2800d032a33140018017089e364c0078987084a17146dc8daf096e591442a81bf20e20b4c01e8b4d1445007600586791b01005e069800b0032003c2278987001a10940ca8cc50006011c01d801712ba4304a5d80bc8033065466280031a9a002c069801d092a003400c85d9006a10942278195198a570400f89870062081444586db0dce0c6c18c812926fa03ec7748efd1dea15ac0784031832a1a241069532803f023c005800d21620064ae0926f003a12542eb85d10bb200d422780750d6613d40fb864d0d12083485695e7138e3b3200ec195003e00d4246801d01a6006401a844f001a175c4c3800b006e3b5a014cbaf176a13342658ab5176e2eea00ec195198a000c6a680d30016003400c90b1044206548fa95c124de00d422780b721e2261c24685d9084a10a4082801d0cca56a415b8023241a1494d2295e7039e0144109402382e60e0c8d8401d81a602dc02287a30f36649c3a9834d02e600e419240198016023c069800d006a10942278195198a0064133801d001242c4937871321a20124008848d0046012c76a829b0b5604140b083a9075e0ed427f80310bb61b1c3dc834d0ea63b74014805b2145012e00580d3004600d40068425032a331400c8267089e007400487130092004424690d12b2604cc0828f0501f6042a011c00b006a00342128195198a0064133844f003a002438980490022007e2c9800080232ec43638bb7003e008c0088bac8093034c1038986806b06546628003006a00fc6a04035811e124401a801d0bbe0124234804b020202ea025c00d006a124421686d30bae00742ef85d1021a1812024c00d006a124421686d3003a49bcae085df0ba24b940b94035885a065466280031a9a034c248800d0da6124c4f280e10a2a126c00490d1006a02cc27f4035801649bc85880092e3900760ca8cc51a9a) (q (ReplayFast.packedGroup 3 0x340058007216249bc004800103665704110803d002601440088495000a16ac3d19a950799004e0018195198a002c00380af000200d40074005800606cc003800b001a001405d84252b8217442ec80af00a649bc01199e08023002c00181b3000a001c05d90b124de000424686890096032c01c8033017d001600380af0002000c0ca8cc5000a003e00b803133a60052002c007001602bc9378131216209bc01f80090002000c0ca8cc5001a17149dd8161007a0014007801333b20052007c01d0032006c2b884e50e2217d48ff4007800e000400780b3001a004400480af0b26017c02a92e2802302bc005800924de) (ReplayFast.packedGroup 1 0x8da02bc0058195216249bc00480070002000c6628005003e058400740058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41319 : (runProg 6 (evenMask 217) (s41319,get4 s41319 0) p41319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h72 h74 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s41319 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3449,(R (R Z7793 u52 52) u116 116),(R u1 Z3 1)⟩,⟨Z898,(R (R Z4824 u8 8) u72 72),Z898,Z898⟩,⟨Z1642,Z5596,Z1642,Z1642⟩,⟨(R u101 Z2738 101),(R (R Z7106 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z191,Z3749,Z191,Z191⟩,⟨Z1114,Z4915,Z1114,Z1114⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6727 u52 52) u116 116),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R Z2884 u52 52),Z7364,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z608,(R (R Z4035 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1253 u72 72),Z5024,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2329,Z6876,Z2329,Z2329⟩,⟨(R u121 Z3149 121),Z7481,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z729,(R (R Z4749 u8 8) u72 72),Z729,Z729⟩,⟨Z1515,Z5218,Z1515,Z1515⟩,⟨(R u44 Z2447 44),(R (R Z6978 u52 52) u116 116),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3277,(R (R Z7620 u21 21) u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,(R (R Z7833 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z927,(R (R Z4850 u8 8) u72 72),Z927,Z927⟩,⟨Z1658,Z5691,Z1658,Z1658⟩,⟨Z2784,Z7142,Z2784,Z2784⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3816,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1146 u85 85),Z4934,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2106 121),Z6777,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2916 57),(R (R Z7388 u52 52) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z656,Z4182,Z656,Z656⟩,⟨(R u91 Z1388 91),Z5052,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2367,(R (R Z6897 u52 52) u116 116),Z2367,Z2367⟩,⟨Z3194,Z7506,Z3194,Z3194⟩⟩,⟨⟨Z765,(R (R Z4766 u8 8) u72 72),Z765,Z765⟩,⟨Z1536,(R Z5373 u36 36),Z1536,Z1536⟩,⟨Z2476,Z7014,Z2476,Z2476⟩,⟨Z3299,Z7655,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3596,(R (R Z7850 u52 52) u116 116),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z977 91),(R (R Z4872 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1801,Z5751,Z1801,Z1801⟩,⟨Z2824,Z7171,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z443 65),Z3862,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1199,Z4957,Z1199,Z1199⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z6812 u21 21) u85 85),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u57 Z2953 57),(R (R Z7415 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z679,Z4542,Z679,Z679⟩,⟨(R u91 Z1425 91),Z5116,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2402,(R (R Z6933 u21 21) u85 85),Z2402,Z2402⟩,⟨Z3210,(R (R Z7561 u52 52) u116 116),Z3210,Z3210⟩⟩,⟨⟨Z789,(R (R Z4784 u8 8) u72 72),Z789,Z789⟩,⟨Z1552,Z5431,Z1552,Z1552⟩,⟨(R u121 Z2532 121),Z7036,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3316,(R (R Z7682 u52 52) u116 116),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1029,(R (R Z4898 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R u37 Z1888 37) u38 38),Z5832,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2855 u103 103),(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3975 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1227 u8 8),Z4990,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6850,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R (R (R Z3099 u108 108) u116 116) u123 123),Z7441,(R (R (R Z3099 u108 108) u116 116) u123 123),(R (R (R Z3099 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z705,(R (R Z4733 u8 8) u72 72),Z705,Z705⟩,⟨(R (R Z1499 u85 85) u89 89),Z5174,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2430 u103 103),Z6954,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R Z3260 u123 123),(R (R Z7587 u21 21) u85 85),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z819,(R (R Z4802 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1592 91),Z5477,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7078 u52 52) u116 116),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,⟨Z3382,Z7771,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3471,Z7803,(R u1 Z10 1)⟩,⟨Z909,(R (R Z4830 u8 8) u72 72),Z909,Z909⟩,⟨Z1646,(R Z5615 u36 36),Z1646,Z1646⟩,⟨Z2764,Z7112,Z2764,Z2764⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3754,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1134,Z4919,Z1134,Z1134⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z6735 u21 21) u85 85),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2893,Z7368,Z2893,Z2893⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4050,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1344,Z5029,Z1344,Z1344⟩,⟨Z2348,Z6881,Z2348,Z2348⟩,⟨Z3168,Z7486,Z3168,Z3168⟩⟩,⟨⟨Z749,(R (R Z4753 u8 8) u72 72),Z749,Z749⟩,⟨Z1520,Z5292,Z1520,Z1520⟩,⟨Z2451,(R (R Z6988 u52 52) u116 116),Z2451,Z2451⟩,⟨Z3282,(R (R Z7624 u21 21) u85 85),Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z35,Z3550,(R (R Z7837 u52 52) u116 116),Z35⟩,⟨Z932,(R (R Z4856 u8 8) u72 72),Z932,Z932⟩,⟨(R u98 Z1754 98),(R Z5713 u36 36),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2792,Z7149,Z2792,Z2792⟩⟩,⟨⟨(R Z322 u8 8),Z3823,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1170 u21 21),Z4941,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2118 44),(R (R Z6789 u52 52) u116 116),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2932 121),(R (R Z7393 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,Z4246,Z666,Z666⟩,⟨(R u27 Z1396 27),(R Z5063 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2376 u102 102),(R (R Z6919 u21 21) u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3198,Z7533,Z3198,Z3198⟩⟩,⟨⟨Z772,(R (R Z4771 u8 8) u72 72),Z772,Z772⟩,⟨Z1540,(R Z5381 u36 36),Z1540,Z1540⟩,⟨(R Z2483 u108 108),Z7024,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3303,Z7661,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z985,(R (R Z4878 u8 8) u72 72),Z985,Z985⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5767 u36 36),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2831,Z7301,Z2831,Z2831⟩⟩,⟨⟨(R u10 Z460 10),Z3874,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1203,Z4962,Z1203,Z1203⟩,⟨(R u44 Z2224 44),(R (R Z6816 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2975 121),(R (R Z7420 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4578 u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1429 91),Z5123,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2407,Z6940,Z2407,Z2407⟩,⟨(R Z3234 u59 59),(R (R Z7572 u21 21) u85 85),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4788 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1560 27),Z5443,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2564 u34 34) u52 52),Z7059,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,⟨Z3351,Z7699,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3691,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1039 u116 116),(R (R Z4902 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z5850,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,⟨Z2859,Z7334,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3990 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,Z5007,Z1232,Z1232⟩,⟨(R u37 Z2285 37),Z6854,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u123 123),(R (R Z7457 u52 52) u116 116),(R (R (R Z3103 u108 108) u116 116) u123 123),(R (R (R Z3103 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z712,(R (R Z4737 u8 8) u72 72),Z712,Z712⟩,⟨Z1503,Z5187,Z1503,Z1503⟩,⟨Z2435,(R (R Z6962 u21 21) u85 85),Z2435,Z2435⟩,⟨Z3265,(R (R (R (R Z7601 u21 21) u52 52) u85 85) u116 116),Z3265,Z3265⟩⟩,⟨⟨Z826,(R (R Z4806 u8 8) u72 72),Z826,Z826⟩,⟨Z1606,Z5490,Z1606,Z1606⟩,⟨Z2639,Z7083,Z2639,Z2639⟩,⟨Z3388,Z7775,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z7807,(R u1 Z18 1)⟩,⟨Z916,(R (R Z4838 u8 8) u72 72),Z916,Z916⟩,⟨Z1650,Z5636,Z1650,Z1650⟩,⟨(R Z2774 u38 38),Z7119,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3778,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1138,Z4925,Z1138,Z1138⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z6766 u21 21) u85 85),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2900,(R (R Z7373 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨Z621,Z4094,Z621,Z621⟩,⟨(R (R Z1356 u74 74) u89 89),Z5035,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2354 u38 38),Z6886,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3178,(R (R Z7492 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z754,(R (R Z4757 u8 8) u72 72),Z754,Z754⟩,⟨Z1527,Z5348,Z1527,Z1527⟩,⟨Z2455,Z7004,Z2455,Z2455⟩,⟨Z3291,(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3568,Z7841,(R u10 (R u1 Z40 1) 10)⟩,⟨(R u27 Z941 27),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5734,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R Z2802 u102 102),Z7162,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z343,Z3829,Z343,Z343⟩,⟨Z1183,Z4945,Z1183,Z1183⟩,⟨(R u98 Z2160 98),Z6798,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2942 121),(R (R Z7398 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,(R Z4330 u36 36),Z671,Z671⟩,⟨(R u27 Z1400 27),Z5084,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2381 u102 102),Z6924,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3202,Z7538,Z3202,Z3202⟩⟩,⟨⟨Z776,(R (R Z4775 u8 8) u72 72),Z776,Z776⟩,⟨Z1544,Z5387,Z1544,Z1544⟩,⟨(R Z2487 u108 108),Z7028,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3308,Z7665,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1001,(R (R Z4882 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u98 Z1848 98),(R Z5787 u36 36),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2837,Z7314,Z2837,Z2837⟩⟩,⟨⟨(R u10 Z480 10),Z3880,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1210,Z4968,Z1210,Z1210⟩,⟨(R u44 Z2230 44),Z6823,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2979 121),Z7426,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z687,Z4666,Z687,Z687⟩,⟨(R (R Z1469 u21 21) u25 25),Z5136,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2414,Z6944,Z2414,Z2414⟩,⟨Z3245,(R (R Z7577 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨Z804,(R (R Z4792 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1571 27),Z5462,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u98 Z2577 98),Z7066,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3357,Z7703,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3726,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1106,Z4906,Z1106,Z1106⟩,⟨(R u37 Z1962 37),Z5870,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2867,(R (R Z7339 u52 52) u116 116),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4006 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1240,(R Z5012 u36 36),Z1240,Z1240⟩,⟨(R u101 Z2310 101),Z6861,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3118 57),Z7467,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z719 u74 74),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1507,Z5191,Z1507,Z1507⟩,⟨Z2439,(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116),Z2439,Z2439⟩,⟨Z3269,(R (R Z7606 u21 21) u85 85),Z3269,Z3269⟩⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R (R Z4812 u8 8) u72 72),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨Z1621,Z5504,Z1621,Z1621⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7096 u21 21) u85 85),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,⟨Z3415,Z7785,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,Z7811,(R u65 Z22 65)⟩,⟨Z922,(R (R Z4845 u8 8) u72 72),Z922,Z922⟩,⟨Z1654,Z5659,Z1654,Z1654⟩,⟨(R Z2779 u38 38),Z7137,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3810,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1142 u85 85),Z4929,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u121 Z2093 121),Z6773,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2907 u116 116),(R (R Z7384 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z647,(R Z4150 u36 36),Z647,Z647⟩,⟨(R u91 Z1379 91),Z5040,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2359,Z6892,Z2359,Z2359⟩,⟨Z3187,(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),Z3187,Z3187⟩⟩,⟨⟨Z759,(R (R Z4761 u8 8) u72 72),Z759,Z759⟩,⟨Z1531,Z5359,Z1531,Z1531⟩,⟨Z2469,Z7008,Z2469,Z2469⟩,⟨Z3295,Z7637,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3577,Z7846,(R u65 Z64 65)⟩,⟨(R u91 Z967 91),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1788 u36 36),Z5747,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,(R (R Z7167 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3858,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1195 u85 85),Z4951,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2207,(R (R Z6806 u21 21) u85 85),Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z7410,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z675,Z4406,Z675,Z675⟩,⟨(R u91 Z1421 91),(R Z5092 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,Z6929,Z2389,Z2389⟩,⟨Z3206,Z7555,Z3206,Z3206⟩⟩,⟨⟨Z781,(R (R Z4780 u8 8) u72 72),Z781,Z781⟩,⟨Z1548,Z5400,Z1548,Z1548⟩,⟨(R u121 Z2519 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3312,Z7676,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,(R (R Z4886 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u37 Z1879 37),Z5798,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2845,(R (R Z7321 u21 21) u85 85),Z2845,Z2845⟩⟩,⟨⟨(R u10 Z484 10),Z3884,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1219,Z4980,Z1219,Z1219⟩,⟨(R u44 Z2239 44),Z6833,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2998,Z7435,Z2998,Z2998⟩⟩,⟨⟨Z691,Z4719,Z691,Z691⟩,⟨(R (R Z1494 u85 85) u89 89),Z5146,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2421,Z6948,Z2421,Z2421⟩,⟨Z3252,(R (R Z7583 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z810,(R (R Z4798 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1585 91),(R Z5470 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u98 Z2587 98),Z7071,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3375,Z7721,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z187,Z3743,Z187,Z187⟩,⟨Z1110,(R Z4911 u36 36),Z1110,Z1110⟩,⟨(R u37 Z1972 37),Z6717,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2874,Z7347,Z2874,Z2874⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4021 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1249,(R Z5018 u36 36),Z1249,Z1249⟩,⟨(R u101 Z2317 101),Z6872,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),Z7477,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4745 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1511,Z5199,Z1511,Z1511⟩,⟨Z2443,Z6973,Z2443,Z2443⟩,⟨Z3273,(R (R Z7610 u21 21) u85 85),Z3273,Z3273⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1629,Z5587,Z1629,Z1629⟩,⟨(R u37 Z2708 37),(R (R Z7102 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3441,Z7789,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,Z7794,(R u1 Z5 1)⟩,⟨Z901,(R (R Z4825 u8 8) u72 72),Z901,Z901⟩,⟨Z1643,Z5601,Z1643,Z1643⟩,⟨(R u101 Z2740 101),Z7107,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z192 u72 72),Z3750,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1115,Z4916,Z1115,Z1115⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6728,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2887,Z7365,Z2887,Z2887⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4038 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1307,Z5026,Z1307,Z1307⟩,⟨Z2341,(R (R Z6878 u52 52) u116 116),Z2341,Z2341⟩,⟨(R u121 Z3150 121),(R (R Z7483 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z732,(R (R Z4750 u8 8) u72 72),Z732,Z732⟩,⟨Z1517,Z5239,Z1517,Z1517⟩,⟨(R u44 Z2448 44),Z6979,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3279,(R (R Z7621 u21 21) u85 85),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3545,Z7834,(R u65 Z29 65)⟩,⟨Z929,(R (R Z4851 u8 8) u72 72),Z929,Z929⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5703,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2786,Z7143,Z2786,Z2786⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3817,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1147,Z4935,Z1147,Z1147⟩,⟨(R u121 Z2109 121),Z6778,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2923 57),Z7389,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z657,Z4210,Z657,Z657⟩,⟨(R u91 Z1390 91),Z5054,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,Z6898,Z2368,Z2368⟩,⟨Z3195,Z7507,Z3195,Z3195⟩⟩,⟨⟨Z768,(R (R Z4767 u8 8) u72 72),Z768,Z768⟩,⟨Z1537,(R Z5374 u36 36),Z1537,Z1537⟩,⟨Z2477,Z7015,Z2477,Z2477⟩,⟨Z3300,(R (R Z7656 u52 52) u116 116),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z88,Z3599,(R (R Z7851 u52 52) u116 116),Z88⟩,⟨(R u91 Z979 91),(R (R Z4873 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1811,(R Z5761 u36 36),Z1811,Z1811⟩,⟨Z2827,(R (R Z7294 u21 21) u85 85),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1200 u85 85),Z4958,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z6813 u21 21) u85 85),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u57 Z2955 57),(R (R Z7417 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z680,Z4546,Z680,Z680⟩,⟨(R u91 Z1426 91),(R Z5117 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2403,Z6934,Z2403,Z2403⟩,⟨Z3211,(R (R Z7567 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z790,(R (R Z4785 u8 8) u72 72),Z790,Z790⟩,⟨(R u27 Z1554 27),Z5432,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2537 u97 97),(R (R Z7055 u21 21) u85 85),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3317,(R (R Z7683 u52 52) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1032,(R (R Z4899 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1901 101),Z5834,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2856 u103 103),(R (R Z7330 u21 21) u85 85),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3978 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1228,Z5001,Z1228,Z1228⟩,⟨Z2276,Z6851,Z2276,Z2276⟩,⟨(R (R Z3100 u116 116) u123 123),Z7453,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z706,(R (R Z4734 u8 8) u72 72),Z706,Z706⟩,⟨Z1500,Z5175,Z1500,Z1500⟩,⟨(R Z2432 u103 103),Z6958,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R Z3262 u123 123),(R (R Z7597 u21 21) u85 85),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z822,(R (R (R Z4803 u8 8) u36 36) u72 72),Z822,Z822⟩,⟨(R u91 Z1596 91),Z5478,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2632,Z7079,Z2632,Z2632⟩,⟨Z3384,(R (R Z7772 u52 52) u116 116),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3472,(R (R Z7804 u52 52) u116 116),(R u1 Z11 1)⟩,⟨Z910,(R (R Z4831 u8 8) u72 72),Z910,Z910⟩,⟨Z1647,Z5628,Z1647,Z1647⟩,⟨Z2766,Z7113,Z2766,Z2766⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3756,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1135,Z4920,Z1135,Z1135⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6743,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2894,Z7369,Z2894,Z2894⟩⟩,⟨⟨(R Z616 u108 108),Z4054,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1348,Z5032,Z1348,Z1348⟩,⟨(R Z2350 u38 38),Z6882,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3172,Z7488,Z3172,Z3172⟩⟩,⟨⟨Z751,(R (R Z4754 u8 8) u72 72),Z751,Z751⟩,⟨Z1521,Z5323,Z1521,Z1521⟩,⟨(R u44 Z2452 44),Z6990,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3283,(R (R Z7625 u21 21) u85 85),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,(R (R Z7838 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z933,(R (R Z4857 u8 8) u72 72),Z933,Z933⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z5714 u36 36),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2794,(R (R Z7159 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨(R Z323 u8 8),Z3824,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1173,(R Z4942 u36 36),Z1173,Z1173⟩,⟨(R u44 Z2129 44),Z6790,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2933 121),(R (R Z7394 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z668,Z4250,Z668,Z668⟩,⟨(R u27 Z1397 27),Z5066,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2377 u102 102),Z6920,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3199,Z7534,Z3199,Z3199⟩⟩,⟨⟨Z773,(R (R Z4772 u8 8) u72 72),Z773,Z773⟩,⟨Z1541,Z5382,Z1541,Z1541⟩,⟨(R Z2484 u108 108),Z7025,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3305,Z7662,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,(R (R Z4879 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1815 u97 97),(R Z5771 u36 36),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2833,(R (R Z7303 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u10 Z471 10),Z3875,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1205,Z4963,Z1205,Z1205⟩,⟨(R u44 Z2226 44),(R (R Z6817 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2976 121),(R (R Z7421 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4634,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1430 91),Z5125,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2409,Z6941,Z2409,Z2409⟩,⟨(R Z3236 u59 59),(R (R Z7573 u21 21) u85 85),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1565 27),Z5452,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2567 u34 34) u52 52),Z7060,(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,⟨Z3352,Z7700,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3692,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1040 u116 116),(R (R Z4903 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1959 37),Z5851,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2861,Z7335,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3994 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1234,Z5008,Z1234,Z1234⟩,⟨(R u37 Z2291 37),Z6855,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),Z7458,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z713,(R (R Z4738 u8 8) u72 72),Z713,Z713⟩,⟨Z1504,Z5188,Z1504,Z1504⟩,⟨(R u44 Z2436 44),(R (R Z6963 u21 21) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3266,(R (R Z7602 u21 21) u85 85),Z3266,Z3266⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4809 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1614,Z5491,Z1614,Z1614⟩,⟨(R (R Z2641 u116 116) u123 123),Z7089,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,⟨Z3390,Z7782,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R (R Z7808 u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z918,(R (R Z4840 u8 8) u72 72),Z918,Z918⟩,⟨Z1651,Z5648,Z1651,Z1651⟩,⟨(R Z2776 u38 38),Z7122,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z247,Z3780,Z247,Z247⟩,⟨Z1139,Z4926,Z1139,Z1139⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6767,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨Z2901,Z7374,Z2901,Z2901⟩⟩,⟨⟨Z640,Z4107,Z640,Z640⟩,⟨(R (R Z1357 u74 74) u89 89),Z5036,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2355 u38 38),Z6887,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3180,(R (R Z7493 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z755,(R (R (R Z4758 u8 8) u36 36) u72 72),Z755,Z755⟩,⟨Z1528,Z5350,Z1528,Z1528⟩,⟨Z2463,(R (R Z7005 u52 52) u116 116),Z2463,Z2463⟩,⟨Z3292,(R (R (R (R Z7629 u21 21) u52 52) u85 85) u116 116),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,(R (R Z7843 u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R u27 Z945 27),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5735,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R Z2803 u102 102),(R (R Z7163 u52 52) u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z347 u72 72),Z3830,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1184,Z4947,Z1184,Z1184⟩,⟨(R (R Z2166 u74 74) u108 108),Z6800,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7403,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u10 Z672 10),Z4342,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1401 27),Z5089,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,Z6926,Z2382,Z2382⟩,⟨Z3203,Z7544,Z3203,Z3203⟩⟩,⟨⟨Z777,(R (R Z4776 u8 8) u72 72),Z777,Z777⟩,⟨Z1545,Z5390,Z1545,Z1545⟩,⟨(R u57 Z2490 57),Z7029,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3309,Z7673,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1003,(R (R Z4883 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1851,Z5789,Z1851,Z1851⟩,⟨Z2839,Z7315,Z2839,Z2839⟩⟩,⟨⟨(R u10 Z481 10),Z3881,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1212,Z4970,Z1212,Z1212⟩,⟨(R u44 Z2233 44),Z6824,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2980 121),Z7428,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4670,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R Z1470 u25 25),Z5141,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2415,Z6945,Z2415,Z2415⟩,⟨Z3246,(R (R Z7579 u21 21) u85 85),Z3246,Z3246⟩⟩,⟨⟨Z806,(R (R Z4795 u8 8) u72 72),Z806,Z806⟩,⟨(R u27 Z1572 27),(R Z5464 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u98 Z2584 98),Z7068,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3359,Z7704,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z176,Z3727,Z176,Z176⟩,⟨Z1107,Z4908,Z1107,Z1107⟩,⟨(R u37 Z1969 37),Z5871,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2868,Z7340,Z2868,Z2868⟩⟩,⟨⟨Z560,(R (R (R Z4010 u8 8) u36 36) u72 72),Z560,Z560⟩,⟨Z1242,(R Z5013 u36 36),Z1242,Z1242⟩,⟨(R u101 Z2311 101),Z6869,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3132 121),Z7474,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4742 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1508,Z5192,Z1508,Z1508⟩,⟨(R u44 Z2440 44),(R (R Z6968 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3270,(R (R Z7607 u21 21) u85 85),Z3270,Z3270⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4813 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1622,Z5505,Z1622,Z1622⟩,⟨Z2700,(R (R Z7098 u21 21) u85 85),Z2700,Z2700⟩,⟨Z3417,Z7786,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R (R Z7812 u52 52) u116 116),(R u65 Z24 65)⟩,⟨Z924,(R (R Z4846 u8 8) u72 72),Z924,Z924⟩,⟨Z1655,Z5661,Z1655,Z1655⟩,⟨Z2780,Z7139,Z2780,Z2780⟩⟩,⟨⟨(R Z272 u38 38),Z3811,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1143 u85 85),Z4930,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2096 121),Z6774,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2908 u116 116),Z7385,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z648,Z4154,Z648,Z648⟩,⟨(R u91 Z1380 91),Z5041,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2361,Z6893,Z2361,Z2361⟩,⟨Z3188,(R (R Z7498 u21 21) u85 85),Z3188,Z3188⟩⟩,⟨⟨Z760,(R (R Z4762 u8 8) u72 72),Z760,Z760⟩,⟨Z1532,Z5369,Z1532,Z1532⟩,⟨Z2470,Z7010,Z2470,Z2470⟩,⟨Z3296,Z7638,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3578,Z7847,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z970 91),(R (R Z4868 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1791,Z5748,Z1791,Z1791⟩,⟨Z2808,(R (R Z7168 u52 52) u116 116),Z2808,Z2808⟩⟩,⟨⟨(R Z352 u103 103),Z3859,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1196 u85 85),Z4953,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2209,(R (R Z6807 u21 21) u85 85),Z2209,Z2209⟩,⟨(R u57 Z2950 57),(R (R Z7411 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4430 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1422 91),Z5098,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2392,Z6930,Z2392,Z2392⟩,⟨Z3207,Z7558,Z3207,Z3207⟩⟩,⟨⟨Z783,(R (R Z4781 u8 8) u72 72),Z783,Z783⟩,⟨Z1549,Z5412,Z1549,Z1549⟩,⟨(R u121 Z2523 121),(R (R Z7033 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3313,(R (R Z7678 u52 52) u116 116),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1021,(R (R Z4887 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u37 Z1880 37),Z5799,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2847,(R (R Z7323 u21 21) u85 85),Z2847,Z2847⟩⟩,⟨⟨(R u10 Z485 10),Z3886,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1224 u8 8),Z4985,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2242 44),(R (R Z6835 u52 52) u116 116),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3052,Z7438,Z3052,Z3052⟩⟩,⟨⟨Z699,Z4722,Z699,Z699⟩,⟨(R (R Z1495 u85 85) u89 89),Z5147,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2424,Z6950,Z2424,Z2424⟩,⟨Z3257,(R (R (R (R Z7584 u21 21) u52 52) u85 85) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z813,(R (R Z4799 u8 8) u72 72),Z813,Z813⟩,⟨(R u91 Z1586 91),(R Z5471 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2589 u116 116),Z7073,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3376,(R (R Z7727 u52 52) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3745,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1111,Z4912,Z1111,Z1111⟩,⟨(R u37 Z1973 37),(R (R Z6718 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2875,(R (R Z7349 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4022 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R Z1250 u72 72),(R Z5019 u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2320 101),Z6873,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3142 121),Z7478,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z724,(R (R Z4746 u8 8) u72 72),Z724,Z724⟩,⟨Z1512,Z5201,Z1512,Z1512⟩,⟨Z2444,Z6974,Z2444,Z2444⟩,⟨Z3274,(R (R Z7611 u21 21) u85 85),Z3274,Z3274⟩⟩,⟨⟨Z883,(R (R Z4819 u8 8) u72 72),Z883,Z883⟩,⟨Z1635,(R Z5588 u36 36),Z1635,Z1635⟩,⟨(R u101 Z2729 101),(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3443,Z7790,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3469,Z7795,(R u1 Z8 1)⟩,⟨Z904,(R (R Z4826 u8 8) u72 72),Z904,Z904⟩,⟨Z1644,Z5604,Z1644,Z1644⟩,⟨(R Z2748 u85 85),Z7109,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z193 u72 72),Z3752,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1132,Z4917,Z1132,Z1132⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6729,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2888,(R (R Z7366 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4042 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u10 Z1324 10),Z5027,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2342,(R (R Z6879 u52 52) u116 116),Z2342,Z2342⟩,⟨Z3155,(R (R Z7484 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨Z733,(R (R Z4751 u8 8) u72 72),Z733,Z733⟩,⟨Z1518,(R Z5269 u36 36),Z1518,Z1518⟩,⟨Z2449,Z6983,Z2449,Z2449⟩,⟨Z3280,(R (R Z7622 u21 21) u85 85),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7835,(R u65 Z31 65)⟩,⟨Z930,(R (R Z4852 u8 8) u72 72),Z930,Z930⟩,⟨(R u98 Z1752 98),(R Z5709 u36 36),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2788,Z7144,Z2788,Z2788⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨Z1148,Z4936,Z1148,Z1148⟩,⟨(R Z2112 u97 97),Z6779,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7390,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z660,(R Z4214 u36 36),Z660,Z660⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5055,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2371,Z6917,Z2371,Z2371⟩,⟨Z3196,Z7520,Z3196,Z3196⟩⟩,⟨⟨Z770,(R (R Z4769 u8 8) u72 72),Z770,Z770⟩,⟨Z1538,(R Z5379 u36 36),Z1538,Z1538⟩,⟨Z2481,Z7022,Z2481,Z2481⟩,⟨Z3301,Z7657,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3602,Z7852,(R u1 Z89 1)⟩,⟨(R u91 Z980 91),(R (R Z4874 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5764 u36 36),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2829,Z7296,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z450 65),Z3868,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1201,Z4959,Z1201,Z1201⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u121 Z2973 121),(R (R Z7418 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z681,Z4550,Z681,Z681⟩,⟨(R u91 Z1427 91),Z5119,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2404,Z6935,Z2404,Z2404⟩,⟨Z3219,(R (R Z7569 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z796,(R (R Z4786 u8 8) u72 72),Z796,Z796⟩,⟨(R u27 Z1558 27),Z5436,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2541,Z7056,Z2541,Z2541⟩,⟨Z3339,(R (R Z7684 u52 52) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3689,Z139,Z139⟩,⟨(R Z1037 u116 116),(R (R Z4900 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1902 101),Z5847,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2857 u103 103),(R (R Z7331 u21 21) u85 85),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3982 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1229,Z5004,Z1229,Z1229⟩,⟨(R u37 Z2278 37),(R (R Z6852 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3101 u108 108) u123 123),Z7455,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z707,(R (R Z4735 u8 8) u72 72),Z707,Z707⟩,⟨Z1501,Z5177,Z1501,Z1501⟩,⟨(R Z2433 u103 103),(R (R Z6959 u21 21) u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3263 u123 123),(R (R Z7599 u21 21) u85 85),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4804 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1597 91),Z5484,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2633,Z7080,Z2633,Z2633⟩,⟨Z3385,Z7773,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3475,Z7805,(R u1 Z15 1)⟩,⟨Z913,(R (R Z4834 u8 8) u72 72),Z913,Z913⟩,⟨Z1648,Z5630,Z1648,Z1648⟩,⟨Z2768,(R (R Z7114 u52 52) u116 116),Z2768,Z2768⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3757,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1136,Z4922,Z1136,Z1136⟩,⟨Z2054,(R (R Z6744 u52 52) u116 116),Z2054,Z2054⟩,⟨Z2895,Z7371,Z2895,Z2895⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4078,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5033,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2351 u38 38),Z6883,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3173,(R (R Z7489 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨Z752,(R (R Z4755 u8 8) u72 72),Z752,Z752⟩,⟨Z1524,Z5328,Z1524,Z1524⟩,⟨(R u44 Z2453 44),Z7001,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3284,(R (R Z7626 u21 21) u85 85),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3563,(R (R Z7839 u52 52) u116 116),(R u10 (R u1 Z37 1) 10)⟩,⟨Z934,(R (R Z4858 u8 8) u72 72),Z934,Z934⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z5715 u36 36),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2797,Z7160,Z2797,Z2797⟩⟩,⟨⟨(R Z324 u8 8),Z3826,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1180,Z4943,Z1180,Z1180⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6792,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2939 121),Z7395,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z669,Z4314,Z669,Z669⟩,⟨(R u27 Z1398 27),Z5073,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2379 u102 102),Z6921,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3200,Z7536,Z3200,Z3200⟩⟩,⟨⟨Z774,(R (R Z4773 u8 8) u72 72),Z774,Z774⟩,⟨Z1542,Z5383,Z1542,Z1542⟩,⟨Z2485,Z7026,Z2485,Z2485⟩,⟨Z3306,(R (R Z7663 u52 52) u116 116),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z992,(R (R Z4880 u8 8) u72 72),Z992,Z992⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5783 u36 36),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2834,(R (R Z7307 u21 21) u85 85),Z2834,Z2834⟩⟩,⟨⟨(R u10 Z475 10),Z3876,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1206,Z4964,Z1206,Z1206⟩,⟨(R u44 Z2227 44),Z6820,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2977 121),(R (R Z7422 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z685,Z4658,Z685,Z685⟩,⟨Z1446,Z5127,Z1446,Z1446⟩,⟨Z2411,(R (R Z6942 u52 52) u116 116),Z2411,Z2411⟩,⟨Z3239,(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),Z3239,Z3239⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4790 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1566 27),Z5455,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u98 Z2573 98),(R (R Z7064 u52 52) u116 116),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3353,(R (R Z7701 u52 52) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3694,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1041 u116 116),Z4904,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1960 37),Z5852,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2862,Z7337,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3998 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1236,Z5009,Z1236,Z1236⟩,⟨(R u101 Z2304 101),(R (R Z6859 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3112 57),Z7459,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z717,(R (R Z4739 u8 8) u72 72),Z717,Z717⟩,⟨Z1505,Z5189,Z1505,Z1505⟩,⟨Z2437,(R (R Z6965 u21 21) u85 85),Z2437,Z2437⟩,⟨Z3267,(R (R Z7603 u21 21) u85 85),Z3267,Z3267⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4810 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1618,Z5492,Z1618,Z1618⟩,⟨(R (R Z2642 u116 116) u123 123),Z7093,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,⟨Z3412,(R (R Z7783 u52 52) u116 116),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,Z7809,(R u65 Z20 65)⟩,⟨Z920,(R (R Z4842 u8 8) u72 72),Z920,Z920⟩,⟨Z1652,Z5650,Z1652,Z1652⟩,⟨(R Z2777 u38 38),(R (R Z7124 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3789,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1140,(R Z4927 u36 36),Z1140,Z1140⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6770,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2905,Z7375,Z2905,Z2905⟩⟩,⟨⟨Z643,Z4114,Z643,Z643⟩,⟨(R (R Z1358 u74 74) u89 89),Z5038,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2356,(R (R Z6888 u21 21) u85 85),Z2356,Z2356⟩,⟨Z3181,(R (R Z7495 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z757,(R (R Z4759 u8 8) u72 72),Z757,Z757⟩,⟨Z1529,Z5352,Z1529,Z1529⟩,⟨Z2464,Z7006,Z2464,Z2464⟩,⟨Z3293,(R (R Z7631 u21 21) u85 85),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3572,(R (R Z7844 u52 52) u116 116),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u27 Z954 27),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨(R Z2804 u102 102),Z7164,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3837,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1193,Z4948,Z1193,Z1193⟩,⟨Z2170,Z6801,Z2170,Z2170⟩,⟨Z2946,Z7406,Z2946,Z2946⟩⟩,⟨⟨Z673,Z4350,Z673,Z673⟩,⟨(R u27 Z1402 27),Z5090,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2383,Z6927,Z2383,Z2383⟩,⟨Z3204,Z7552,Z3204,Z3204⟩⟩,⟨⟨Z778,(R (R Z4777 u8 8) u72 72),Z778,Z778⟩,⟨Z1546,Z5393,Z1546,Z1546⟩,⟨(R u57 Z2503 57),Z7030,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3310,(R (R Z7674 u52 52) u116 116),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1011 u52 52),(R (R Z4884 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u98 Z1857 98),Z5792,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2841,Z7318,Z2841,Z2841⟩⟩,⟨⟨(R u10 Z482 10),Z3882,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1214,Z4972,Z1214,Z1214⟩,⟨(R u44 Z2235 44),(R (R Z6825 u52 52) u116 116),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2981 121),Z7429,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4710,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1476,Z5144,Z1476,Z1476⟩,⟨Z2418,(R (R Z6946 u21 21) u85 85),Z2418,Z2418⟩,⟨Z3247,(R (R Z7580 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨Z807,(R (R Z4796 u8 8) u72 72),Z807,Z807⟩,⟨(R u91 Z1580 91),(R Z5465 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2585,(R (R Z7069 u21 21) u85 85),Z2585,Z2585⟩,⟨Z3372,(R (R Z7719 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z177,Z3729,Z177,Z177⟩,⟨Z1108,Z4909,Z1108,Z1108⟩,⟨(R u37 Z1970 37),Z6715,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2869,Z7341,Z2869,Z2869⟩⟩,⟨⟨Z565,(R (R Z4014 u8 8) u72 72),Z565,Z565⟩,⟨Z1245,(R Z5014 u36 36),Z1245,Z1245⟩,⟨(R u101 Z2313 101),(R (R Z6870 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),(R (R Z7475 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z721,(R (R Z4743 u8 8) u72 72),Z721,Z721⟩,⟨Z1509,Z5196,Z1509,Z1509⟩,⟨(R u44 Z2441 44),(R (R Z6969 u21 21) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3271,(R (R (R (R Z7608 u21 21) u52 52) u85 85) u116 116),Z3271,Z3271⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4814 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1626,(R Z5547 u36 36),Z1626,Z1626⟩,⟨(R u37 Z2703 37),(R (R Z7099 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3418,(R (R Z7787 u52 52) u116 116),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R (R Z7813 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z925,(R (R Z4847 u8 8) u72 72),Z925,Z925⟩,⟨Z1656,(R Z5670 u36 36),Z1656,Z1656⟩,⟨Z2781,Z7140,Z2781,Z2781⟩⟩,⟨⟨(R Z294 u72 72),Z3813,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1144 u85 85),Z4932,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2100 121),(R (R Z6775 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2910 u116 116),Z7386,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z651,Z4158,Z651,Z651⟩,⟨(R u91 Z1381 91),Z5044,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2362,Z6895,Z2362,Z2362⟩,⟨Z3192,(R (R Z7499 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z761,(R (R Z4764 u8 8) u72 72),Z761,Z761⟩,⟨Z1534,Z5371,Z1534,Z1534⟩,⟨Z2471,(R (R Z7012 u52 52) u116 116),Z2471,Z2471⟩,⟨Z3297,Z7652,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,Z7848,(R u65 Z67 65)⟩,⟨(R u91 Z971 91),(R (R Z4869 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1799,Z5749,Z1799,Z1799⟩,⟨Z2811,(R (R Z7169 u52 52) u116 116),Z2811,Z2811⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨(R Z1197 u85 85),Z4955,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2211,(R (R Z6809 u21 21) u85 85),Z2211,Z2211⟩,⟨(R u57 Z2951 57),(R (R Z7412 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4526,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1423 91),Z5102,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2398,Z6931,Z2398,Z2398⟩,⟨Z3208,Z7559,Z3208,Z3208⟩⟩,⟨⟨Z784,(R (R Z4782 u8 8) u72 72),Z784,Z784⟩,⟨Z1550,Z5413,Z1550,Z1550⟩,⟨(R u121 Z2525 121),Z7034,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3314,Z7679,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1026,(R (R Z4888 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u37 Z1881 37),Z5820,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2850,(R (R Z7324 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u27 Z518 27),Z3888,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1225 u8 8),Z4987,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6837,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R (R Z3074 u52 52) u59 59),Z7439,(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨Z700,Z4726,Z700,Z700⟩,⟨(R Z1496 u89 89),(R Z5155 u36 36),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2427,Z6951,Z2427,Z2427⟩,⟨(R Z3258 u123 123),(R (R Z7585 u21 21) u85 85),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z815,(R (R Z4800 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1590 91),Z5473,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,Z7074,Z2594,Z2594⟩,⟨Z3378,(R (R Z7728 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3746,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1112,Z4913,Z1112,Z1112⟩,⟨(R u37 Z1974 37),Z6722,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2879,Z7351,Z2879,Z2879⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4023 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1251 u72 72),Z5021,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2322 101),(R (R Z6874 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3143 121),(R (R Z7479 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z726,(R (R Z4747 u8 8) u72 72),Z726,Z726⟩,⟨Z1513,Z5205,Z1513,Z1513⟩,⟨Z2445,Z6976,Z2445,Z2445⟩,⟨Z3275,(R (R Z7618 u21 21) u85 85),Z3275,Z3275⟩⟩,⟨⟨Z894,(R (R Z4822 u8 8) u72 72),Z894,Z894⟩,⟨Z1640,Z5591,Z1640,Z1640⟩,⟨(R u101 Z2732 101),(R (R Z7104 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3445,(R (R Z7791 u52 52) u116 116),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3470,Z7796,(R u1 Z9 1)⟩,⟨Z908,(R (R Z4827 u8 8) u72 72),Z908,Z908⟩,⟨Z1645,Z5606,Z1645,Z1645⟩,⟨Z2753,Z7110,Z2753,Z2753⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3753,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1133,Z4918,Z1133,Z1133⟩,⟨(R (R Z2035 u8 8) u38 38),Z6730,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2889,Z7367,Z2889,Z2889⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4046 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1329 u25 25),Z5028,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2345,(R (R Z6880 u52 52) u116 116),Z2345,Z2345⟩,⟨Z3158,(R (R Z7485 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z739,(R (R Z4752 u8 8) u72 72),Z739,Z739⟩,⟨Z1519,Z5282,Z1519,Z1519⟩,⟨Z2450,Z6986,Z2450,Z2450⟩,⟨Z3281,(R (R (R (R Z7623 u21 21) u52 52) u85 85) u116 116),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3547,Z7836,(R (R u65 Z34 65) u97 97)⟩,⟨Z931,(R (R Z4855 u8 8) u72 72),Z931,Z931⟩,⟨(R u98 Z1753 98),(R Z5710 u36 36),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2790,(R (R Z7148 u52 52) u116 116),Z2790,Z2790⟩⟩,⟨⟨Z320,Z3822,Z320,Z320⟩,⟨Z1158,Z4937,Z1158,Z1158⟩,⟨Z2117,(R (R Z6780 u21 21) u85 85),Z2117,Z2117⟩,⟨(R u121 Z2931 121),(R (R Z7392 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z665,Z4226,Z665,Z665⟩,⟨(R u27 Z1395 27),Z5056,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2374,Z6918,Z2374,Z2374⟩,⟨Z3197,Z7531,Z3197,Z3197⟩⟩,⟨⟨Z771,(R (R Z4770 u8 8) u72 72),Z771,Z771⟩,⟨Z1539,(R Z5380 u36 36),Z1539,Z1539⟩,⟨(R Z2482 u108 108),(R (R Z7023 u52 52) u116 116),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3302,Z7658,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3603,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z982 91),(R (R Z4876 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5765 u36 36),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2830,Z7298,Z2830,Z2830⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3873,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1202,Z4960,Z1202,Z1202⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z6815 u21 21) u85 85),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u121 Z2974 121),(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4574 u36 36),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1428 91),Z5120,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2406,Z6937,Z2406,Z2406⟩,⟨(R Z3233 u59 59),(R (R Z7570 u21 21) u85 85),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4787 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1559 27),Z5441,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2563 u52 52),Z7057,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3341,Z7697,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨(R Z1038 u116 116),(R (R Z4901 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1903 101),Z5849,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2858 u103 103),Z7332,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3986 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1231,Z5005,Z1231,Z1231⟩,⟨(R u37 Z2284 37),Z6853,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R (R (R Z3102 u108 108) u116 116) u123 123),Z7456,(R (R (R Z3102 u108 108) u116 116) u123 123),(R (R (R Z3102 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z711,(R (R Z4736 u8 8) u72 72),Z711,Z711⟩,⟨Z1502,Z5179,Z1502,Z1502⟩,⟨(R Z2434 u103 103),(R (R Z6960 u21 21) u85 85),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3264,(R (R Z7600 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4805 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1598 91),Z5485,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2636,(R (R Z7082 u21 21) u85 85),Z2636,Z2636⟩,⟨Z3386,Z7774,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3486,Z7806,(R u1 Z16 1)⟩,⟨Z914,(R (R Z4836 u8 8) u72 72),Z914,Z914⟩,⟨Z1649,Z5634,Z1649,Z1649⟩,⟨Z2771,Z7115,Z2771,Z2771⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3763,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1137,Z4924,Z1137,Z1137⟩,⟨(R (R Z2058 u102 102) u103 103),Z6745,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2899,Z7372,Z2899,Z2899⟩⟩,⟨⟨Z618,(R Z4082 u36 36),Z618,Z618⟩,⟨(R Z1355 u89 89),Z5034,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2353 u38 38),Z6885,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3174,(R (R Z7490 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z753,(R (R Z4756 u8 8) u72 72),Z753,Z753⟩,⟨Z1526,Z5341,Z1526,Z1526⟩,⟨(R u44 Z2454 44),Z7003,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3288,(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,Z7840,(R u1 Z38 1)⟩,⟨Z935,(R (R (R Z4860 u8 8) u36 36) u72 72),Z935,Z935⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z5716 u36 36),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R Z2800 u102 102),Z7161,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z326,Z3828,Z326,Z326⟩,⟨Z1182,Z4944,Z1182,Z1182⟩,⟨(R u98 Z2148 98),(R (R Z6793 u21 21) u85 85),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2940 121),Z7397,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z670,Z4318,Z670,Z670⟩,⟨(R u27 Z1399 27),Z5077,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2380 u102 102),Z6923,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3201,Z7537,Z3201,Z3201⟩⟩,⟨⟨Z775,(R (R (R Z4774 u8 8) u36 36) u72 72),Z775,Z775⟩,⟨Z1543,Z5386,Z1543,Z1543⟩,⟨(R Z2486 u108 108),(R (R Z7027 u52 52) u116 116),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3307,Z7664,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z995,(R (R Z4881 u8 8) u72 72),Z995,Z995⟩,⟨(R u98 Z1845 98),(R Z5785 u36 36),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2836,Z7312,Z2836,Z2836⟩⟩,⟨⟨(R u10 Z478 10),Z3879,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1208,Z4965,Z1208,Z1208⟩,⟨(R u44 Z2229 44),Z6821,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2978 121),Z7425,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z686,Z4662,Z686,Z686⟩,⟨Z1447,(R Z5128 u36 36),Z1447,Z1447⟩,⟨Z2412,Z6943,Z2412,Z2412⟩,⟨Z3240,(R (R Z7575 u21 21) u85 85),Z3240,Z3240⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4791 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1570 27),Z5457,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2574,Z7065,Z2574,Z2574⟩,⟨Z3355,Z7702,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3696,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1095,Z4905,Z1095,Z1095⟩,⟨(R u37 Z1961 37),Z5869,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2863,Z7338,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4002 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1238,Z5011,Z1238,Z1238⟩,⟨(R u101 Z2307 101),Z6860,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3117 57),Z7460,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4740 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1506,Z5190,Z1506,Z1506⟩,⟨Z2438,(R (R Z6966 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3268,(R (R Z7604 u21 21) u85 85),Z3268,Z3268⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4811 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1620,Z5503,Z1620,Z1620⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7095 u21 21) u85 85),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,⟨Z3413,Z7784,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7810,(R u65 Z21 65)⟩,⟨Z921,(R (R Z4843 u8 8) u72 72),Z921,Z921⟩,⟨Z1653,Z5656,Z1653,Z1653⟩,⟨(R Z2778 u38 38),Z7126,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3792,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1141,Z4928,Z1141,Z1141⟩,⟨(R (R Z2063 u72 72) u102 102),Z6771,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R Z2906 u116 116),Z7383,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z645,Z4146,Z645,Z645⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5039,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2358,Z6890,Z2358,Z2358⟩,⟨Z3186,(R (R Z7496 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨Z758,(R (R Z4760 u8 8) u72 72),Z758,Z758⟩,⟨Z1530,Z5354,Z1530,Z1530⟩,⟨Z2465,Z7007,Z2465,Z2465⟩,⟨Z3294,(R (R Z7632 u21 21) u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R (R Z7845 u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R u91 Z964 91),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1787 u36 36),Z5737,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2805 u102 102),Z7165,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3854,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1194,Z4950,Z1194,Z1194⟩,⟨(R u44 Z2175 44),Z6804,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2947 57),(R (R Z7407 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z674,Z4354,Z674,Z674⟩,⟨(R u27 Z1403 27),Z5091,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,(R (R Z6928 u52 52) u116 116),Z2388,Z2388⟩,⟨Z3205,Z7554,Z3205,Z3205⟩⟩,⟨⟨Z780,(R (R Z4778 u8 8) u72 72),Z780,Z780⟩,⟨Z1547,Z5394,Z1547,Z1547⟩,⟨(R u121 Z2516 121),(R (R Z7031 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3311,Z7675,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,(R (R Z4885 u8 8) u72 72),Z1016,Z1016⟩,⟨(R (R Z1869 u108 108) u116 116),Z5793,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2843,(R (R Z7320 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨(R u10 Z483 10),Z3883,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1216,Z4979,Z1216,Z1216⟩,⟨(R u44 Z2236 44),Z6827,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2982 121),(R (R Z7430 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4714,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1483,Z5145,Z1483,Z1483⟩,⟨Z2420,Z6947,Z2420,Z2420⟩,⟨Z3251,(R (R Z7582 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z809,(R (R Z4797 u8 8) u72 72),Z809,Z809⟩,⟨(R u91 Z1584 91),(R Z5469 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u98 Z2586 98),Z7070,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3373,Z7720,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z182,Z3742,Z182,Z182⟩,⟨Z1109,Z4910,Z1109,Z1109⟩,⟨(R u37 Z1971 37),Z6716,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2873,Z7344,Z2873,Z2873⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4018 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1248 u72 72),(R Z5015 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2316 101),Z6871,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),Z7476,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4744 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1510,(R Z5198 u36 36),Z1510,Z1510⟩,⟨(R u44 Z2442 44),(R (R Z6970 u21 21) u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3272,(R (R Z7609 u21 21) u85 85),Z3272,Z3272⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4815 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1628,Z5568,Z1628,Z1628⟩,⟨(R u37 Z2706 37),(R (R Z7101 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3420,Z7788,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,(R (R Z7814 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z926,(R (R (R Z4849 u8 8) u36 36) u72 72),Z926,Z926⟩,⟨Z1657,Z5677,Z1657,Z1657⟩,⟨Z2783,(R (R Z7141 u52 52) u116 116),Z2783,Z2783⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3814,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1145 u85 85),Z4933,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2102 121),Z6776,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2911 u116 116),Z7387,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z654,Z4178,Z654,Z654⟩,⟨(R u91 Z1387 91),Z5051,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2365,Z6896,Z2365,Z2365⟩,⟨Z3193,Z7503,Z3193,Z3193⟩⟩,⟨⟨Z764,(R (R Z4765 u8 8) u72 72),Z764,Z764⟩,⟨Z1535,Z5372,Z1535,Z1535⟩,⟨Z2475,Z7013,Z2475,Z2475⟩,⟨Z3298,Z7654,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3591,(R (R Z7849 u52 52) u116 116),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z973 91),(R (R Z4870 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1800,Z5750,Z1800,Z1800⟩,⟨Z2813,Z7170,Z2813,Z2813⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3861,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1198 u85 85),(R Z4956 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2214,(R (R Z6810 u21 21) u85 85),Z2214,Z2214⟩,⟨(R u57 Z2952 57),(R (R Z7414 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4538,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1424 91),Z5115,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z6932,Z2401,Z2401⟩,⟨Z3209,Z7560,Z3209,Z3209⟩⟩,⟨⟨Z787,(R (R Z4783 u8 8) u72 72),Z787,Z787⟩,⟨Z1551,Z5417,Z1551,Z1551⟩,⟨(R u121 Z2529 121),Z7035,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3315,Z7680,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,(R (R Z4891 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u37 Z1885 37),Z5822,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2853 u103 103),(R (R Z7327 u21 21) u85 85),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3974 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1226 u8 8),Z4989,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6848,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3091,(R (R Z7440 u52 52) u116 116),Z3091,Z3091⟩⟩,⟨⟨Z701,Z4730,Z701,Z701⟩,⟨(R (R Z1498 u85 85) u89 89),Z5168,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R Z2429 u103 103),Z6953,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R Z3259 u123 123),(R (R Z7586 u21 21) u85 85),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z816,(R (R Z4801 u8 8) u72 72),Z816,Z816⟩,⟨(R u91 Z1591 91),Z5474,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2616 u52 52) u59 59),Z7076,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,⟨Z3380,Z7770,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3747,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1113,Z4914,Z1113,Z1113⟩,⟨Z2011,Z6726,Z2011,Z2011⟩,⟨(R Z2881 u52 52),Z7362,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z596,(R (R Z4034 u8 8) u72 72),Z596,Z596⟩,⟨(R Z1252 u72 72),Z5022,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2325,Z6875,Z2325,Z2325⟩,⟨(R u121 Z3144 121),Z7480,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z728,(R (R Z4748 u8 8) u72 72),Z728,Z728⟩,⟨Z1514,Z5206,Z1514,Z1514⟩,⟨(R u44 Z2446 44),Z6977,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3276,(R (R (R (R Z7619 u21 21) u52 52) u85 85) u116 116),Z3276,Z3276⟩⟩,⟨⟨Z896,(R (R Z4823 u8 8) u72 72),Z896,Z896⟩,⟨Z1641,Z5594,Z1641,Z1641⟩,⟨(R u101 Z2734 101),(R (R Z7105 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3446,(R (R Z7792 u52 52) u116 116),Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41319 ok41319)
