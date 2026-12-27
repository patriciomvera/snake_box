import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s32997 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539273) (lf 57349) (lf 57349)) (node (lf 3557138473) (lf 139654084452478) (lf 3557138473) (lf 3557138473)) (node (lf 44535120453641) (lf 9298167914032467279916) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 130855172161606) (lf 16040960235) (lf 16040960235))) (node (node (lf 221195) (lf 3408249) (lf 221195) (lf 221195)) (node (lf 1071961176664227982) (lf 131954818285640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804037) (lf 9371954905720602493000) (lf 14832804037) (lf 14832804037)) (lf 2007251)) (node (node (lf 1253527) (lf 1116999920441557020) (lf 1253527) (lf 1253527)) (node (lf 16711622809) (lf 8486213928416270598172) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 16577495108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852565098911132447113276)) (node (node (lf 86441664369572614550765582) (lf 963877535123947578) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 9297969747952281223198) (lf 4228341791) (lf 4228341791)) (node (lf 15101304993) (lf 990866690986606600) (lf 15101304993) (lf 15101304993)) (lf 3424537))) (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 11342766215) (lf 1134992877669023772) (lf 11342766215) (lf 11342766215)) (node (lf 876635) (lf 1080966177230372916) (lf 876635) (lf 876635)) (node (lf 139104396091627) (lf 8707745986390446866446) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731948680) (lf 3277185) (lf 9731948680) (lf 9731948680)) (node (lf 1532083) (lf 138554572406908) (lf 1532083) (lf 1532083)) (node (lf 14967038103) (lf 9298185957018279116896) (lf 14967038103) (lf 14967038103)) (lf 7852564533)) (node (node (lf 32437673615379) (lf 878307491728326696) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738222026797) (lf 1080958479038251036) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218653) (lf 16577708126) (lf 139103322218653) (lf 139103322218653)) (lf 8523735103)) (node (node (lf 7010483411371519295630) (lf 1135014321366990912) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222010417) (lf 7379472340983537303592) (lf 35738222010417) (lf 35738222010417)) (node (lf 15369789637) (lf 120955809267726) (lf 15369789637) (lf 15369789637)) (lf 3195173))) (node (node (node (lf 1543626759) (lf 3342687) (lf 1543626759) (lf 1543626759)) (node (lf 12416524425) (lf 1116985076229275688) (lf 12416524425) (lf 12416524425)) (node (lf 129757137707204) (lf 9371846811632964010042) (lf 129757137707204) (lf 129757137707204)) (node (lf 61030076833839) (lf 8117450185926272122912) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12147957893) (lf 125357412974692) (lf 12147957893) (lf 12147957893)) (node (lf 1515671) (lf 9150296712871999160344) (lf 1515671) (lf 1515671)) (node (lf 16711950549) (lf 806232303356608520) (lf 16711950549) (lf 16711950549)) (lf 974935)) (node (node (lf 33537319477275) (lf 963877534184423468) (lf 33537319477275) (lf 33537319477275)) (node (lf 95509714830349899516968988) (lf 8264979100320919928860) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12913153249393756520478) (lf 135802839924784) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 8389599329)) (node (node (lf 10625756967207516225564) (lf 1117009268907638868) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 565315) (lf 9150485872852442087464) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 107762877497376) (lf 15503777959) (lf 15503777959)) (lf 3506485))) (node (node (node (lf 9740205152082650513412) (lf 3260781) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906349229) (lf 864790094165835828) (lf 15906349229) (lf 15906349229)) (node (lf 14430150867) (lf 1080980471687053376) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762365821102) (lf 999920069864292400) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429642899) (lf 131954482806808) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 9297996766251510611992) (lf 8120639541) (lf 8120639541)) (node (lf 6241869907) (lf 16577052686) (lf 6241869907) (lf 6241869907)) (lf 16980599019)) (node (node (lf 14832607389) (lf 1144021519413788718) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472861) (lf 9298185919634883772444) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371950412022486253726) (lf 107761266884616) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3178761)) (node (node (lf 123708011454621) (lf 1135030259721961539) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670170696942895236) (lf 7084360466799689891884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081577) (lf 108864268189756) (lf 16712081577) (lf 16712081577)) (lf 3350935)))) (node (node (node (node (lf 155655) (lf 3293515) (lf 155655) (lf 155655)) (node (lf 6778429445) (lf 900803498022076440) (lf 6778429445) (lf 6778429445)) (node (lf 1477224663142137864) (lf 9372080991117006307372) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16040943843) (lf 15972810832) (lf 16040943843) (lf 16040943843))) (node (node (lf 1215997190170861578) (lf 3506553) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 35737416605737) (lf 1008922874427998292) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745093) (lf 1117024662405972040) (lf 1745093) (lf 1745093)) (lf 2056403)) (node (node (lf 10805780617) (lf 878307491057238046) (lf 10805780617) (lf 10805780617)) (node (lf 94905178124558541550665754) (lf 6641584557038233780252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 16577511494) (lf 53332555767837) (lf 53332555767837)) (lf 139104664527069)) (node (node (lf 122606352326811) (lf 131954483085370) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575599) (lf 9297996769550045495326) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 8117450172732132589576) (lf 15504023779) (lf 15504023779)) (lf 3162395))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 11745419399) (lf 954849992085504030) (lf 11745419399) (lf 11745419399)) (node (lf 1794253) (lf 1080969475765305396) (lf 1794253) (lf 1794253)) (node (lf 139104396091565) (lf 8781713106670514438158) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 107212853870620) (lf 1204243) (lf 1204243)) (node (lf 7852204085) (lf 6420169582758764707864) (lf 7852204085) (lf 7852204085)) (node (lf 9076798001593970114710) (lf 9298276029010826690656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712114389)) (node (node (lf 85232590957988797898440714) (lf 1008913530189774888) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860085) (lf 6862972507520915324956) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265136760400524181660) (lf 16577822828) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 140203773386943)) (node (node (lf 8191210140627843072142) (lf 1008916280780783688) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362543153) (lf 6641611585233067819048) (lf 4362543153) (lf 4362543153)) (node (lf 16443547845) (lf 87971265249306) (lf 16443547845) (lf 16443547845)) (lf 3375401))) (node (node (node (lf 10134560903) (lf 3391845) (lf 10134560903) (lf 10134560903)) (node (lf 12550774947) (lf 864785696119324716) (lf 12550774947) (lf 12550774947)) (node (lf 16040845519) (lf 9150593969139103825978) (lf 16040845519) (lf 16040845519)) (node (lf 1648378493627318318) (lf 8191345248612301635616) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 954848893111255172) (lf 136352529252472) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1466519) (lf 8264916047727113371672) (lf 1466519) (lf 1466519)) (node (lf 16711852185) (lf 1112496869227397128) (lf 16711852185) (lf 16711852185)) (lf 2023639)) (node (node (lf 1279055281669775386) (lf 1116999921515298860) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 139101174472891) (lf 9150422815860589019164) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025162911) (lf 990895280101228604) (lf 123710025162911) (lf 123710025162911)) (lf 1729451534465302624)) (node (node (lf 123705863954589) (lf 1026938375871692886) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630403) (lf 9371900844932887904296) (lf 1630403) (lf 1630403)) (node (lf 16711999717) (lf 122056528871456) (lf 16711999717) (lf 16711999717)) (lf 3424567))) (node (node (node (lf 84122371432583) (lf 3211631) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026184060967) (lf 864793392700719162) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132995625029) (lf 9371954901322555981888) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175186156) (lf 8781532987974186729532) (lf 16175186156) (lf 16175186156))) (node (node (lf 7895918115861830975622) (lf 878288799225069596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 9371846792941266337816) (lf 3825541145) (lf 3825541145)) (node (lf 6376087579) (lf 12013797408) (lf 6376087579) (lf 6376087579)) (lf 17114816731)) (node (node (lf 52229017165851) (lf 954870335466537012) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905906333) (lf 1144046257217454108) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690051105) (lf 122054918258696) (lf 53332690051105) (lf 53332690051105)) (lf 3293449)) (node (node (lf 123708011454609) (lf 131956697751652) (lf 123708011454609) (lf 123708011454609)) (node (lf 56629748359175) (lf 1080966176693501996) (lf 56629748359175) (lf 56629748359175)) (node (lf 1117024664420122792) (lf 129754989428796) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 10773348927599370633220) (lf 837755302262030364) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 1646791) (lf 8265006131814288850990) (lf 1646791) (lf 1646791)) (node (lf 2056427) (lf 129757271130206) (lf 2056427) (lf 2056427))) (node (node (lf 113810124972175) (lf 3391869) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369129474381430828) (lf 131955757809750) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1761367) (lf 8412724220483030745172) (lf 1761367) (lf 1761367)) (lf 8389599349)) (node (node (lf 1253513) (lf 1026927928028200990) (lf 1253513) (lf 1253513)) (node (lf 12685107355) (lf 8486258964412544385052) (lf 12685107355) (lf 12685107355)) (node (lf 12839366271999406669852) (lf 2023504) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1139548161054703836)) (node (node (lf 122606352326799) (lf 900827140743299136) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325087) (lf 9371846796239801221150) (lf 12819325087) (lf 12819325087)) (node (lf 7315693667) (lf 999873890375827464) (lf 7315693667) (lf 7315693667)) (lf 3490077))) (node (node (node (lf 565253) (lf 3244381) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 131951999713310) (lf 1384489) (lf 1384489)) (node (lf 1925327) (lf 9150611980239078457396) (lf 1925327) (lf 1925327)) (node (lf 139104127393965) (lf 8117450182627737239578) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237139) (lf 107214061830190) (lf 1237139) (lf 1237139)) (node (lf 1098981675520925874) (lf 8264843990133075312664) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430150809) (lf 1135043461646352504) (lf 14430150809) (lf 14430150809)) (lf 16980549813)) (node (node (lf 102815008776339) (lf 1116999921246863400) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738221977629) (lf 9150368772665060474908) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976408625308) (lf 98416626106394) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1148553160883421374)) (node (node (lf 35736342749213) (lf 1117002671837872200) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557171361) (lf 8412553059507934543912) (lf 106115557171361) (lf 106115557171361)) (node (lf 13208400242012121219142) (lf 108861986488346) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3211569))) (node (node (node (lf 11208351879) (lf 3424615) (lf 11208351879) (lf 11208351879)) (node (lf 128655344124076) (lf 1026915282704957484) (lf 128655344124076) (lf 128655344124076)) (node (lf 184724396580936) (lf 9150620990736868098106) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203907735783) (lf 891820483057057840) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087519273092) (lf 878294296514854936) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1368215) (lf 9297969744653746339864) (lf 1368215) (lf 1368215)) (node (lf 16711753881) (lf 98415418146824) (lf 16711753881) (lf 16711753881)) (lf 2039993)) (node (node (lf 103914654638235) (lf 900827139535339566) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399599773) (lf 8412616103305648078876) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699579599) (lf 108863664291910) (lf 140202699579599) (lf 140202699579599)) (lf 3162371)) (node (node (lf 106113677910161) (lf 1144031966183538774) (lf 106113677910161) (lf 106113677910161)) (node (lf 55531042054213) (lf 9371954888128416448552) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128745) (lf 13153894448) (lf 16175128745) (lf 16175128745)) (lf 3359035))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049777679) (lf 1135009370343440442) (lf 61026049777679) (lf 61026049777679)) (node (lf 1531287650685304900) (lf 1144046259633373248) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 958547) (lf 1062957271447371844) (lf 958547) (lf 958547))) (node (node (lf 10330428900450345598984) (lf 878307490923020316) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416622761) (lf 9150620972045170425880) (lf 12416622761) (lf 12416622761)) (node (lf 14832853203) (lf 1466416) (lf 14832853203) (lf 14832853203)) (lf 2072701)) (node (node (lf 52229017165839) (lf 1035935128759353396) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298010295745849426076) (lf 7379472335485979164702) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6510321745) (lf 693629114774667272) (lf 6510321745) (lf 6510321745)) (lf 3244303)) (node (node (lf 8265006124671624741008) (lf 131956831969382) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8486466157489772093634) (lf 8412580083304722071596) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664285675688) (lf 120959433146436) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 3154436131) (lf 1008892088102420508) (lf 3154436131) (lf 3154436131)) (node (lf 13490495625) (lf 7896044232040197341236) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441399517284) (lf 8707583856803861233678) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 927837191354318991) (lf 3383707) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 483379) (lf 1135030261064368224) (lf 483379) (lf 483379)) (node (lf 12618104422856248573974) (lf 1080987070233313366) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8389566565)) (node (node (lf 12416458905) (lf 1144021518340046878) (lf 12416458905) (lf 12416458905)) (node (lf 16845856923) (lf 9371702679952213475356) (lf 16845856923) (lf 16845856923)) (node (lf 123709890977949) (lf 16577691740) (lf 123709890977949) (lf 123709890977949)) (lf 1139544861982818492)) (node (node (lf 122606218076303) (lf 1026927930309902400) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 9298167906335885885470) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 103363622961166) (lf 7315693637) (lf 7315693637)) (lf 3178785))) (node (node (node (lf 1105927) (lf 3162463) (lf 1105927) (lf 1105927)) (node (lf 3288670217) (lf 774711504548495400) (lf 3288670217) (lf 3288670217)) (node (lf 1053962173398220994) (lf 9298276004821570879540) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9298240007368015970476) (lf 87966299324448) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161240211) (lf 109964250185800) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123072213014) (lf 9150287705672744402968) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868617) (lf 9127223304) (lf 16711868617) (lf 16711868617)) (lf 9298276040562678857908)) (node (node (lf 981886983952629915) (lf 878300894926897196) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570810909) (lf 8486313007608072929308) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701855) (lf 1112496870838009888) (lf 69825498701855) (lf 69825498701855)) (lf 8523849793)) (node (node (lf 35736342732825) (lf 1008922877850550356) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624304800) (lf 8265006128515753967656) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040911075) (lf 129752707727386) (lf 16040911075) (lf 16040911075)) (lf 3326257))) (node (node (node (lf 1122313) (lf 3441003) (lf 1122313) (lf 1122313)) (node (lf 4094042157) (lf 864786795630952494) (lf 4094042157) (lf 4094042157)) (node (lf 184724396580936) (lf 7822320312737077985344) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203773452463) (lf 120952453726256) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080563207) (lf 900827138058944536) (lf 2080563207) (lf 2080563207)) (node (lf 1515577) (lf 8264979098121896673304) (lf 1515577) (lf 1515577)) (node (lf 1117015867253129368) (lf 1071955126732570632) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 8389615675)) (node (node (lf 121508719730843) (lf 1035935128356700206) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138589) (lf 1080987066340999196) (lf 106115557138589) (lf 106115557138589)) (node (lf 8265145767599913156766) (lf 84671522357256) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3416479)) (node (node (lf 106113677893785) (lf 131956428505155) (lf 106113677893785) (lf 106113677893785)) (node (lf 125908377247941) (lf 9298275998224501112872) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175112361) (lf 14898937904) (lf 16175112361) (lf 16175112361)) (lf 3522875))) (node (node (node (lf 7379454317793297612932) (lf 3506547) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583343) (lf 131954281414720) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 8412670170690432434248) (lf 1745107) (lf 1745107)) (node (lf 679987) (lf 999920069864292432) (lf 679987) (lf 679987))) (node (node (lf 10330428900450345598984) (lf 1008913529384468508) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526425) (lf 6641539521041959993372) (lf 12953526425) (lf 12953526425)) (node (lf 16846151899) (lf 16577429564) (lf 16846151899) (lf 16846151899)) (lf 8389501021)) (node (node (lf 52228882882575) (lf 1144021519816441908) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592303) (lf 6862999530218191224862) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600452128) (lf 7305631303900850290696) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3358995)) (node (node (lf 15235080355) (lf 136355549569144) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 9371846803936382615596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255283307) (lf 13288210502) (lf 8255283307) (lf 8255283307)) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (node (lf 6778363945) (lf 1135043458626453624) (lf 6778363945) (lf 6778363945)) (node (lf 44535120437257) (lf 1135039059036438572) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726115) (lf 14764703824) (lf 15906726115) (lf 15906726115))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 1117002668415320136) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443482325) (lf 9298185943824139583560) (lf 16443482325) (lf 16443482325)) (lf 2056439)) (node (node (lf 88520954929289) (lf 1135014318951071772) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 9150296715071022415900) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 13288128563) (lf 1810525) (lf 1810525)) (lf 139105067180253)) (node (node (lf 88521357615255) (lf 1008913531397734458) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341883) (lf 8264979101420431556638) (lf 8523341883) (lf 8523341883)) (node (lf 123709958095008) (lf 7231970428395444469768) (lf 123709958095008) (lf 123709958095008)) (lf 3473689))) (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 783713206245113886) (lf 15503532199) (lf 15503532199)) (node (lf 1486246157188874250) (lf 9150422829054728552500) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 139104127639781) (lf 8707754993589701623822) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10738606222) (lf 3309953) (lf 10738606222) (lf 10738606222)) (node (lf 1466531) (lf 139654084034686) (lf 1466531) (lf 1466531)) (node (lf 14430036119) (lf 1117024664016584800) (lf 14430036119) (lf 14430036119)) (lf 7852433461)) (node (node (lf 50031738740763) (lf 900827139132686376) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723839311931) (lf 9297933718055750565916) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717709) (lf 15838576691) (lf 139103053717709) (lf 139103053717709)) (lf 8523604031)) (node (node (lf 8191075032088930599054) (lf 1144021520621748288) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221944865) (lf 8264916056523206393896) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307497681093) (lf 122055320911886) (lf 130307497681093) (lf 130307497681093)) (lf 3227941))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 101166412513416) (lf 1134999474738790440) (lf 101166412513416) (lf 101166412513416)) (node (lf 14966972615) (lf 9150548933142830039098) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324271) (lf 8707745996286051516448) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14295670937) (lf 126456924602470) (lf 14295670937) (lf 14295670937)) (node (lf 2023609) (lf 9297870665461944008728) (lf 2023609) (lf 2023609)) (node (lf 15101239449) (lf 98415417884680) (lf 15101239449) (lf 15101239449)) (lf 2040055)) (node (node (lf 51129505521691) (lf 1008913530458210348) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115557187765) (lf 8412553052910864777244) (lf 106115557187765) (lf 106115557187765)) (node (lf 12913288357932669026334) (lf 882808885621522483) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 8389599297)) (node (node (lf 10625756967207516209176) (lf 1135023667417153620) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 581699) (lf 9371846801737359360040) (lf 581699) (lf 581699)) (node (lf 131407143526599) (lf 108862389141536) (lf 131407143526599) (lf 131407143526599)) (lf 3522869))) (node (node (node (lf 79791760605869319544422404) (lf 3309933) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15839232173) (lf 900818891184865332) (lf 15839232173) (lf 15839232173)) (node (lf 14430134419) (lf 1080987068756918336) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762097385646) (lf 1062970465587003440) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671546503) (lf 1116999920173121560) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 8265042148516679974936) (lf 4362543145) (lf 4362543145)) (node (lf 8255152219) (lf 12013748250) (lf 8255152219) (lf 8255152219)) (lf 16980599003)) (node (node (lf 990895282853224602) (lf 878304193998700596) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 103915996946589) (lf 9150620974244193681436) (lf 103915996946589) (lf 103915996946589)) (node (lf 1843297) (lf 108860778528776) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 106113677861009) (lf 1135030264486920288) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172895966150788) (lf 1080962878158569516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16174882985) (lf 12617121852) (lf 16174882985) (lf 16174882985)) (lf 3375425)))) (node (node (node (node (lf 286727) (lf 3342667) (lf 286727) (lf 286727)) (node (lf 10773132750418941853700) (lf 131951597060120) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 13490512069) (lf 8486313017503677579310) (lf 13490512069) (lf 13490512069)) (node (lf 16846282987) (lf 122060555403356) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 3539321) (lf 87420906365063) (lf 87420906365063)) (node (lf 11215908654132681343016) (lf 1026937272937513044) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2007253) (lf 1135039060915486792) (lf 2007253) (lf 2007253)) (lf 2056371)) (node (node (lf 12416458905) (lf 954870333990141982) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751532957909018) (lf 6862945485923151052828) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725987057693) (lf 655411) (lf 68725987057693) (lf 68725987057693)) (lf 139104664527037)) (node (node (lf 88521357582479) (lf 1116999922454822970) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575583) (lf 7379562407478526738462) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 891787498379329544) (lf 15504007331) (lf 15504007331)) (lf 3195163))) (node (node (node (lf 873787397950718084) (lf 3539287) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503581351) (lf 963857191340261406) (lf 15503581351) (lf 15503581351)) (node (lf 1925325) (lf 9371846808334429126708) (lf 1925325) (lf 1925325)) (node (lf 132507057627309) (lf 7231970438291049119770) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1812127763) (lf 107212988088350) (lf 1812127763) (lf 1812127763)) (node (lf 11363716799950966136882) (lf 6641530511643681980440) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101255893) (lf 9372063005305799114848) (lf 15101255893) (lf 15101255893)) (lf 16712114357)) (node (node (lf 85232590957989897410068490) (lf 1026927928699289640) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 33539064438813) (lf 7379481341585722294300) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298167940976811344028) (lf 15973376110) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1148555360443678942)) (node (node (lf 8191210140077751713934) (lf 1026930679290298440) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362477601) (lf 8264925063722461151272) (lf 4362477601) (lf 4362477601)) (node (lf 134706081079493) (lf 10335158298) (lf 134706081079493) (lf 134706081079493)) (lf 3457321))) (node (node (node (lf 11208302727) (lf 3457381) (lf 11208302727) (lf 11208302727)) (node (lf 12550791331) (lf 900814493138354220) (lf 12550791331) (lf 12550791331)) (node (lf 14966972559) (lf 8486529196882861523002) (lf 14966972559) (lf 14966972559)) (node (lf 1648386740300103726) (lf 8707863089876363362336) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 954862087519273106) (lf 138551552508028) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1564839) (lf 1080958478769815576) (lf 1564839) (lf 1564839)) (node (lf 16711950537) (lf 891787497708085256) (lf 16711950537) (lf 16711950537)) (lf 2039929)) (node (node (lf 10478164998020239958042) (lf 1135014320024813612) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103916399665325) (lf 7379562406379015110684) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862815) (lf 891820490371940420) (lf 140202833862815) (lf 140202833862815)) (lf 1729451534465105984)) (node (node (lf 88521357598865) (lf 131955758227542) (lf 88521357598865) (lf 88521357598865)) (node (lf 1728707) (lf 1080987067146305576) (lf 1728707) (lf 1728707)) (node (lf 15504023721) (lf 129753110380576) (lf 15504023721) (lf 15504023721)) (lf 3473719))) (node (node (node (lf 110510650499207) (lf 3260783) (lf 110510650499207) (lf 110510650499207)) (node (lf 34637904994319) (lf 1008908580776837178) (lf 34637904994319) (lf 34637904994319)) (node (lf 64327672045637) (lf 1080989267780206656) (lf 64327672045637) (lf 64327672045637)) (node (lf 974965) (lf 8117459212916736180292) (lf 974965) (lf 974965))) (node (node (lf 1253401) (lf 878294296783290396) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 1080987066072563736) (lf 8120639529) (lf 8120639529)) (node (lf 6107586587) (lf 10738393120) (lf 6107586587) (lf 6107586587)) (lf 17114816699)) (node (node (lf 18144022421519) (lf 963877534721294388) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298023808194401697964) (lf 9298275991627431346204) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510338129) (lf 129751499767816) (lf 6510338129) (lf 6510338129)) (lf 3326217)) (node (node (lf 7084274890716363292816) (lf 1117018065000661092) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12027664485213765386246) (lf 9297996777246626889772) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080990369708572840) (lf 130854501072956) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3260753) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 864776900026302492) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 9371846805035894243374) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 130856782774366) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908614) (lf 3416479) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1369129474381430824) (lf 1144031962760986710) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 52232641470535) (lf 1080987070099095636) (lf 52232641470535) (lf 52232641470535)) (lf 8121131109)) (node (node (lf 1515673) (lf 131954482855966) (lf 1515673) (lf 1515673)) (node (lf 16845873339) (lf 1080956280014962716) (lf 16845873339) (lf 16845873339)) (node (lf 12839492374438441861148) (lf 14764703795) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1139548161054703804)) (node (node (lf 122608365609119) (lf 954870336271843392) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325179) (lf 8265105202209998159902) (lf 17114325179) (lf 17114325179)) (node (lf 6778806341) (lf 84671925010446) (lf 6778806341) (lf 6778806341)) (lf 3359007))) (node (node (node (lf 1122437) (lf 3277149) (lf 1122437) (lf 1122437)) (node (lf 3288670247) (lf 1116979578671136798) (lf 3288670247) (lf 3288670247)) (node (lf 1794243) (lf 9298185932829023305780) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167116) (lf 999883785980477466) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269907) (lf 107214464483380) (lf 1269907) (lf 1269907)) (node (lf 466983) (lf 8412417942723020161048) (lf 466983) (lf 466983)) (node (lf 15101255881) (lf 1144050660901109880) (lf 15101255881) (lf 15101255881)) (lf 16443547861)) (node (node (lf 120409073901723) (lf 1135014319756378152) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311925) (lf 6862999529118679597084) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 1112511164086730778) (lf 1826911) (lf 1826911)) (lf 9408965512754617893054)) (node (node (lf 53328528793629) (lf 1135017070347386952) (lf 53328528793629) (lf 53328528793629)) (node (lf 869299194305118368) (lf 8486340035802906968104) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13208400242012121219110) (lf 10335420442) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244337))) (node (node (node (lf 13355835527) (lf 3457383) (lf 13355835527) (lf 13355835527)) (node (lf 128655344107682) (lf 131952939237420) (lf 128655344107682) (lf 128655344107682)) (node (lf 184724396580936) (lf 9298194943326812946490) (lf 184724396580936) (lf 184724396580936)) (node (lf 132507192058031) (lf 990899676335603760) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 878296495538143256) (lf 1237015) (lf 1237015)) (node (lf 2023591) (lf 7379535382582227583000) (lf 2023591) (lf 2023591)) (node (lf 1008923978503880856) (lf 135798813491208) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 2056315)) (node (node (lf 121506840682651) (lf 954870335063883822) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100906021037) (lf 9371846795140289593372) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579551) (lf 135802974240838) (lf 140202699579551) (lf 140202699579551)) (lf 3195139)) (node (node (lf 123705863954577) (lf 1026943873429831776) (lf 123705863954577) (lf 123705863954577)) (node (lf 11953868501719538221060) (lf 1117024660258488360) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16711999657) (lf 13288128560) (lf 16711999657) (lf 16711999657)) (lf 3391803))) (node (node (node (lf 6198790635083801870468) (lf 3359091) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745419407) (lf 900825488254632000) (lf 11745419407) (lf 11745419407)) (node (lf 1531287651155091524) (lf 9298276011418640646208) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1007735) (lf 8191345268403510935620) (lf 1007735) (lf 1007735))) (node (node (lf 1261025489527685128) (lf 900827138327379996) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12416622745) (lf 1135039057694261272) (lf 12416622745) (lf 12416622745)) (node (lf 16846135515) (lf 974896) (lf 16846135515) (lf 16846135515)) (lf 8389615725)) (node (node (lf 17044242358287) (lf 131954483036212) (lf 17044242358287) (lf 17044242358287)) (node (lf 9298023808193998979228) (lf 1080958479172468766) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332555735073) (lf 8191047997842755108872) (lf 53332555735073) (lf 53332555735073)) (lf 3260687)) (node (node (lf 8265006124671490523280) (lf 1117019164512288870) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7896134315035445444742) (lf 1080969475228434476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 122058944790596) (lf 1925227) (lf 1925227)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 3154436103) (lf 1026906486611935260) (lf 3154436103) (lf 3154436103)) (node (lf 13490495625) (lf 8264979113515059462196) (lf 13490495625) (lf 13490495625)) (node (lf 1639370194860933164) (lf 891790796242944014) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 927837191354310790) (lf 3178881) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 417827) (lf 1144037460319125600) (lf 417827) (lf 417827)) (node (lf 14967038163) (lf 9150621006130030886998) (lf 14967038163) (lf 14967038163)) (lf 8389566549)) (node (node (lf 12416393353) (lf 878296496611885096) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029082) (lf 7379472334386467536924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 14898937907) (lf 139103053766813) (lf 139103053766813)) (lf 2089087)) (node (node (lf 122608365592731) (lf 1035935129564659776) (lf 122608365592731) (lf 122608365592731)) (node (lf 1581121) (lf 9150611968144450551838) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 107761669537806) (lf 7852564549) (lf 7852564549)) (lf 3211553))) (node (node (node (lf 1006706695) (lf 3211615) (lf 1006706695) (lf 1006706695)) (node (lf 3825541129) (lf 864783497096069160) (lf 3825541129) (lf 3825541129)) (node (lf 14832738501) (lf 7379562422871689527354) (lf 14832738501) (lf 14832738501)) (node (lf 9298226494919463764140) (lf 990879885126139936) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147957907) (lf 116561319952468) (lf 12147957907) (lf 12147957907)) (node (lf 1515699) (lf 9297861658262689251352) (lf 1515699) (lf 1515699)) (node (lf 14430052505) (lf 12013600776) (lf 14430052505) (lf 14430052505)) (lf 991351)) (node (node (lf 981886983818403986) (lf 878307491996762156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570745373) (lf 1080962877084827676) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364451359) (lf 98417028759584) (lf 69825364451359) (lf 69825364451359)) (lf 8523817057)) (node (node (lf 53328528777241) (lf 1026937276360065108) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115624272032) (lf 1080969474959999016) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007367) (lf 130852219371546) (lf 15504007367) (lf 15504007367)) (lf 3375413))) (node (node (node (lf 40134926082057) (lf 3178861) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315267629) (lf 963865987433283630) (lf 7315267629) (lf 7315267629)) (node (lf 5839167571) (lf 8265042170506912530496) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017742) (lf 122052099571760) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5838725143) (lf 954870333587488792) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 8412553050711841521688) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867118911640) (lf 9529876494) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 8523833403)) (node (node (lf 12684894365) (lf 131954482987054) (lf 12684894365) (lf 12684894365)) (node (lf 139101174472885) (lf 9298167905236374257692) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194654) (lf 87970057289736) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3514795)) (node (node (lf 123705863938201) (lf 131956429316192) (lf 123705863938201) (lf 123705863938201)) (node (lf 8412670172896167502018) (lf 9372080988917983051816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711983305) (lf 15838576688) (lf 16711983305) (lf 16711983305)) (lf 3178813))) (node (node (node (lf 7379454317793767399558) (lf 3539315) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040452239) (lf 1135012668878323776) (lf 16040452239) (lf 16040452239)) (node (lf 121510330785989) (lf 9371900862525073948744) (lf 121510330785989) (lf 121510330785989)) (node (lf 111830139851395718072385586) (lf 8707863122861712195676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1261038684137005064) (lf 1026927927893983260) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 16711688377) (lf 6862900449926877265948) (lf 16711688377) (lf 16711688377)) (node (lf 14967070875) (lf 13153894451) (lf 14967070875) (lf 14967070875)) (lf 8389500989)) (node (node (lf 52231030431759) (lf 878307492936286266) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362592287) (lf 8264952079822667284510) (lf 4362592287) (lf 4362592287)) (node (lf 15101321437) (lf 8117288043145546956808) (lf 15101321437) (lf 15101321437)) (lf 3391763)) (node (node (lf 1859747) (lf 138554572243011) (lf 1859747) (lf 1859747)) (node (lf 1646665) (lf 8265096202707324796972) (lf 1646665) (lf 1646665)) (node (lf 7449960547) (lf 120959567364166) (lf 7449960547) (lf 7449960547)) (lf 3293511))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (node (lf 6778429481) (lf 1144050657881211000) (lf 6778429481) (lf 6778429481)) (node (lf 1477224663142154308) (lf 1144046258291195948) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16846266603) (lf 14898937936) (lf 16846266603) (lf 16846266603))) (node (node (lf 1215988393071165446) (lf 3449251) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 35737416622125) (lf 1135017066924834888) (lf 35737416622125) (lf 35737416622125)) (node (lf 1810645) (lf 9371972920119112007752) (lf 1810645) (lf 1810645)) (lf 2023651)) (node (node (lf 10805780631) (lf 1144021518205829148) (lf 10805780631) (lf 10805780631)) (node (lf 11584834534455804051482) (lf 9297870667660967264284) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 68725718605909) (lf 13289021510) (lf 68725718605909) (lf 68725718605909)) (lf 139105067180221)) (node (node (lf 88521357615247) (lf 1026927929907249210) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228243487) (lf 8412553054010376405022) (lf 4228243487) (lf 4228243487)) (node (lf 6913040483) (lf 7305757404690416893960) (lf 6913040483) (lf 6913040483)) (lf 3490073))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 864777999537930270) (lf 11745419427) (lf 11745419427)) (node (lf 1695949) (lf 9297996781644673400884) (lf 1695949) (lf 1695949)) (node (lf 139104396091621) (lf 8781541969884674048014) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87970662170760) (lf 107215269134347) (lf 87970662170760) (lf 87970662170760)) (node (lf 1466515) (lf 5829873772398985314328) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 1135039062526099552) (lf 122609976631495) (lf 122609976631495)) (lf 16980582645)) (node (node (lf 85232590831888008332066826) (lf 954870334661230632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064504365) (lf 9371720694350722990108) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053717661) (lf 15839158380) (lf 139103053717661) (lf 139103053717661)) (lf 140204578824415)) (node (node (lf 8191210140627843104918) (lf 954873085252239432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362575921) (lf 1080958479843557416) (lf 4362575921) (lf 4362575921)) (node (lf 16443613413) (lf 129751902421006) (lf 16443613413) (lf 16443613413)) (lf 3260709))) (node (node (node (lf 4764852231) (lf 3539297) (lf 4764852231) (lf 4764852231)) (node (lf 11745468579) (lf 1144006673993547816) (lf 11745468579) (lf 11745468579)) (node (lf 16040714439) (lf 8486511182484352008250) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291503) (lf 990879885126402080) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295670941) (lf 16107307075) (lf 14295670941) (lf 14295670941)) (node (lf 1564851) (lf 6862945483724127797272) (lf 1564851) (lf 1564851)) (node (lf 16711852233) (lf 882780298319126536) (lf 16711852233) (lf 16711852233)) (lf 2089207)) (node (node (lf 51131384569883) (lf 1026927928967725100) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187757) (lf 8486340029205837201436) (lf 106115557187757) (lf 106115557187757)) (node (lf 12913288357932668993566) (lf 882808893070671932) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 8389402689)) (node (node (lf 88521357631633) (lf 1144030866671910996) (lf 88521357631633) (lf 88521357631633)) (node (lf 680003) (lf 8265096200508301541416) (lf 680003) (lf 680003)) (node (lf 9076870067985174806694) (lf 10738073632) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359031))) (node (node (node (lf 9740205152083657170950) (lf 3342701) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1433647) (lf 1008905282241953844) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 9150593972437638709312) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372022478413690945710) (lf 7305793462074738245692) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429708439) (lf 1135014318682636312) (lf 14429708439) (lf 14429708439)) (node (lf 4362543129) (lf 1080973871932833816) (lf 4362543129) (lf 4362543129)) (node (lf 6241869851) (lf 16577151002) (lf 6241869851) (lf 6241869851)) (lf 16980598971)) (node (node (lf 1302559) (lf 878307492533633076) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 9298194926834138529820) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690051153) (lf 9127460872) (lf 53332690051153) (lf 53332690051153)) (lf 3227913)) (node (node (lf 123705863905425) (lf 1144037463741677664) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 16711753897) (lf 120958896275516) (lf 16711753897) (lf 16711753897)) (lf 3408193)))) (node (node (node (node (lf 548871) (lf 3178833) (lf 548871) (lf 548871)) (node (lf 10773348927599370633250) (lf 774704907478728732) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 13490512069) (lf 9150395804158429397038) (lf 13490512069) (lf 13490512069)) (node (lf 1958123) (lf 129757136912476) (lf 1958123) (lf 1958123))) (node (node (lf 96216999387271) (lf 3187075) (lf 96216999387271) (lf 96216999387271)) (node (lf 11215908654132681343016) (lf 1135023663994601556) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134705007206597) (lf 1144046260170244168) (lf 134705007206597) (lf 134705007206597)) (lf 9224480056518695862450)) (node (node (lf 1319065) (lf 963877533244899358) (lf 1319065) (lf 1319065)) (node (lf 12819341499) (lf 7822176177757792567324) (lf 12819341499) (lf 12819341499)) (node (lf 68725718556701) (lf 1466448) (lf 68725718556701) (lf 68725718556701)) (lf 139104664395965)) (node (node (lf 122606352326807) (lf 1135014320964337722) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114341567) (lf 7822284265248361283614) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 8117459179931387346952) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244315))) (node (node (node (lf 73733) (lf 3178845) (lf 73733) (lf 73733)) (node (lf 15503515783) (lf 1008893187614048286) (lf 15503515783) (lf 15503515783)) (node (lf 1695939) (lf 1080987067951611956) (lf 1695939) (lf 1695939)) (node (lf 139104127590573) (lf 8117414153830718210074) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570256915) (lf 107213659177000) (lf 5570256915) (lf 5570256915)) (node (lf 12685090997) (lf 6862891440528599253016) (lf 12685090997) (lf 12685090997)) (node (lf 14430150857) (lf 9372081019704308629600) (lf 14430150857) (lf 14430150857)) (lf 16980549861)) (node (node (lf 102815008792731) (lf 1035935127954047016) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860061) (lf 8264925057125391384604) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811278492) (lf 16577839214) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1148555360443678910)) (node (node (lf 1318945) (lf 1035937878545055816) (lf 1318945) (lf 1318945)) (node (lf 96716463925156082222497824) (lf 6862999535715749363752) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1099008066820260036) (lf 103364428267546) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3522857))) (node (node (node (lf 13355786375) (lf 3359079) (lf 13355786375) (lf 13355786375)) (node (lf 102266259734690) (lf 954857688666898476) (lf 102266259734690) (lf 102266259734690)) (node (lf 16040714383) (lf 9150611983537613340730) (lf 16040714383) (lf 16040714383)) (node (lf 1648386740300070958) (lf 8781713116566119088160) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 954862087250788484) (lf 139651064135806) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1564823) (lf 6862999526919656341528) (lf 1564823) (lf 1564823)) (node (lf 15101141145) (lf 891811141637423112) (lf 15101141145) (lf 15101141145)) (lf 1693419988264583224)) (node (node (lf 1279072875734892573) (lf 1144021519279570988) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 103916399665309) (lf 1080969474154692636) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612375) (lf 1112497972765573188) (lf 140202699612375) (lf 140202699612375)) (lf 1729451534196670528)) (node (node (lf 106113677910169) (lf 1117010368419266646) (lf 106113677910169) (lf 106113677910169)) (node (lf 1859779) (lf 9150593959243499175976) (lf 1859779) (lf 1859779)) (node (lf 16712081639) (lf 130852622024736) (lf 16712081639) (lf 16712081639)) (lf 3506487))) (node (node (node (lf 110510650499205) (lf 3285391) (lf 110510650499205) (lf 110510650499205)) (node (lf 61027123601455) (lf 131953878761530) (lf 61027123601455) (lf 61027123601455)) (node (lf 12544308438262509879364) (lf 1117024661869101120) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007733) (lf 8707755023276515573828) (lf 1007733) (lf 1007733))) (node (node (lf 18143619768329) (lf 878300893853155356) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120639513) (lf 9150593950447406153752) (lf 8120639513) (lf 8120639513)) (node (lf 8255135771) (lf 16577200160) (lf 8255135771) (lf 8255135771)) (lf 16846119099)) (node (node (lf 52229017165847) (lf 1008913530995081268) (lf 52229017165847) (lf 52229017165847)) (node (lf 9298023808194401697948) (lf 6862945487022662680606) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332689952801) (lf 130851011411976) (lf 53332689952801) (lf 53332689952801)) (lf 3162383)) (node (node (lf 8264866511433774596240) (lf 1135032463510175844) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12027736542807803314182) (lf 7379562415175108132908) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117019166727536808) (lf 108864805060676) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154452519) (lf 900805697045331996) (lf 3154452519) (lf 3154452519)) (node (lf 13490512009) (lf 1080987067548958766) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478821) (lf 130857722298476) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 927828394321764486) (lf 3473789) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1369129474381414440) (lf 131956428898400) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12618104422856248672278) (lf 9298185950421209350228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8121131093)) (node (node (lf 101715631349897) (lf 1116999920575774750) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001394393243) (lf 9150341751067296202780) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492372788973043740) (lf 14765416540) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1139548161054572732)) (node (node (lf 87421577519247) (lf 963877535526600768) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 1080987066475216926) (lf 12819226783) (lf 12819226783)) (node (lf 64328745918533) (lf 87970459942926) (lf 64328745918533) (lf 64328745918533)) (lf 3440927))) (node (node (node (lf 13221568645) (lf 3293533) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 1134993977180651550) (lf 2751782921) (lf 2751782921)) (node (lf 1925315) (lf 9150620987438333214772) (lf 1925315) (lf 1925315)) (node (lf 9298240007368016167084) (lf 882793492458635296) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1728659) (lf 107214867136570) (lf 1728659) (lf 1728659)) (node (lf 466967) (lf 8486204919017992585240) (lf 466967) (lf 466967)) (node (lf 16711950551) (lf 1144052859924365436) (lf 16711950551) (lf 16711950551)) (lf 16443547829)) (node (node (lf 837756402579759250) (lf 1144021519011135528) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311901) (lf 8264952078723155656732) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701911) (lf 846775146974248992) (lf 69825498701911) (lf 69825498701911)) (lf 8523849849)) (node (node (lf 35736342749209) (lf 1144024269602144328) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115624304824) (lf 1080966176425066536) (lf 106115624304824) (lf 106115624304824)) (node (lf 13208400238163494748198) (lf 120956614574106) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3260721))) (node (node (node (lf 13355901063) (lf 3506535) (lf 13355901063) (lf 13355901063)) (node (lf 128655344124066) (lf 1116987275252531244) (lf 128655344124066) (lf 128655344124066)) (node (lf 22549241928) (lf 1135039059975962682) (lf 22549241928) (lf 22549241928)) (node (lf 140203907735759) (lf 1062957271447273520) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080579607) (lf 878300893584719896) (lf 2080579607) (lf 2080579607)) (node (lf 2023575) (lf 7822257240352062128152) (lf 2023575) (lf 2023575)) (node (lf 1117015867253227672) (lf 999897532694511624) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 8523849851)) (node (node (lf 12684861595) (lf 1008913530592428078) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021021) (lf 8412670146501176623132) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699514015) (lf 135804450734160) (lf 140202699514015) (lf 140202699514015)) (lf 3227907)) (node (node (lf 123708011454623) (lf 1035951072684589152) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940559313576148996) (lf 1135039058768003112) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712081637) (lf 655408) (lf 16712081637) (lf 16712081637)) (lf 3440955))) (node (node (node (lf 7379382255801213173892) (lf 3391859) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 1008911879311720512) (lf 16040452263) (lf 16040452263)) (node (lf 14832804051) (lf 9372062987713613070400) (lf 14832804051) (lf 14832804051)) (node (lf 1007699) (lf 8707854102468317904964) (lf 1007699) (lf 1007699))) (node (node (lf 1261038684137005078) (lf 954870333855924252) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16711622837) (lf 1144046256949018648) (lf 16711622837) (lf 16711622837)) (node (lf 14832853147) (lf 2023472) (lf 14832853147) (lf 14832853147)) (lf 8389615709)) (node (node (lf 34636696870927) (lf 1116999922052169780) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 7379481342685233922078) (lf 1564735) (lf 1564735)) (node (lf 6510321697) (lf 720650710391455752) (lf 6510321697) (lf 6510321697)) (lf 3293455)) (node (node (lf 1335331) (lf 1135033563021803622) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 9298023798844391161900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 129755526299716) (lf 7449976939) (lf 7449976939)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 131951865495580) (lf 6912598055) (lf 6912598055)) (node (lf 1646729) (lf 8412553066105004310580) (lf 1646729) (lf 1646729)) (node (lf 1639378441399517228) (lf 7231970431693979353102) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 88520417992841) (lf 3211649) (lf 88520417992841) (lf 88520417992841)) (node (lf 417811) (lf 1135032460087623780) (lf 417811) (lf 417811)) (node (lf 14430134471) (lf 1135039061855010902) (lf 14430134471) (lf 14430134471)) (lf 8389566517)) (node (node (lf 1269787) (lf 878300894658461736) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 7822194192156302082076) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 14899634270) (lf 139103322218709) (lf 139103322218709)) (lf 8523833407)) (node (node (lf 122606218043535) (lf 131954483134528) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592305) (lf 1144046257351671838) (lf 4362592305) (lf 4362592305)) (node (lf 13134604257418382426180) (lf 108861181181966) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3277089))) (node (node (node (lf 1543577607) (lf 3277151) (lf 1543577607) (lf 1543577607)) (node (lf 10920724719606218145800) (lf 900812294115098664) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15906480325) (lf 1080969476167958586) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007367613317292) (lf 999887084515098656) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12147990681) (lf 117660831580246) (lf 12147990681) (lf 12147990681)) (node (lf 1564857) (lf 6862900447727854010392) (lf 1564857) (lf 1564857)) (node (lf 16711868569) (lf 9127780360) (lf 16711868569) (lf 16711868569)) (lf 1040503)) (node (node (lf 981886983952621714) (lf 900827139401121836) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 95507501207548606221221916) (lf 9150395794262824747036) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825364418591) (lf 1112510064977739808) (lf 69825364418591) (lf 69825364418591)) (lf 8523817025)) (node (node (lf 53330676293657) (lf 1035944475614822484) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115490054304) (lf 9371810772940340330536) (lf 106115490054304) (lf 106115490054304)) (node (lf 16040911047) (lf 10737811488) (lf 16040911047) (lf 16040911047)) (lf 3391797))) (node (node (node (lf 9740061028098481635332) (lf 3195245) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59927477755949) (lf 1008901983707070510) (lf 59927477755949) (lf 59927477755949)) (node (lf 6107619411) (lf 1080973874617188416) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762366017710) (lf 129749620490288) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671562903) (lf 1008913529116033048) (lf 10671562903) (lf 10671562903)) (node (lf 3825639465) (lf 8486340027006813945880) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 12013649934) (lf 1794139) (lf 1794139)) (lf 8255266875)) (node (node (lf 14832378013) (lf 1116999921649516590) (lf 14832378013) (lf 14832378013)) (node (lf 106115557073053) (lf 8486529180390187106332) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161129118) (lf 9127198728) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3547567)) (node (node (lf 106113677893777) (lf 1117015865977405536) (lf 106113677893777) (lf 106113677893777)) (node (lf 7822338331541218279556) (lf 8264925065921484406828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711983273) (lf 15972810800) (lf 16711983273) (lf 16711983273)) (lf 3195197))) (node (node (node (lf 7379454317793767399556) (lf 3252619) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403384938639) (lf 1008916277358231624) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804051) (lf 9371909869724328706120) (lf 14832804051) (lf 14832804051)) (lf 2056437)) (node (node (lf 10805780631) (lf 1035935127148740636) (lf 10805780631) (lf 10805780631)) (node (lf 12416524441) (lf 7379409283991684235292) (lf 12416524441) (lf 12416524441)) (node (lf 14698569883) (lf 13154803780) (lf 14698569883) (lf 14698569883)) (lf 8389369917)) (node (node (lf 86440483642843358226989070) (lf 900827140340645946) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523358271) (lf 8486313008707584557086) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212065) (lf 882780298319101960) (lf 123710025212065) (lf 123710025212065)) (lf 3375385)) (node (node (lf 6778331171) (lf 138554572824700) (lf 6778331171) (lf 6778331171)) (node (lf 44535120453701) (lf 9298113870836938735660) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255299691) (lf 122059079008326) (lf 8255299691) (lf 8255299691)) (lf 3342663))))) (node (node (node (node (node (lf 90119) (lf 3260747) (lf 90119) (lf 90119)) (node (lf 6778429485) (lf 1144052856904466556) (lf 6778429485) (lf 6778429485)) (node (lf 1477224663142154248) (lf 9372062976718496792620) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1941739) (lf 15838576720) (lf 1941739) (lf 1941739))) (node (node (lf 1215997189164187654) (lf 3473785) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 35737416622121) (lf 1144024266179592264) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416773) (lf 9371981927318366765128) (lf 16443416773) (lf 16443416773)) (lf 2056419)) (node (node (lf 10268893321) (lf 878294296917508126) (lf 10268893321) (lf 10268893321)) (node (lf 11585104751533025091634) (lf 6420223628153316507676) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725987057749) (lf 13288529990) (lf 68725987057749) (lf 68725987057749)) (lf 139105067049149)) (node (node (lf 105014166282395) (lf 1035935129162006586) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575611) (lf 9150422816960100646942) (lf 12953575611) (lf 12953575611)) (node (lf 7181492323) (lf 7305793433487435923464) (lf 7181492323) (lf 7181492323)) (lf 3522841))) (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 900806796556959774) (lf 15503515811) (lf 15503515811)) (node (lf 1679555) (lf 7379562419573154644020) (lf 1679555) (lf 1679555)) (node (lf 132507057823917) (lf 8781641049076476379150) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10738606216) (lf 107212585435160) (lf 10738606216) (lf 10738606216)) (node (lf 1482805) (lf 6198808653873847435288) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 1144046261780856928) (lf 122609976631447) (lf 122609976631447)) (lf 16712114405)) (node (node (lf 85232590957989897477251082) (lf 963877533915988008) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 33539064504349) (lf 6641611578635998052380) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811344076) (lf 15838666860) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 140204578693311)) (node (node (lf 8191210140627843104910) (lf 963880284506996808) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362575905) (lf 9371720700947792756776) (lf 4362575905) (lf 4362575905)) (node (lf 15906676933) (lf 130851414065166) (lf 15906676933) (lf 15906676933)) (lf 3309861))) (node (node (node (lf 9597689991) (lf 3375461) (lf 9597689991) (lf 9597689991)) (node (lf 12550791341) (lf 783720902826508332) (lf 12550791341) (lf 12550791341)) (node (lf 13893165199) (lf 1080987068354265146) (lf 13893165199) (lf 13893165199)) (node (lf 1648386740300103782) (lf 999887084515360800) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 810733705035399300) (lf 16107724944) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1466535) (lf 7379472332187444281368) (lf 1466535) (lf 1466535)) (node (lf 14295834777) (lf 882803942382665736) (lf 14295834777) (lf 14295834777)) (lf 2023655)) (node (node (lf 51131384602653) (lf 131954482970668) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187741) (lf 1080966175619760156) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862871) (lf 990895278289027123) (lf 140202833862871) (lf 140202833862871)) (lf 8120967233)) (node (node (lf 106113677910173) (lf 1008923977362178134) (lf 106113677910173) (lf 106113677910173)) (node (lf 1614019) (lf 9298113868637915480104) (lf 1614019) (lf 1614019)) (node (lf 16175128805) (lf 120957017227296) (lf 16175128805) (lf 16175128805)) (lf 3408183))) (node (node (node (lf 9740205152083657170948) (lf 3162479) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26941189316623) (lf 131953476108340) (lf 26941189316623) (lf 26941189316623)) (node (lf 1744981) (lf 9298167925027583557696) (lf 1744981) (lf 1744981)) (node (lf 16175194349) (lf 8117450201319434911804) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429642887) (lf 1144021517937393688) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 9298059816646293913624) (lf 8120705081) (lf 8120705081)) (node (lf 8255168603) (lf 10737836064) (lf 8255168603) (lf 8255168603)) (lf 17114816747)) (node (node (lf 18144022454287) (lf 900827139937992756) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971869) (lf 1135039057962696732) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510338141) (lf 120955406614536) (lf 6510338141) (lf 6510338141)) (lf 3260681)) (node (node (lf 123708011454617) (lf 1035953271707844708) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687899719) (lf 7084387488397454164012) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664420122824) (lf 122058407919676) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 10773348923201055637508) (lf 810733704497758236) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 110514274869385) (lf 9150422825756193669166) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925347) (lf 130856648556636) (lf 1925347) (lf 1925347))) (node (node (lf 96217938927759) (lf 3219847) (lf 96217938927759) (lf 96217938927759)) (node (lf 1369121227842879528) (lf 1008923973939626070) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832804037) (lf 9372081006510169096264) (lf 14832804037) (lf 14832804037)) (lf 2007157)) (node (node (lf 12416393353) (lf 1008913529518686238) (lf 12416393353) (lf 12416393353)) (node (lf 105016045559963) (lf 8264898035527627112476) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441861204) (lf 974928) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104127525053)) (node (node (lf 105014166282383) (lf 1144021520219095098) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325103) (lf 8412580075608140677150) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 8191246156226359771144) (lf 1876069) (lf 1876069)) (lf 3440925))) (node (node (node (lf 4630585349) (lf 3195229) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 1026907586123563038) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794255) (lf 9298167918430513791028) (lf 1794255) (lf 1794255)) (node (lf 130307497500845) (lf 8781496940485470027802) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10109185075051814371347) (lf 107213927612460) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 16443220149) (lf 7379400274593406222360) (lf 16443220149) (lf 16443220149)) (node (lf 16711868629) (lf 9298276031209849946212) (lf 16711868629) (lf 16711868629)) (lf 16980549845)) (node (node (lf 120407194837147) (lf 131954482937896) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221977645) (lf 8412499009715336232988) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298154428528259072156) (lf 1112497969141694478) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1148555360443547838)) (node (node (lf 18144022470681) (lf 131954818703432) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691421857) (lf 8486313014205142695976) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 107762474844186) (lf 1892455) (lf 1892455)) (lf 3178801))) (node (node (node (lf 10134610055) (lf 3408231) (lf 10134610055) (lf 10134610055)) (node (lf 128654538801314) (lf 1008900884195442732) (lf 128654538801314) (lf 128654538801314)) (node (lf 1071978770998018190) (lf 9298185936127558189114) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140203907735787) (lf 882808885621522480) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087519223940) (lf 878287699444989976) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 2023615) (lf 8486313005409049673752) (lf 2023615) (lf 2023615)) (node (lf 16711950489) (lf 1112497968739041288) (lf 16711950489) (lf 16711950489)) (lf 2040053)) (node (node (lf 10805813403) (lf 878307492130979886) (lf 10805813403) (lf 10805813403)) (node (lf 139100906021045) (lf 8265042150715703230492) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612319) (lf 107764152664132) (lf 140202699612319) (lf 140202699612319)) (lf 1729450434685042752)) (node (node (lf 123705863954585) (lf 1135024766928781398) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 9298167911833444024360) (lf 1613893) (lf 1613893)) (node (lf 16175128777) (lf 12616958000) (lf 16175128777) (lf 16175128777)) (lf 3522871))) (node (node (node (lf 92919001391241) (lf 3309935) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026184060943) (lf 1116994971833925690) (lf 61026184060943) (lf 61026184060943)) (node (lf 1531287651155091538) (lf 1135039060378615872) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 958563) (lf 990899676335702084) (lf 958563) (lf 958563))) (node (node (lf 31338296188937) (lf 878304192388087836) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526453) (lf 9298167903037351002136) (lf 12953526453) (lf 12953526453)) (node (lf 14967087323) (lf 417840) (lf 14967087323) (lf 14967087323)) (lf 9372081034554964132026)) (node (node (lf 34636831121423) (lf 1026927929504596020) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808194401632412) (lf 1080956280149180446) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510338081) (lf 7231817306008113594376) (lf 6510338081) (lf 6510338081)) (lf 3211535)) (node (node (lf 8265006124671624773784) (lf 1144039662764933220) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12027736550504384708614) (lf 8265006130714777223212) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664419893416) (lf 13153992772) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 6912548903) (lf 954848892573876252) (lf 6912548903) (lf 6912548903)) (node (lf 1646789) (lf 7379535397975390371892) (lf 1646789) (lf 1646789)) (node (lf 68726792429613) (lf 6936669404126758780942) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 927837190414786694) (lf 3539325) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 434227) (lf 1117015862554853472) (lf 434227) (lf 434227)) (node (lf 12618104419007622332438) (lf 1144046260975550548) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8121131061)) (node (node (lf 10805780617) (lf 1135014319085289502) (lf 10805780617) (lf 10805780617)) (node (lf 12819325083) (lf 9297915703657241051164) (lf 12819325083) (lf 12819325083)) (node (lf 12839492374438441811996) (lf 14764925020) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1139548160517701820)) (node (node (lf 105014032031887) (lf 1008913531800387648) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 9150593953745941037086) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 9529851918) (lf 7852630117) (lf 7852630117)) (lf 3490079))) (node (node (node (lf 1613957) (lf 3342685) (lf 1613957) (lf 1613957)) (node (lf 3825606697) (lf 1144001176435408926) (lf 3825606697) (lf 3825606697)) (node (lf 1925339) (lf 1135039059573309492) (lf 1925339) (lf 1925339)) (node (lf 8855504637150434525356) (lf 891800691847594016) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403111059) (lf 107215269789760) (lf 10403111059) (lf 10403111059)) (node (lf 319511) (lf 1080949682676662296) (lf 319511) (lf 319511)) (node (lf 15101255833) (lf 9372081032898448162936) (lf 15101255833) (lf 15101255833)) (lf 16443416757)) (node (node (lf 981871590655615122) (lf 878297596391964716) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661785629) (lf 8412526031313100505116) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690001951) (lf 882803943993278496) (lf 53332690001951) (lf 53332690001951)) (lf 8523849825)) (node (node (lf 53328528793625) (lf 963886881576763476) (lf 53328528793625) (lf 53328528793625)) (node (lf 869299194305118368) (lf 9150422822457658785832) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13208400242012120989734) (lf 122056126218266) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3309873))) (node (node (node (lf 13356032135) (lf 3539303) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 1135001673762045996) (lf 1417261) (lf 1417261)) (node (lf 22549364817) (lf 9298276008120105762874) (lf 22549364817) (lf 22549364817)) (node (lf 140203907735727) (lf 108857020432432) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838675991) (lf 878307490654584856) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361316282518) (lf 7896044216647034552344) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117010369560772760) (lf 1062947927477813256) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 8389615723)) (node (node (lf 14832345243) (lf 1026927929101942830) (lf 14832345243) (lf 14832345243)) (node (lf 106115557138605) (lf 8412724189696705167388) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161194702) (lf 78074452492296) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3326211)) (node (node (lf 88521223381137) (lf 131956428505099) (lf 88521223381137) (lf 88521223381137)) (node (lf 11953940565910645915652) (lf 1144046258022760488) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175112393) (lf 14764703792) (lf 16175112393) (lf 16175112393)) (lf 3506491))) (node (node (node (lf 7379454313395251101828) (lf 3424627) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819226767) (lf 1026926277821235264) (lf 12819226767) (lf 12819226767)) (node (lf 14295916741) (lf 9372081002112122585152) (lf 14295916741) (lf 14295916741)) (node (lf 811091) (lf 999907975236288582) (lf 811091) (lf 811091))) (node (node (lf 1261038683667218440) (lf 963877533110681628) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526441) (lf 9298275989428408090648) (lf 12953526441) (lf 12953526441)) (node (lf 14967070931) (lf 12617932860) (lf 14967070931) (lf 14967070931)) (lf 68727731888189)) (node (node (lf 52228882915343) (lf 1135014320561684532) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 8264925058224903012382) (lf 4362592315) (lf 4362592315)) (node (lf 6510223393) (lf 7231844327605877866504) (lf 6510223393) (lf 6510223393)) (lf 3326223)) (node (node (lf 1368227) (lf 1144040762276560998) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 1080973873275011116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742819) (lf 130855037943876) (lf 7315742819) (lf 7315742819)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 1116978479159509020) (lf 11745435815) (lf 11745435815)) (node (lf 876611) (lf 8486340042399976734772) (lf 876611) (lf 876611)) (node (lf 1639378441399468076) (lf 7305757407988951777294) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 87970662170760) (lf 3244417) (lf 87970662170760) (lf 87970662170760)) (node (lf 1482931) (lf 136355549151352) (lf 1482931) (lf 1482931)) (node (lf 14967038151) (lf 1144046261109768278) (lf 14967038151) (lf 14967038151)) (lf 7852564565)) (node (node (lf 32437673631771) (lf 878304193193394216) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026805) (lf 8264916049926136627228) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890928797) (lf 14899142750) (lf 123709890928797) (lf 123709890928797)) (lf 8523735135)) (node (node (lf 122608365592719) (lf 1116999922857476160) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592289) (lf 9298275992726942973982) (lf 4362592289) (lf 4362592289)) (node (lf 15906676963) (lf 9530114062) (lf 15906676963) (lf 15906676963)) (lf 3326241))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 11342766217) (lf 131952670801960) (lf 11342766217) (lf 11342766217)) (node (lf 15906611405) (lf 8412616119798322495546) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 7231970441589584003104) (lf 1957999) (lf 1957999))) (node (node (lf 14295474329) (lf 123158389719136) (lf 14295474329) (lf 14295474329)) (node (lf 1515687) (lf 8264852997332330070040) (lf 1515687) (lf 1515687)) (node (lf 15101239497) (lf 16577003528) (lf 15101239497) (lf 15101239497)) (lf 974951)) (node (node (lf 1286173) (lf 954870334929666092) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899919622172) (lf 9297969746852769595420) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 12913288357932669026390) (lf 107764152565808) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 8523620417)) (node (node (lf 10625756950164884652056) (lf 131955624009812) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1597507) (lf 1080973873006575656) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 103364830920736) (lf 16040911015) (lf 16040911015)) (lf 3424565))) (node (node (node (lf 9740205143286557491204) (lf 3244397) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7315365933) (lf 131953073455150) (lf 7315365933) (lf 7315365933)) (node (lf 5839151123) (lf 9371846814931498893376) (lf 5839151123) (lf 5839151123)) (node (lf 8855513644349823500462) (lf 130849266335792) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546515) (lf 1026927927625547800) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 9150422813661565763608) (lf 3825639449) (lf 3825639449)) (node (lf 6376104027) (lf 9530433550) (lf 6376104027) (lf 6376104027)) (lf 17114833147)) (node (node (lf 121508719763613) (lf 1135014320159031342) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472877) (lf 9150611967044938924060) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918370892693662) (lf 103363220307976) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3383707)) (node (node (lf 123705863938193) (lf 1135030259721961483) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412634141899923931268) (lf 6862999537914772619308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712081609) (lf 107764756545596) (lf 16712081609) (lf 16712081609)) (lf 3326269))) (node (node (node (lf 122891) (lf 3375481) (lf 122891) (lf 122891)) (node (lf 131404458745999) (lf 1026930675867746376) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916741) (lf 1080987069293789256) (lf 14295916741) (lf 14295916741)) (lf 2007267)) (node (node (lf 10268893321) (lf 131954482839580) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 8264852999531353325596) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 13154312260) (lf 16846119067) (lf 16846119067)) (lf 68726792364093)) (node (node (lf 86441664369572614550798358) (lf 954870335869190202) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341807) (lf 9150395795362336374814) (lf 4228341807) (lf 4228341807)) (node (lf 15101321377) (lf 891787497708060680) (lf 15101321377) (lf 15101321377)) (lf 3408153)) (node (node (lf 6778429475) (lf 139654083887115) (lf 6778429475) (lf 6778429475)) (node (lf 40136939708425) (lf 1080987067414741036) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355992209000642732130) (lf 129755660517446) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p32997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1562760cec10c351dae3f0876aa00f05dc5135005878e3cda801c1530e2d4006200845480fb15ac22b407b80f6005c03e4fff8d5a1c4a7fec6ff0a253a6e15c867b1d361f1a7fdc05104fa025a7fcc2ef018d3fde17c80c69feb0bc40634ff3832a0b5a7f8c4f10d193fbe20e80749fdb090416b4fc19f8237123e7c2b90fce1f3a3c5c88f0f153fae17b83b29f5b183c7d64ef785ae0144139809a905f3bdc4174fe98be217bc2c485c49fcf1a943894fe59b7e36b40a18de49fc70eac37c8a7a9fc30f2c21c4e678df2399a743c2a11d0d20ce4cb89a30e76267a3f7c83310da1fba7efc2f703e53f7600f80949fb7382c0a28db69fb31ba43974bd997b22f3c39d8bda9faf09dc16b4fd5808e00cc0394fcb87163f2c0d44fd19fa205040a38db49fa709ec7424fd19b8e05146d44937923624ec14389369f9f15d4289431b85420c6a7e6c27b0c1a093a7e5c2c107653f261d182909f8f18443464851910a21427e2c60d04a11ee63f087b890eb21d433d4fc384f618347da479790861e5a7e0c1411b651f6e3c487da9f7f0f1c20d8f369f773eec3464fbd9f3e203a7c1c1991f05217642e888f101d019e1e3843b1f310196033800100c91ece14a87658eca21f43d94825910a20927ddc3cd0c1e10e27dcc6110c1e1a327cec27b1f393d362778f4c8f3f1f843cf46098c1618243464fb7874607027dac2550042026a777c3c7006a10641ef481b9dde206a7d9c4f90c1610e27d8c15d0a513ebe27d81389f5b07ec12a4fab8e5215727d4c3cd0d191f7644787dc9f4f159c2894fa585ee0ed27d1c25d1bfd1e76436879c9f43183413182509f3f223c4174f9d8c1a19827cdc60d04aa00a421c4f998c1a10e27cbc4ef0ab93e5604c8f9381363e4602380a69f1f036c75e4f8d81661c5a7c5c047013a02527c4c48501913e1e1818f858c1a09527c1c0b31f0313ec09b4f7f880608e47bec4591ef70a547bcc7b710293dde36486c50aad3dd6215827303ee093a7b9c19f072e026a7b8c4170da2136c1ec85e69edf0c4409c4f6d81920d640664f6b806a01e27b4c04d081e0fd27b3c10d1ecb12240644f638c3a157c41a4f61854a0a8c0154f5f8b7a10341fa4f5d84f6025a3dbc83f0f6d3d6e0c885589eb33d5c11f82d69eaf090408780789e6f00dc21d8f369d6f10fc75b4f558316063c16b4e7d842e39f2431c57308b1157e41f88628ab7157c217855a9ea710c421b85589ea3195432784389dcf1b141c98ee68e5f1b143974f4f806a10641f0476d8eda22343b041ab85820af40d54f4d8afa14b2405c80b08453d2e3f5880e9e9321f43b24f47911e21727a2c5e109b10c2614c811f06113d0e14c83089e8313a40bb81249e7f0b341dd4f3d83c20ee279dc1dd07713ce63b787eb911e1faa79bc48107b93cd641c888d10193cce35f8e7c9e63044403a47bf910a1efa3e8c8990fa13cbe2e886648f7b3bac15547598eb21ef41554f2d8b3e1a32795c0db08b6125a77ccef905553ca61b486369e4f1b142a3872f059a12a2792cef105553c8e08b80748f870a641c0811f0d760bb406a87c29e43127c2ac4f1f822e07ba78ec4750d193c6e1c583ba9e3304340634f17872e197a77dc6ad1df53c5617b8f0b871a0ed275ec6bb0d2a3a3436688219e1620823e1c17f05723af43ca475d8eba1f0a155c29705553c4e36286df0e553c46449881a9e1f370c6e083fd1b893c3677f80f68f8b0ae436687c51e17226443f4f098eb21f4c18347ab85d61aec3d54f0785de0ed2782c6290779220e44288829e071ab438a4f0181f23bfe3ad88889dfb1b7c38947ab847a1b343d58871110d3bee31287129df33ba44404845873206822bcc7870af21d7442241a7890a033a0d1c1a3059a069a77bc88f0f353bd61c683ba8f0322143c04ef3904e214e43888529de33bac07a4eef91261dfa439c77d01e91d7e3af88730cf53bb6768877c9dd71dfc774c8930f793b9e375872e9dcb1d7c3e282b8909b22644264ee381ea3a6615c8e990ef93b86174823d01f21eac43887829dbf16fc16b47e38fc60eb276ec41d1db7045c03c478587fa33323adc75b0f093b6615086c50dd61a32158c29f0561395672a86f91ca53b5e08880789dab0dfc769c6d9060f0a641834d8787ce361a768c89910413b3e36f872c9d9b35946b083fd1ac51c662c0810d02ba07ca38bc4f5026d0ef638c867d0e2d0ee61de82bd07713b2e6368cb199621ce4659448f891e14a2764c1891d8f02cc09b4ec5871a1cba761c49f07e53b0642f87ed90fa1fb275fc2cb0769126636084989d7b22143e443f587920fd217ec095012e01dc03a80e5072a0bf47444ebb90da20ca75cc3c10b3200c41ea4eb78c0e10e275ac60108713ace0fd868c9d6304240634eaf8fe21e9e41f87a69d5b13dc3464eab861e061c09a4ea9808a3a9e13780869d4b13ec21c4ea3806208e41ff8ea1807e0182043c07f010d3a7e17c83ba9d3b125433d88231d37224c43a47f5911a1fd274cc8990f893a5e01480210b7a0fd274ac045010d3a4e1cc86df1d153a46446876c8207040c16b4789911a1e223d1c87d0f453a3e1bb829906420c1a746c45b09293a2e362854b0e5d3a26363822305ad3a1e1c986eb06353a16226809a8cb31b1432c8e8384561712740c6bf0d82326a73fc37706f2303a73ec5850b65) (ReplayFast.packedGroup 6 0x439281fc4e5220e15a43c4903ea23313bc75b511787a2266288ac27d04fe0b5a7ebc2731fad444e0ce819f05ad44462fa880a822b15a408a4ba3850e2e8a887c157016604ea252c4a508c944362b4910b89be1502849d09309ad44262fa861a8cf71f6433d510782d213a409250898b1e42242f5510584fe3e52881c04f00a20b5a7f9c1971fe513b622383c91d6d13ae27584ed08de201640e8804a203116c24a846f1e22208a87fc43d209d43f621e9050a1f71f3c41584951086138428850f99d1a049287bc10f201543d62cc83d6a1e73b943d4823ca1e30c5c18c872ca1df19842e38664a1db044c08082d6a1d71f3c41550e98f3a1dca873c5a707b53c860888f209daf00cc76b50e581fe0b5a871c05705ad43860b28084a1bf05c404250dd81664366019848521b1436e01990d98222032286bc49b08c9435623e8464a1a7180475250d18076017a867c60d1d4943361278253043e432e1c78280a193159c28750c78b7a17aa862c26f217d430e0fd858ca183124423384d6a17f05dc04450bd818e1adc06450bb9dca1df407c50b984ae093285bc1eb216b0e241da50b38322112c7c550b1813a11347fd8f551f1542be04e8047215b11347ae50ab890a032a854c58103d9429e30286030d193f0e0638fc3019142961f682650b5e197a851c6f10a1d4286302860320e1427e7f8868d0c0a10e284ec27b04a9426e3e6883aa1330f1c21e8438a12f1a9438a509589fe0c6409d4f65806e3d927abc601088a199c7ab509389220faa068c2a70197034400c80caa123061404d508f89fa1a32846c43f0c663f8638487031fe23f84346508b830a40da844c5af07d9421e21f85a50b3e3fc429685290e063c727b3c0371ecd42160bb80849133111444c40e3806a038a841c6e30d194206796863aa0ff025c0e2809aa0fb3d24751473387261bac3994f2d8b4a3cb283dc425086218da83cc48907b541de04a804f05ad41d630086670c6d41ce225855ca0e311dc243868c82531394094411589be1442081c115020541be1f583d30fea1fa2836c4a301d141ae10183d4a0d30e3c18d504f806a122482750678d5e1c52832c7f50ec1038e207804d00e9037e06f80e30055418e7488084a0c31be430f505f803e01d282ecee70cc9416e2de83f0a0b3083c3d1885f0c35415e1ef83dd08ee1acc2d0868c9d4b11247525055810e414e3ba87b7051d414624483dca09f10641ee504d809a00aa825c6f90c39412624f83f0a00b0fec80250478eae202a80dd01b07a9411617982b0a0870ffc1e950418b32186a81fc82d0a2140f611c828ea07700ec7535039883a136a81bc14f1d8d40d62bf8558a06719942ad85af09220fba447c4df111d40c6132809aa05f1394093502d8c3a1084289502b829e3c82814c26314ad409e20b83daa04b003c107502390de19227cec78909ca3e74092501389be1f327e1c6b705613eae26f87c89f3b00443e44f5f887600dc8094f59888a3d5e2de865e821700ec04240fd81fa042c16b4f41888a0fca795c44700a6026a790c0b301913b0e2df822e90eb05dc43a8e8d8012021273ec5f504de192a451c57d09de11242ae48a188220fd244cc5bd07e9224e02987e69123111c0298094911f0f0c3e4488588862212446c44d1f8522162778f2090fb00cc7ac42fd808e0bf23e1c1af0f8521ee0198f5690f311247d548778d823caa43ac0811e8121c635f8e7c90db110c76145b58d7e16d22dbc6bf0b6d16c635f85b08b671afc2d943d387820f4a1ebc3c107ad0f561e083d486170a64185430585320c1224ac6c10929210e3608e8c8d9b1aec36644978d82125a1f7c3c307dd04ae040812a8253020409441278102049a1f6c3c307d904960408124811301fc044408580fe02121f5c3c307d5200e2268f9c8fcf11147af47d98fce1f623d6c7e70f591e1e3f387868fc32214401477b910a1dea3abc7e10ead1f7e3f087de8eef1f843bb47cd911e1f3200ac88f00291e8644787a09053210c414481d908620723c8c8430f21212e438884a8fff21c43ff4867912621d23a9c8930ea5216644988909093224c42447d391261f4a057c899015d1e4e44c8792907f20fc451483990da22823aac87d0ea91fe643e87f88f9322343e44751911a1d42404c88d10cd201e44688388cf721ec33d480590f219ea401c8770cf517fe42c85fe8847201c21147cd900a108a3e5c80908451f26401842285731f3415c47c78f960ae23bdc7c905711de63e382b8815f1de405747538ef602ba00ac75300291d5e3ab80148eab1d5400a47518ea2005274ac07f1d29408601a83de9e9f0f1c7a74ecf8d8a3b3a762c6c51d890fe61e483f887e30f241f8472b8d8a1caa399c6c50e651cb6362872c88cb0f2c23243dd878e0f72398c6c50e613a0e3638e828b8b1b1c2e243f787920fda1f9c3c907e516361e6858c87b70f1c1ed43e3878e0f8a1f0c3c707c10f7e1e383de9d2f111474b44a98d9212a27fdc44d1ff53a0635d8e80a03f21ac41ec86d1079407601282490275406e3f58762891f16042475019888a10e27f8c4f31fe13cde1e4840b1e6d123e21d848ea02f110c790486f907e21ba80ac5a10b521a32809c3c709020f8a808c71f0c953d6e22584ef0afa3d6a807c3c7082e3cda806c6e504a5402e024804b05ad402622484ef0afa)) (q (ReplayFast.packedGroup 6 0xcc798528b84560a02944c64d203e14fa92bd2570a814a1e3bb8840a50b0d741dc51638112458c14852839ef20a42940c3a50dfa1d2a039c11700e549fe14782e305213dbe12c8fc880e701d42f180728e1b1c34346412589ea05647b740ab81560354092463d82aa18f2903d2070b3949f644086cca4f7014c015527984b248aa829d03b04de414a93bd05d1f0949d62b98456a4e710d433252718cae19a2928c03f08024942937c44700a622441f9816509221502168c2d1048549469289000a4db08e4929526b8d421d62934c60d0cc9499e120807aa48f014c40a924710de108432350498886412292dd25b010d499624f921aa25f127c27d801f225d3ef67de8512a4c710d40155173a2e611428e5c3c923954986020816b0109497e088807aa0c7418c02f525d871a112c398525b8eea21bc3255259809a0fd292bc8410eee021292ac24d004a04ea929c03b08aa49468b78060a49f13940b38126a49b1bf419f40b7816e060c09b524b828e3eda44cc053113149260aa8f82a48f111c40a880d10de201c2a1853f02ca124404d83f904ca16bc326524583be072444852438136074c04b52418322127c04d83f90ab609942d7871b0c9948fe2b28456a47b00d41f0523b85320e043e75239842e48de2c285b4a46b0d7c1de523382e22f7a918c16f021548be1888250a45b180421f91951fb210e2852c0451d221fd48528086a4570e8c14a522989ca050c0924ffd828e15a426f8ffca44f217430d5225805e100c1e94621887e10dc310852ea44700fc1f652218de21862232c0b908c9487e1e4840b10d911ce16f80f4856b036c42140fb8a0e1a6c23940f381f60ad407950e380aa438a17ac6ab05ea0ac290ec88b0d99486e27784430aad486601d9217a302017a90ad17508ad484e08884daa423009400d80cc88df116c237501987924062907c03b02161db48fb520d8b0a3a6a905c053088e0fca904c0db2201416e222905aa40f1b344248880a40b080c1028340a407102c1ed52018806114a8ffc177021547f621d83daa3f7285450b83d114352fd60b080ca97d71474357871097cf152c5f2c3990e612f8635d82ed01aa1dea5efc03b20c601820d3c29f054a069a199c33317ea2f9418f8bea86670ccc5f3832917c10cce191833317bd47e629b9100a3ef100c017805ea3eb09d413c82d6a3e716842dc90c2a3e3203422b48758f123a4443a51ef8db20e048a4d14910fd47b62cf8ff081c3038401551eb854607ec7f851e9872a0e447c251e789063fc28f2c0330141478e7a58454a3c31d7444b51df886e10bc8eec6c70d8a196a8edc02d23b300ec03051d78036094a8b5c7b722d547568058078a3a7006400b80e8a3a317d43e451cf82a246f28e6c165092215128e5c05310d914c602283ec8a5714ac2148530826710dc0998254a39310ac12a51c78e3e150a8e2c04507d50bf601a840f05f920de30382528fbf1f7c41b47ef87a61fbc28851c387fa218a8e0c10f237f0ab406351bd885610a418891bb827646e60128252a36f00fc1f551b59e960f4a31ec0b3062204ea31ac635085618f2338c0d705be03d43be877f1da23ba424a8671055508960158f61044a0b5a371c0d5036e03e2370c6e10dc610e28d9c03721fb102c87e51b1882a013444c51af87fa114a8d6c3c7087610e28d5c6df0e2146a634b86cc86370e1c18d51a783c20d641db51a580a6111c04b51a38d360b9419982aa9c83390437c8e42a3430e5c32b8ecea33f1ac4372831b057a0ac28cec6510e61466e06a80f4a33311548ba8086a32f1b7c3974fa789be3e9a405c07f02ee13a44058084a32b13bc2248438a32715942285191a2da40028c7c57108a1463623290a6a3171f2442d861ca313214441285b30cee12528c3cf530aae0e643965145807e137c8a245ab8b563b1a8c2c15309ea14a28c1c4370a5146068b78452a0c7418c3b04423884645fe75d850e9d93053c764517d8d8617a28bdc5a71ebd45e63028603091a11ec3465177a0c620328bac777102d45ce3e4880ca2e32034748810aa2df1dac40b4753802a1d4c3bc516d8ff220428b5c81508a945a627287cca2cf20442285073832241ca875d0eb09294596147808922c73a443d747d98fb2215a8b0c5c105ad457e00f8078a2bb13ec0d4515b8c021982405c77710153ce601783ff02163ce41ea4091885e024476351598d6a0ac2898c60d2139408e74891308f97408c3e551578016018284dd09b0a813fbe0888feea2a7096c2fa9153224545567f680729d5f3abc107501b87fe00bc7518599203544b627c912ca2a7157c3e5515189f210e28a7c46721eb00c487a514d808a02128a5c4a307e5451627184e1005e0ffc1f5805f01ae45128a4c7d1060d451e289856309b545161e983d507d60fb423585851d39450e20e807aa2830b440d45051882e4142892c489224944fe137808885fb111c02683f505fa0fca89ec04d0792104c43645178df215d428b513b8b32418289cc52d0a521abc370868ca26f104444c513580a644ce1e4841110d90e4e37583930e5944c60b2810aa25f04f487885608b570e4409d45a38b4616ac346512d8c2210e2895c86f0ee944a60b3810aa24f1204892c40b07b9448e2cc9108a24315ec293511f833e3e5288ec1651d8d446e153820a9fdb08fc7f650e58236) (ReplayFast.packedGroup 6 0x15ec5f890e51ec707dc7614bf189b6134c3688553261216fc33247b18262112c7978dd51c0e37140cc84fb1f2a099413d863d1c12378c89187b11edd04c61fd8f2f1c0e3d8c87a8e071baa36cc0408e0509d237148a98e09089a096c2cc816904f6183481281311bc6098c7d083a31d0e43bc1dc8bf0a04b011c12d859900623b5c118902520c1454e1e091528263380c233844d006604440b080c9004a02c40985365875615bc0e04f639e5e0fec7038f6321e94d8600d8f849ec7381c6ea825b1c0a37149b08de304c64d8c70485f521ba3d8c7015363808e113413d860d1d0a093c0ca8197003607dc7f6811b823601e29b0c46700660444059815501913cbe99e83cf08063cbc766535f8102139493a9343a3a22032797c3fd267a0f3c7878dff1ba63cbc9a18e009e5f0fec797844b26bb011c13d8f95033e06748824f2f88064cf41e78f2f1d994d6e27a852ea64b011c7f74f2f808e0ff499e83fb079e0f047878dff1bfa15b498b880d100e4d6c6d88081264a05a427485f30bea150c700871b1dae113413d8f2f10054d6e6e99317101e3d1c9ad844d224638029adcdd32246011c700827b1f2a06540cb91059fda3b5a08dc11b21ca3fcc88247cb81021f2a9acc16926af13a42a05355a696216a9a9c7b105293d8e7fe86ff1ec5409642d885f0f121e8c81292288f633d1c3d853518fa61de23e5c4e90f954d3e27a8138a137137c2b4909aa69b111c1fd805307ea16bc44c80a71c0e375470491a50bea4d261328649267221a299ed34900a6381c899933ca23f0b5c7eb911ea67b0fec44c84471c1217d46ea805307ea16bc99e8e04a697020499252b589f64ad29a4c44707f6014c1fa85af1132100c9a29306a68f4c5c99c880ea60f014c0538d6d1ad6356c8d285f5226609949838d68a68b111c1fd805307ea16bc44c933b1bba44f46ec93451b794cee223805307ea16bc44c933b1b96385489e8e11268b15b498b933f8e3e491a99dc05322664cec99f8dc92687448c9a0c55f102a46f299fd33b0bea111c02983f50b5e4cf6891885b10121c7c323533b888e014c1f984911132384c6e6856d09464c5c407880d1e8e201c2cc825b0c3610842a081651f2a21ec7eb53399e8e448a098c27b1f0a3e540989337a3d2069299ac85d262d489e9139316a60f19249839316a3cf14b48f3852aa21f13d488753338aea4cc61d381c0a65f4ad40b1532d885210dc31c532b8d8e1b2402983f88c4310fc31a86210c7535ce27284df1ae53f560848fd49af3100c1fe8d78a653013c0ce84a10162040407453278d8e0fe284fc43f213d4c062129300a5f74bec95c532589d21f22093c4e902d2049a991c2a5054204ea990c3fd08a94c7e0b2871b0a851c5e0a981851fba1c5a98ec4f50c7944760aa911ca63713fc8475319808e3c8e04e8f22a0d3094c834824ea62f15b422b5315a2ce0f4a744c6071d114c4e0128134a62310a4987c4370c7546f62bb84569d6746f4759530d8896026a985c425086218ea83bcf5520ed4c2636480e505ad45f6363917ca5270bbc9494f4d887e1c3c0af8f4ca60f2024406488f911e20327a5c3d51e96464a759c0b302aa181c75953058b1e4c0e37886349d5f00c47575057882e415a7cec0811f394abe78992aea5571a8c955519b85be466a81fc143207d493e0a1924ea5cb1a4c36651c1806647028d3c2ef234d02be14e80aea3e70984972460f8c1e47ca828c03720a1467e1a7919ea3530b848d450d789ee435a892c03722493b0676083d49ee7112c7b9529f86b64a7a861c60f21854c062188638a5ff21a432552fda5f61152948c43f25214bee7a583d4a1bb055c86e52ed809a4bb297cc4430792446297bc3ab05214bd61c48280a37317d43244e89862246e409a487d89be1594321923f1e6a150a0c1c04d08263b5c08880330166053c85e80c710f60ac4755887d0946060c074487d809a21ec43e8e890d920fda979c567238d3fbe0198feea37f044c8df486d879221b2790c0331e414bc6019810920553c5e78b865aa5df13bc84ac57d0a513ace31e83110c7218dc84a84fd04a61ab475952ed88263b5a975c57108ad1d5e1e0807f053a0a6c01d8403005e11543ab88169f1b055c7c652e9881e40828fbc03f23ed4b9e2009222a247096c891512189de4482755c1511d554b96303830d04a13c8e0198f22a5c7439403c52e1808e027479152df831e3fb296ec8830fa94b6e014824ea5b3110c21c52d78806478e8f18eb8a5ab203c969c7eb1d714b4624f841120b54b3e0299136a59b00ec86f52cb89be144a7d4c3cb1f51459e3f69166a593489c80052c7805a08e492852c580a6487a961c5a70912409a764c4fb1d91409e21e9026a58313d40a9848ea57f10f420590e6a57b181c12752bb806a103c1ee51278876449a8b8d17110c53abe75783d4a57315b422952b787fe471292bc1710ad2137c92b52b5816604f2331c49f09a5197633184310cb94ace0598134a56312842ac52af8e623b9c1c6836e9fcb1a841554fd19fa23f92956c53705694aae284846ea553035c07a52a78fa23b4a952c0d50f7a03c2951c05b04794a8634e82aaa53f0bbc94ec6b105614a6e36c8f42a5330e5c3985297a2ea42fa94ac57d03dd4a4e1c583b6a5231c3c31c528f917e00aa785c2fb1e154a3621b863c9e63))) (q (q (ReplayFast.packedGroup 6 0xfd42e085af19aa4e0c79582650c9221bc40a807ca70732ec2c081cb1eaa1b449c0c48509b54d561e0809d022e3e2c38b807b031e3fb46958ce3224617d49aa4ecd879e0fec98c8ecca6df4de46d8526787f64e04029844707ea21b46b4809d022e3e2c2e0807b04824dba44cc3fb079e22641fd8ecd1a12341404e811724cd4e0676690b31bf94df66948d251ad637fc9bbc09d022e01ec44891a504824dda9bdc27b0cbd499e93390b08c87190c9b6d1e31bb5349e0ae80c88c874db4007937b23c6190a691c82b0f0e03d2321ce0d26fa348c693802f035a0f0411c93811c22159426f9193101e205440688110fd61edc4038f49244a0f54751806100ca1a7c23485931bfe001c01e8411088e4b3c80983f31c2a17f424888670a7e1dfc32180f505ca0a4a9c0c239005e112c0c8857f013609ec70a845524a220546ff886f24814dee9b6800f23c64dea880c0d722012dd62378b7510e1228622388a0a6ff1b4416b537ba6f64df6029934d1bfd4dee2c08455101e20443f58f49244a119c11c8ea300ca37fc0758411088e0fd426d85d30b9a2efa9b6d36d23c635aa9bcc18520054dde0c58fd686e70dcc123836ca6eb12fc0655373847e10747f6930926e31b0c26c536f9a4234747aa536d801e4dae04e9324a2af4a74065438f871e0b5a784cf090ef13abe2fa87cc8fe700bc75c859904b608e43f98eaf0ed6455a74ec46b08d23a729b3c829092949be3ce87b499b310449374ccd871a1cc2098c41119b1003e66681311c0e37540078ec19d8238229a3c479268d3d7637d861e8fbf1f7c1a0400f801e029c6668dd51aca00bc09893670fe61dac7ae9369847201827aec44d1eb94d9e6668e0702623ae27aec0391eb94d8e24d868ca6bb05a42748542a69b08e40179250a68f02d486b5345a47620aa98fc44d04f6200c98f809aa67b3f5c127533b8b5e0fd299ac3ab0e3e1d2a983c5bd07f1201622d880508dd40b612e86ff8dfe18762fa861c9f0f097437f8147205933367c38ccca4d3219c4278870a2c3213443f86cc999b003c05381311b9634946b58ddb005e08e422a9251101e20546ff87eb0f6e014c22391a511220f5493c8265072a37a41478273040e104453183f3055a4c225bac81d10a9003e0078d11001e33540988d2922c234223d3c44d0d8a1b1c13d9268801f2dd40078dd482371c6c332400f96ea4c1c0988eb90fe2157c8918e090b3200c430687e90f121e9c68683c1199a381420e800f02364d2c6d94ccd96ea4c1c0988eb90fe2157c8918e09083a3332983cb751c0d3b062fa8ec08f631ec43f84ec18062166412d8ec09f930a9414f80cc9f2b15cc7304cd98cd22a02661c4551ef20a3a5baccc31f0e37fc66c8f871bb6372c0188d25008e04c41e083d308ce3f2496a8e1508aa205440687b7100e4c1c708856d083a354c43d823124f237a45ba8fd719ae03fc248815526b236e25bac8071b963e54217863d1b724d2c27481690a86190c5ba53079bb6115440a87b7008e112c04d82651aa608c41d5829281ff00cc07f80b101914b560238fd29f9304c47c38dcb1a4a059496a8e1508aa203440393071c2215b47e48241047e3fcc6dc932b89d2471a983cd25008e06740cf92e39fda354a96ac27b02623e1c01883d308ce0f542c78ddb1b96011c1e092d51c2215b495c880d083a4b8c15f82cb047e16fc76185ed003601e41dd84cf0756316a971c41d100e1134023809702ca34946e58fc9048201bc7f98db9269613a49ac85f30a86124438d84d70bc2198296ac0471a4a06740cf8fed1ec634947f68047006634946bc518b821e0ab45fa5161a5aa4c827eec15502752eae144828517553f260238d529f0f04c48f14f2f84ba3f226bcc41d25c5354e20e8ed699b31fb4408932099af03fc05880e899a705a46604cc3998634946ed84152675330e0988eb9236244f46614ccf882a21ec8b083f4998305047db41318262330466a8ccf19a60ffc6a94ccf88060ff46674cd5888e4caa660c1311a221b2436383fb008e0fdc1fe8d08841f112c0cc8fdd027904c60988cc1269a08ba098ccc102621fc42af83fb1c0e37541078e0522463824666c44b1a1a4d72107ccc11a1a375470381310fd21e243f887a70abe0fec1e080310b32448c704800f269636cc306811a801f11347038dd504b6343402384210be609ec7ca8165023636cc76b8231041e003c0fa8f870255046e226827b1f2a011c9b18197032a098c7f6831104aa006c0fb811a998304c43f68811198233348de8d788a2313942884ccd9982100c1fd844700a60fd42d78899260d330666081310fda20441e791bd1e1d3306660934499871fb44088cc31b7a4c5c6ec4cc38fda20443f8855f19864c5c8918dcc9987448c709413182623434660c3fb08060ff47978cd719863304666889900a644cc66c934719a93cbe6828d2519e233a444c913d0b32096c6958d1d266a4422098d33d1e5e04c4117511f8bea462a812c8350f63157c30f451182861442117cd6507fe37e2098c3fb1e5e381c09887b11b6608bc87a4bf184fe067c742422f88ce381c2cc80811baa37145f88e0922a61394701857b0222112c6ea8dc5008e136c26986d1094219a488f8fd707560b2c0fb823f045e0eec2e48c6a97e3119c225804704f618347428165033e06748128fed1c06) (ReplayFast.packedGroup 6 0x1ac0848fc908ce0a9414f80c7029e057409f87ef07fa284c68247ef9a2a338c01884e50ae21fba67bc41d09a533a601b806b021a507a53bc189027929a630393ae94c30a049d7406b99e201ac991800f1a4a33f45308d2b00da32ec534826504b600b411c828f24a21ebc682880900a6111c206933b237129a6991806b001e33f403682a3054242e45308d2b00d63494991800f19fa029c65d91a51a0a50449644a61a64628ee15182a1226101aea16806a941f11345078e8494233de497b4a0f9f220262097c02f280d023621e85a70c6501ae67b812f19e233a41d182a30c0e0a8412a8265058a0aec1d9942f00d6508c05380a3011a4fc467e9283264101ae0978cf119d20e8c41b82c505760ecc31686290c6229e44ce80a700d6408462e83fd19f904be0978d048a371edc148412f99e233a41d188370c0e0b1415d83b3147604bc50880a6825f111c1e482a1053e508c5308a69112218c41938439141e146c0978162947720dc16282bb07660b1c14f80a3284618b453b8a11048628eaa17c257106d50b6130883785460a8441b542b87fa478aa12c2c7058a0a8c150824d04a61834140542385420a7c5308a69065229ea51dca3b040a2982991cce919ba508c1508ce32646443c68a9427229a042ca12542982ce042ca13ce91101a49d2a11c167284644a48a694259976284468254239d2215dc8f8532382ca0a841528cdd19c605c409e84fb1a39457616282c905420a9409a915d264550861328f84a83f12247e4478588061e12826c58309a5284e15182a507924132508c3c905460a94019904c841f13ec107406d808e4fc2035c06b00da3d823dfc7bf0555283e150829f1422283c18f8a12a83b169484f541ba0a25066214863ca65736c40b4932aa82f160c26d4fdd8f3206fa18ac0b3062a3f72a0ac0090251488621d8481224248848fe54138d6a1a3286ac49d21a950462c7940ca81f1bf41d3874aa7734ee46ac51ed8b4a47b2964c5f52591503601b8489082e0f82a05c42f0a5d299e1028a66a1ab02e486a54098aba12ac2b05187886215ec24d9186a80f00fc1fe880f101a20443f587f51e920f5497380610b1e16bc11885e89cf310fc73c52218b1e4882a02d18f10ba4ea2a01c6072131500600c90d6a233112c88c53ffa242435c38353fd860604f2873c43d082e439a9fdc19925694fe60598fdc9f9f13940a18fcea7ef1bc49ad53f5846217ba9f9caa317ce28c292ac4f502b24952970c03508324b829f8c3c7006a3d829f7c42f02794fb620c8f30a7d724e41028944a7d321748844ce599ca338c16b53e78842150a9f2c4d509e212a29c5c16121b139e6387938a8e1b4394118807a8e0f1c1c386447d8aea39e205ac47d016a03227d8c43f1f614f8e0ad870f27014f8618b8f84a7bf457409d4e8d82ce3a34914525586224952806d00d20d1198e2088662a12b13bc0ae9094a7bb1bf47d346638afe198a9edc2f509b54f6621b852ea7af07dc12a53d5804a006c06353d381664f460a780c6a79f10541f953cd89f618f29e5c0391aa5459e8b383d4a7931c3c21f863aa78f129c2ac53c58c0e032c8cf8253004a4f128e3c4e902ee471a9e2c01b01914f0e38f853e8c431c3c31053c182e2453287bc07721ee01ea9dfc531238a453474a821d1e663bcc956525f883a497a9dec1551d8d4eee36386c30bdd4ee6225819901294ede1a183b6a15f0a7c85753b5868e031a9d9c63d086e48ba9d8c41114954ebe15082a304a94eb66a883ff19a111462b58450a757062480b53a98df218729d3c021003601d29d2c04d07ed4e8e0c98558a7430d3c129539f8b76430a9cec6f1272918662fa8618a73705749c053998bea1be430c50638076418a9cbc4df0a1d4d0e9a18454a72b16048a753938842143a8abc10d02ba12148ab93808f6316643d88eb8a18f10448634f5d8b323d727d7c18902a20c447d753919f5a1a329c7d31b027946d68da84548b1317c42f785890b593c762418f1ca71b05a49b24fcf8df23f3a9c5c4f502b214b29adc15726b53f1e12a8fad1f8d4e26743888ca70f16bc2f652cb8ad24b2a9c2c1610a5513ae27284eaa707139c3af534f82a64d3a9c0c581090a14aa9bec10d0b02057429581ef253e032a693c10d090a349a9bbc35f03dd3bae34e82df05563bac07953558756070a273c5fd09ce1f229a4c6ad0b594cfe24884d6a4cf04449c051538462354a8a7c15f0a5542be17782d69d8315dc22c46498da21362321d14f0a5508be15680ca801f1924321800f1c0e3b046ea8e09215e36cc0c285f507f64c64117805311423cac2d79348a15f17d41e0912310b64d2c70290b3226a08ba760c6430c92003c85792cf045d1fce2be84ef10f11926321800f1c0e37543248ec104f6005c8a987f30125454e00b91551c0a06146d9808109d21fcc04b844d22a638223f9c09d0fe54556225819101351926321800f1c0e375432487f38fe63592791c49102ca442a766c10322a9226636486c50ab5192620e92e08c87003c32183fb08060ff49be864919ea33c46ae93771ba51c5e7f6810300f5192620183fd11320fec1e792671d9a014c22383f50b5e192438b8d671ada159499f923e8e2f014c7914649888e014c1fa85af07e6128c66a83c126aa35b42fa8649234a1c5c13287cb1ab119262fa844700a6)) (q (ReplayFast.packedGroup 6 0x94251ac5f10bda16e43344a2ba9360eea50fcb1f06b20d6c061852a9433044450c4069814601a404d4a19a98252bc58f835b06ae4c441ac8343146a079c0f181cd075e04e498790af0d861b245158d331432287a51acb1f06b60d5c1ac80c30c4228d453580a7142d29aea6094af163e0d6c1ab82f316ae4c44985838b14d528d658f835701861884a608a351a3242ba535d46d0b0528d61c491f294430144a614a179512285a50cca3514d6047c50c8741144129ae538874114d528d651687411469287e50f8a6f023e28caa61c2cb05a6530aa62c427086a18eaa61c225012d530617982cb021a0eea987d30b146e4c3c2ae4b5783ce0eea5aacb6116aa141c5ab430987020c22a5fc8fb005552f603894bca4e710b493954bd83c6029a049c047012552ee6f18d8308023992a05c02504a932862b485651c7132560f383b899231094a054bc5978a14242858c94978b32442868ca0963f04341dc4a89827e2a2458f4a939b9e05146d54a8f978a14345e74a37884a10a42ae4a2b951e2a4c51b853514553f6e7ed8de6a973379c2b58de2952714dc29c8a928b17162c20885c4a96f07341c581a4a96b0e2411490aea8c30734a3054b388560942a58c61714414f6621593d89f833f046f14e758a7a0ad2547ca9b151e14f45164e679cea399c6f44e758dfa1bec73a518d8c724cb48c6546187165182a57c6c5071a42baa56c3890d8e08ac8575461826a06829efc73517a104d69ef8134964710d40148254951314342858a8886371b9418d4a17963e28642838a16963f2884546850915312c7658f8b230a0e2c728a1c11722853fd603d905f1fea51827eec16710ea3f7287bcfed21ed52ae37c8fa6a0d310442c09068a953059481b52178076495a831c17120c5348e01783ff007e46bc90b880f101a20443f587f51e920f4c8db806108d2035c1748d230929192607e8648a84f059ca138084a07b096c81e54a782e244faa52c0eb09b1528e3e8937ca7b70c9c7f2521b8dce1caa310c1610c41484e2449212a307087c1404eb5889a3ad2422c57b09de127c4369017243601544225069822e12149ed8eb0842310ac8c1420d8c0e094202ec02d00b90016108800504191bb63769068a94319f434385aca93f0374a4ec54b0349526e16582bd048552660bb8bdea7473a344314663893e110c086857f268e104489986632092136424585bb0da21a3487184f92745525e8a69175235d4256242909490273aec409923e9f1706147c551d1a3a247c2a4ac0491fd933de242815d0b0203fc05a84a919ed524e1c583b4a9234e7c83853ab8afe13ec9d553e9a7d2115a8cac03f242d18263049194a153045c854548f89521362a46c4832241522e2149150833f067c986548984aa516e012813ca2a30f1c8a890569d0b10aca2d427f84fe3a12a43c4f9289d5216178929ca9070a7c17882d6a9030e2c0ea81a8a6fb0e047694ecb8e7a2f4a65ad37d1d9632d4638547f809a103c01a80e300ee12c42e593a4a8fb4ae48ba90dea8f7437c8ba9316a8f3119c287547780a64694a3ad155014d3a8601682391d41511e01a840f009a01e29bec71b288d319e39e8c669ec712149be4e8984ea3d8a674c2611d11060e67481828b5702cc2d546db87061b6a86ac4fd21a90bf603682fc8fe7064c3f94cd78092335a450c05311413f5604e8fd49a7701ac69d524188864902819c449206544e621b9138a8e71b9c21c547190fa0222a37d4271d5151b625b8560a8d700dc086848920554efe74887f5277d3cc62098f30a8d305c498b9175227d45de01d91772401519e29b8de6a8cb163c11890c6a8c701fc74887c9001a437aa30d05f1f85333e0268ccea8bf0f0c8e8541d83360c5c95a4e8d901e3a344065369805a4da22cfc59f283949b6201802f24d9476e11c91daa8bb11548b790d0a8b7182c82b506b805e3d243f6906b23b151663f3801721f9485e2009216886310c4319545787fe429282fc01920bd0db6388836ca8ab096c830545386ba51461a38252a89f195c1cb872ca89b006400f8076a8970e241ca81f0a88f3b2c65a9446a8930e541404cb58e7a32d2a23c73518dd32d63a18cb498cf1cd439d8c66a88b0bdc85a54439bda01146cd54419bea096c6e8543f870e3e9280fd01f0c8d4e0627a81570a510c5627f8314a2b3456431947198e320574758929f270150f61fd84d6a147119c851543ba50e14faa1cc00f014150de2d790c2a5b313ec1e492d89d1b1e2c7488e8ca2f345e48d65435809a0fd42e58076841f112c0cc820f048e0262a19c189200550c690f8017224d50be0cc855ca84715cc93a880f1f3e3d1c7c3530d808e4c32a0fc1672299487606a923b2439501e155814b0f221f02934c6bf0b0a49a29f8d3010cc10cce12c8332a7a3180c2c6535585fe438a99dc27b1ead46561e3843b23294c8e753917508b14a0e04b839501291b6e36d8306a4f715d49aa519180d6353a8a7d19125cd44c61c386eea173014c22383f49d63057408690aa99d300cc14f82a502124f423f7c7ef19d233f2692c0331d6129de27d82a1054a29da2f7c4110bdd29a6387914e8bdf16f42f747ef8fde34945348403197529a641b8a6904ae099465d8cf1204308e46614fc9880611548ba903a9f230a8c15283c924f51fbe01987ee9427180421f91948fdf) (q (ReplayFast.packedGroup 6 0xc48da4fa1871a3cec1dc81e3289e1cb40e88f810c9e0e34a6c93d504a93bee3158fa0960b1d045824ef9864e314e34b8c0b9df246a25c0c74117012b3e6058c3516722b3c10a87c2988b307c6288bb3188a1d0462986df1df6312e1028c4a9f031bac7738e870e5a3e0427d80271ea218ac13154d985de0d5c1da422b8cb608ac3304fbba25a3eeaa6bce8d08ad43ce1bc821505c643caa6ac6010cce196a9b1c4db09a61b3c9b154b781ba52daa69ce891af153462508feca99f178426d53718d924dc254dc5711536418294bd297247d5336a5e8eb4908b472c42254cb86260dba9cec19103dd43d66518ca50e86318a2e1c4130b86496230fc59921ea187c233939ca993450c96fc18b25bd003674885f50f92003475354c78c0e530e130929087e31b2436383f0a98309843038eb7297a4f22279d0151ebd0fd621d84f109e640541ed848d085e10dc7f885bb07ea1632656c43f0e1e421c8f3852d0b7610bc9e883f580420fd2655ccab195a1d0c63454bd89e210bc2cf54b5886a00a41c394b387120952a58c2a7000952be1a68252a95718a44ce470b8e0a1c2c7d450c989be1be4864546d83ee09cc95e4feba9363faa3b6c239005a1db2a30c40110c551762b791c68c8b08743228f32a8430e047a1817f0f2f1e5c3eb53f9874a096414853f182a233a29ecc71f2022193421085af0a7e12449d25311810a45d443150258df24094a55530f82ae13d47c685ab03514b7612d8dcea527096c931c23920a50bf604e82fca3f71b64184519b85ee087c121518d80622f128bfc31104a607ec547516784de1c7c3265127a5060692847d17526411db601d91d90eda3a9a404c4df20c21be42b3917f10c1157e137885b10ca157c40487b9102a39f4776c2910e7e115a731c6e90cc130b62b58c2c8f7b0b9c34a81b50f7a466a034c069014d394e34a845b10cd38f627c85569b03035c07c4d7d86b24a4a073c1b501aa05f2070c0e701c135561ad83b49a7b03540db84728e2f035c07b410381ae116c24b8eed01ed01d603a804b00921c5a03ac07500ee08fc0814d3586c21c52699c03b101534962338f4e8a2f119c28b4ca183ba31ba641c15f091d31e68938017226d301e20b8a809803075404a4bfd80d634322bec44b0afa06447cb4bfb8e6a268a5e7c6290e6a26825e2c40324a50a8e68682a317892f1e14f82a51a492f163f78b558c2619a25a8c26f20a92c7e1d283ab1a692c764668a978e7a2322151ca9705452c5e2b584571e6a1502151ca3b1a1a337465d803b05463a4440684570ad6347480092d11a090a8e15182a12842021a54dc85d08ad2a5e8d882a305423e1451d82651a1a341466e80451d2a466474883fd101a33f422b8fbf0ae23452305c553073203943978689095108a63f38017081a416c215860b07ba0f7c2309014844b100c017820324a503061c280d51dc902ee201945c80e30bcc58f8071044a030405d822903c60b3c1dd454d8a9a3f62537cca50e6a329a50fcc49023e2e5a112ca1f14de089458f835906b604340618a17162e1b1469e8d550aee2a5c54c873515352c5e58f80c1017601c4114c6b506ae0d0c14f8229215e0e248f98fad04a216b4586c42b0c22415a546d2dd0d99287e5378a1e951738f46508e3a94ff1bbc7d44a6f85e62c7c1ab81e714d629bc1a1820c94df030458f835705e6079c2618a6b00e21ad41a184cd1f5a29ba538c4fb27f1291639a8a4494df09442d6842b07b929ae1c483ba94af0bac3664225844a2c7c1ab8071018602ec25e80c109a20d0ca59835b0d6a1754361835706860a7c8c683dd1f5a16b2112c29f163e0d6c1ab80710d6a1b0c2ea80c3017612f452b80c105e60e24a5a822494af0f1c1e68427231a16b2510c60127e1286e3748eac80e3030c0384a198df2376a126c429084a0e2c1c6856080e301c40f18111014d01c652b807101820f8458f80bb14320d5c1ac834306b60bcc14f8a71143629ac5108a7f049a29bc8fd8617028636e253fcdaf1bea050ca58824c94372c7c1ac8a5706b6286c545850d153929c653f80c1163e0d6452b807107c228641ad8dc114e237140888d5b08062d4463c850d190529fe58f835914ae0d6c0f38a1694e3372c2cc8dc094d734a42cc8d0094af01c406083e114d6295c5388a7f1be1288695993f928c23fcc2178433144129fe70181111ace100c53f4a71822229c40f18a5714d6371c6b380311c0615dc201916694e301c406083e114d637c252bc07101820f845358a19149b38342cc8df09033003c051424d94ae28342868a4c844320642c8875e80e31344a5e8b1f06b60d5c2668359142e5304a57822100e229ac50c8b0e8443295c5fe8a4e80e304340608b1f06b613341fd8a6b14320d5c1ac834305e601c402c80bb0442398c20b8e5323c62a32110ca71049a080c1108a8880e301c4266800f083a36040528a1680e3133420b8d7d1ca601c450b4a8d951a093472c4a8d8b323972126cbc516a908a654681f704520932110c24304422a32538cb1d161a29c46004b0d8a1a142c5fd4a89962e2a24285850716192c5e5e38bcf0a122c5a5fec7410e6e301a587c25b1c192a3e9fc8315211d2a360fb926304a52a265478b0e94e314245fe4a6f951a2a741e88a8494d72c7c1ab8a1f03ce0d0c1ad835909864f6417983bb0712) (ReplayFast.packedGroup 6 0xd7c078808b01f607a40a6814915622bfc5ad8b350972528c3dd414981b203ec0f481ad011603c41c6814d06be0d741a2831d29b2032c0a48abf16f62e6455682df0d3a12e436c8b770f761f04774837f0fa21d6c44081b71e8505261c6814d29b203641ae80cb08ce03ec0f481ad01e20d7c18e8381023e05245778c2f13c2277c06a85550f1e1e543ea814b02fe0c2426f86dd0845155616f85538f0203d20a4c0f1023e036407d81ad063a47ec3eb8791029112e616f92a0836f03d406b8b93095e1b3450f41b3871a05345b24139823e2a9a07dc08b01b2028c42c8657141d022e0e880a301f6195c0e8838d077603641a286c50116029c9b082f7057e0a8c6bc40fb871a053406c835d29b21cb45b280fa81e30e3407881d107760afc09c8657011e0a0209cc13901e207441c683bb05b20b040a680d906be0d741a2831d29b206cc37481b7199a069409d822d804a3e120dbc38d01e207441dd813905b203641a2831d29b21c9407d8c5312c506ce397854b0aa623f46298b33183630640dd80d7036504e61c680f103a20eec17d814d01b20d741a2831d29b2308c56f8b4902721cbc299854b0aa6312462181bb0ce104e606c831d071a03c40e883bb05b20beca6c834518460d7c62b869d029a0d7415587bb109a262c17b8bb7057e0b0434386e90dce53ac62880fb0c7e1c9443881a9034a3134045813b014e175c00c807881f71b9c3748ccd0aaa53a2078c0d906be0d741a2831d071a536409c80fb036e308c5c38b4918ae0a5c16f81af01aa4a843dd87c10eb603c402c84b90d0e1ba43738aad181e0adc628919d29d60afc1168ef5156745540504aad81b2195c42cc2610cd112e6a27872d181e194462882b78d7e0ada0dbc0fb071a03641af835d068a0c74a6c81b70baa178425c80d516f22db41028b8489730bec2ef85e10baa3bd40f481ad071a12e45d68b33184a306c60b8c1d05d2142c02d869901f21df43bf884d10b221c431f872d0da62d5438044b9956612e416f8aad187d2ace16f8bb1155b3bc47f244b985be016c07c877f040a3ba49508c4e836f17542f085cd1766312c60f40fb82720e340a680d9068a2b7c07d85cd15b903ee06c8345071a053409c8adf05f63bd40f48ad929b22b3455e835d155a0d7c570869d0a1606dc569831d097214dc56b84af01f512e606c8345071a0534a6c8acd157a04e456f835d155a0d7c570869d05f63bd40f48ad90a1606dc569831d156612bca6d84b895672b4c5708ad9159a03ee56a80fb0bc22b1207dc69d05ba0aac3e085d5103a2b6c1e880fa897312bc2ea85e115ae2b6c56283e724723bcc24c41b78972131456b8ad501b647e209cc38d029a03641af834529b204e40d681e9036e23f6570874115b106de18e82ed036603540db41b385da2acc6128741183504e61c6814d02721cb4a2781b2856f087406041b3941e028a0a6c1e31d3d04e606c8345071a536409c82e105da2b3209cc6e70dd21a1c06c835f06ba0d1418e838d29b204e40f483bb057e0bdca7581b3029a314c566414d829a06de6298b78829b06bc06a8ab3029906ce5998aad168a2bec58582170d2e0a5c35d86cd10fe08140608b431652189c938413981b20d7c1ae8345063a0e34a6c813903662ab457d81b711f906ce5618abd03660ada561c1bb158504e606c834506ba2d045c18ad9035e04e2561c7411712309406a8ab38d2e3c9247ec6cb01b20d7c1ae8345071a5364a6e82b7027303641a2838d29b223f206cc38d29b20ee41da8f0b1e7606b40f481e303a20b647c08fa10dbe036409c94dd056e23f660d94e315b10adea7280d529c20536612869129be1b3209ccc2318922d2462b850b06724a843e08791029903667d086e9071a536478a8f3b0772078c0e88f81076a0b640f48f0b01b204e45678ccc82731ba436f86d3035a14cc39281390cd2184c313862b0a5a0adc58a8b5f040a2cf215bc8fd056e2e5c50f8aed154f0354a1048fd865a0c9c61c42b79bc62acc2b8811f17362dfc5cf86a127b6478438040d991fa0e3478a94d9076a0afc7d086870dd21b9ca7586df0da63cec1dc81e303a23e0416c81e91e162bc466694e70a663e0409c81ad0a5a2df42a8844b0cd20a0431385ed07f60adc5538b051b9e036455f8741158503666f1811f284238bc70b8ab301b24c8a582c32d064e2b42559cde30ae238b2553caa71566081455542b785321afc15b8b2d160a0e0406a8c451dca21fc36691a90d262cda622c217043a2c1a5d4c0d524752cb635f8b2d15fe2cd410e80c110fe46a215bc2b70f862ea45bd8b93175f0c9c3384ba99df22e0215bc2b7042e0874a708ba896fb10e45b2c027003a031a578c6e9159f195c32a8efb1f3523f61c68f1529b20ed415f8fa10d0e1ba437394eb0dbe3cec1dc81d11f020b640f48f0b188a2b3c32b86551df623f421c4acf871a53647858f151e760ee40d681e903c607441da82d91f020afc7d086870dd21b9ca758c450dbe333429986690c5623f421c855108960a045678b6529da2bc43388c9a959f2df45678baea9db2d9462948fd91fa27cc4fa8971065a314aa75c651233a17141e4844329d310e4a73c62b0cd12d96193832916c93c0678086cca9cb1d0457054e381aa53868d494df9dfe03d2a6ecb79170e2bec5c4833918a5536e06d8ad6a7ab))))) (q (q (q (ReplayFast.packedGroup 6 0x267256ec3c715ba362256dcadb13b52b7e46581df13c52b761e383c91cde10047354adb93fa1d044fc4ad994021cf44fc4ad792da1cfc4bc4ad594021ce44fe4ad380b62392568c03107a92b3e17b8a6a956310cc5584acd89ca517a111c2230b890d561aa825294570bdc5154ac5a22e264a559c43515652b0e45988c1040a22b2560ce8d24e92afe478897b065a2682106c44b1f65044e303826104a608347eb8113055a484255ec2c11e7d2aee02693ce957310ec2409202891b13bc1e3848d08f63eea55ac60706220984a2d8252956700a41294aad82a22ab2558c027026e0d4409e4aad830a33a2555c31104c246ea042c04502e202148748fb6955300bc2018f4a954f3c7486b4a8784f2183412a824f061a098a3aac40d20b5086e7a38f9f0ae21be49c9904a8433086c10c8754943f1b7c7f349e18a4a419a4efc2f71de923f61ad82ef2169220e4af874312b9206e3a1873d17b51e061768f0d0ce51c5e27d844b285d037606e83990a960694773910f0b051a861c58389013119ce34a86cc8cd703541bd8ee48a0f0ba4972430b88b61c5c40d847080e30bec185807114d6304a038c507061601c457482fb13c22f0c1748c8d0baa17346428c8707720eec942834506ae0e2c5a98c4118562e4414c93db056e1eea283c9e117f22f0c64685d504063212185c07115d20bec0d68a8703ba07444ef8507063a23f418e8b9101aa2d4c14c832706560e0408f8c2b17f2220c5e190b505d2304c07a82150efa1f4406086730615141e4ef8507253e30aa283c07115d206b454381dd16a607445c889df0f02035417d829705be03d43be877f1dd20aac7f2866b190a141c350478181aa0d6c1a48c2b18820b7c07a877d0efe1f44774878093bf01c45748a8703a22e4406a81e9190207745a981ad05f6323c28586a31856277c50f834318822a961c080d9823e036250fc2fb150e07745a98c8f13be01c457481ad03a22e4406a81e91902142c9cd8d491a8e32342f08bc305d2141c43949df863a0cb447ecc41070e0ed2351c2df0d3a0ce47924507876a42d41ba8c13042a3b92038c9df0a0e30ac08080708a0f23f44f08bc305ba133c64082fb09920edc25e8c7b063a31f435182ab0f822074955846f16a6141c1b08c8e91fb27845e182dd099e32041c4838b070e304c5c88c41042a132425e88fd18f631f495686c1268927862f08c8c93bf078c543496381ae11ca47ec0d501b62ba425e8c7c91070d94a42487180663fd23c0c2ab0cda0c22350c5dd178519562908f048c570e241af83b28aa3081c615452b89de14b2211c4191ed503e60f483b881b321c494d408b871a036407d83b101e21ba4045944f01f210dc0a6835d068a53648f2940b018d06ce1f38d8c82931b0415c8829093103c655680d901f6022c1d880f1014203e61c686c50546118432a925c81e303ec362838d01b20ec4151900b01f20524a6c834506ba0d7c078808b036607a40a68423110614ac2f085df23aa154431593610cd114ae18e81ad0a5601643c0811f0d42142c8fd88718fb21f5a350caf7195e0b7c350887091070a8c31385d90bae19a49b091d490e321c49528af690e3047c28594068f030c740d6852b00b22e7c7758ac08c9f1d6c079452b85c23be2211c38d29b20c741a2835f0762108c36282a3201610742a884250c5619a49b0863f0ca23eb403c85e10bb23fb429586d30c9e1e045c047d98f22052a3c0c3090faa220c3a08ad118661b7617692e48c9f303461c8c3516fe30c49be821d0fb23cca2a8c5510caa3e6a2a8c38d0d8a0a8c666872d0dce15542a884388a571b1439793c70d19108e36282a30cfa1cbc396865526c24ac425341b7823e508207cc149071a536406c831d068a0d741af80f1011603ec0d983b103d2053436e80f90cfa1cbc0db852b1576108c3a08ab88a570b7c15186c50cae1954230868f0ca206b414c8423014201649b084a701a63c045b18b3116060adc3be8d3c894f3fb420e91d488c3440c04d44238cce195c35485d50bbe14ac7a8844107c248f400b8ab2836f1a3c32b86510c7e2be45558b3f164e2ce436c821d0d7e06dc5d4842310ae2cf479985d5166d06de17686cf167903e61c694d901b20c741ae80f101161b7432b86510c7e05342308ec50da603e457c8aab164e2ce40db82ed05d22cf42f08b08836f1afc10e8ba910ae16cc799866f166e108c2ea8b3c81f33b143698651011603c41c6814d01b20d7c1ae831d036e03e45808ab505be108c5b185d50bc22d741028b1088470e048a486cc81f303641ae835f036e3b14369864f0cae03ec1d881ad011603c41c6814d068a0c7436282a304aa22349eb80210036028416b805901a635e42f084a705be03e43be87870fa2222c18386cd06fe108a253c6bf05322aec5548aa515724df41bf821d05c24d42211cb310baa1784211446181b20d1404580fb0dba195432b81e90d8a0a8c3928559094e11849c844a7811603ec0f486dd0caa1564392864f0cae0e34a6c80d9068a0d741af81b307621b14151852b0f023d44220860f0d1a129c3c7d3d705ad1e063158f508dbb0e3439686e7199a536406c835d011603ec0d983b10d8a0a8c334862b0872154422580a12016155666b92e288472cbc1028b06836f1a8434e869716c217545b54149871a536406c831d06ba) (ReplayFast.packedGroup 6 0x19661d583c71a6e0e9471f8ad516922df42ea8b02873b0acc14488950c26196456a8b4916fa177c2e685d5073a1f0e3bc8a070e7e278a3bcc7450e7227921cec77903a60e723bcc8cb0e7223321cec39d07560b8c11883c7003a008c3bc88cb140e26cc4fa891703ca1af410b88e500f2016c06a8cc521751de61ce82e304620f1c00e80230e7223344da89f713de24640f286bf042e1a642c288e700f2167402d80d5109233143bc4659856622541cd8231086a10cc21383cd078e00741e58023004e19643198ae113fa231c2d285db0e8a3b644d789db1312077c0e981e511fe04dc48988e100f2047c02d8d6e8cb30acc1d2889504620f1c1e486670cb2177c2ea94c50f861d144d98b4504c252ea3e1c8950566199c14387c312be278c2bf92988f870acc44a86670cb217542e6839d074a0a1c30987c312aa27544e9944f0d321614375859d13064a9c42347c3912a0acc33386590baa53142ef83a504620f1c00e802316f601dc3e14b7b84620f1c00e802303ca01e43e1c2610bc919661d583a5050e0e6c1e683c911061964a27929915e21b4c3758533042e2de43e18b370e862d742a388c9131624544e681df01b606dc48047c39406232c4c689e303be074c0f28903122e1f0c4724b798e8a1d1c5014b61966e280c3a389e296931cf45b0894c93030d949d0489585660f1c4c0889516922ddc3858d3f075634da5bbcd41075634e25a4c231168922561e388950e16350411c8cc893030acc11883c71302179472783ab1c7e2d1600e80231db926061d2891f878e374244acd3f0472331a2f2ce4f0472360a159c613078e10b45a48b450566225436186a5130e179426084af098a23ac3858fa916d61b7c56b8e3d1302247c4944981878e10b42f085d329aa26047348de70e3e28022f2c5e5130f1b0c14f870b05e9179636189870d4a0f1c5bb85e10bca174c5bc8b7b1f521b7c50089af13e21cfc1f389db096a272a5bdcd3f074a35125bcd42d0e15261e1e383c91a961c2c5bc4981863a0c7c5bc897d130e0f9c4c04b77803a009c48f892915b3133c066491f8e7e24bc8d08934912b0acc5a28b49079a0f2444a891f234219641cb85e7232e14cc4fc82e70e8e276c74985471226272c06d8ebd097e26fa48fc89505662d145a48613079a0f2448f82a30cce18a47418ad9126227ac4a489f30bc626c45bb870b040e52144ba4b77878e0f243648d4d07ce273256cc2e70e7a27bc4fb86930b0a481a48fc435084e18dc5b089f8912b0acc5a2862515b22d1431685a5086a0f3401483cb1db2094a159cb451692225421a8427079624845bb891f05661b148d086df0c6e20dc79642b3933e184c4d1899d0e7618942f185d1132e26644c8899b0d2616142ce88471092213444086930d9a0acc176923711ae0f9c25b899496ef2254a558b4496ab0f9c4ca4b45969222543098b77168a2d5457086670bb2178c2e88aed15e22dec4cf8b63133226845ad92990d3216143a089090a6616744cb88470a8e3b444ca83e701b612625bdcb7716aa2d145bd8b6116fb281439c8a0296f72ddc44a8b5515c2176415183c70d8a2c0c6ef83a51ba12de61e383c91ca20e947324b779692225430983cd079224844998af916161d1432c892f125224b433385df0baa2f9c94c89231256241c29985470d321614493859d07ce036c4238ed109312d2644a8b49124210d4014824f04aa2c9c5bb8629125d2dde5858e87125e2db633390f096d71b0c21a8427079a10b43728fe1212d2d2621a83cd005210b49d78255164e2d2436185e10bba2d5484686e5212d2d26593843500520954127889516922d8c74390f10cce26725b1c99f13462f3c4ce4b49886a00a41278b4916c228144fc87390c52280a5b0c7430e7a281c3148a0096932c9c21a802904aa0f341e58e871dce3b6487885330cce2d24a4286af12e627e44df874713b646a4749854710fe244c4e58ed105692d7e1cc8ece96bb2cdc3a1873917ce28125adc9a1133e1cd43a089a317ce265a5aac435084e17842ee863296a72d0c72783ab1c7d2d0e1d283a71c69225621a8029112a0bdc5988895168609845a24b49886a109c21686670cbe172c3194b45886a109c31c85d929892d0e44a82f7086a00a4a5a83b516830d2459fc35f04a5247e21a84270bc2177431b4895912a24bc3148625123624ac94f8207123923ae3f78d4e912b24cc4978667112a24c439a8741126a24a41c6872d0e622f9c36986eb0a66151c483891f124e036c47582ef123a0ca48f791a891d70e3477a83b5035a078418e81b711d5225649789330c2610d421385cd0baa0bec496863b1256161434c859d10962254599831d06ba0d14475891f0db21c04285850d125213044924b3d925e0bdc4ce4b3983be232259bc7430e8a277259ac8e30e86235a599c43500522cc685a8b1507692cbe13083b4965b008c2168b29812e074404d4b27886a00a4130824e962b0e1c12a4b11857e3afa585c9330e7224d2584c9ed160f08144994b058d8a1b7c7d44b03886a109c38582610c752c0621a842d13be0bdc535866486e33c544ef81dd06e12bfe6ef82591ba12bee4d889b30e6a26d2441c883129d2be657b893295e32bc44fa4af792421d0c4984af193e61d0c4cd4aed932226c43a189b295d328044fc873d13392b864fe89f90e86)) (q (ReplayFast.packedGroup 6 0xef48d58e93063a1abc35888e911ea23b43de88cf11de160c29985471f1e23da477c8f903ca22a218fc07711e210cc1e683c70796008c216802716222cc448087470e7a23e448288ff0a3a1b148d08e930dbe0a8c47a809b026e23a43838fa91d0e1ac447788ed063e38ac70e87bd02ce233c45481e51c7d2cc603b88f116220acc1e683cb0d862cc447c873f11fe2414599c2a30e0e287a598c07711e22c4400e80270a3a133c0644b118866109c29689030a5e1d0c260890085a727e4500873513f901de1698b1100ee0acc1e383bd1cce27f2169c2d302ba01dc4638b1105a6007401381e3018e42f417782b0962b1cec4fc4b1185a601dc58884350052514458a8b2705a52c5621a80290bc92c461ab835d06be2c0e00e8027018e033c0f384c915b5225621a802916810b4e00e802707720b4c9428357068a22547fb83ba912b10d401494b285a710d401485a507720bbc17c84350052007401393b504a501de03b801d004e225453582f905de0b4c94280c685a701dc44a8a6b05de0be415982d307722dac4a48b0312961cd4938894c960700740138b10912b01dc011842d112a025c04d838b07760b0c15f82f716052c461b080c696070a8c00e80231af2029a569c34504a9225603b82d307722d8c942835706be028c58142d380ee0bec535843500522c541dd407785a6177c2f08895003a008c03b81e300f1225644a82b305a60bec5998345086a00a42ea85e106ae09543348ad304f602844564ad3856619a413d8ad2912b0acc16985df0bc20f1c00e802316d6246c49e88af03c6234c03c805b1ac10b4e15982a3166222541698b6b162207a44574b6b878e5102588c3af07620acc1e6801d0796009c4a489430e761d044a6894b0d8a1b7c6aa87070e221abc067489596620acc1e38b11165a22541c494411292250c39d8b6b0cae25325b5c73b0e822534767894a96232cc415983c716222dac97a8657288222bc4a4894d03d21cec4a14b6b96622d8e21a92da96632cc45a4c2b304c52cc61ab835d164d2cbe32b8254964f00740138f189607007401388c911961cd44668add818e212e17c8ef48bd3152c77345db803a009c06384c3019d1696535824e86df10d4014824f04a629ac32b834905f623aa169c4350052514a159c36f0796176c151866710960acc2d285e907120a041308add05a62cbca6245e9964e0aca2d2c2b3109617a42ed82a306de0f341e58b03068a0e1ca6285a51db223ac44a83bb05862cbe1898f2c96070acc56ec4350052247e130825291d723ac48f89e50e6a278a48fc73b0e82281a475ca03140a1cdc4ee4895804610b40f48c008bcb0d0c1294139921e23e44c1813911b90ace1b7843500520acc1778b3085670dbc588884b0bb6199c1518435005223ac31382b30bca10d421983cb059e0e341c386ef1e591796140824e856723ac2d285db0c4e0acc1b78b110772212c2f482a3123e10d41e683c700520f2c5968389216a0b041618253112a3b642f282591296252439a894c91d7176c1b78b11056608c421a83b9054600a400e802311d62cb412a8387076a0b0c6bc8ad38142285e4598205118123ae2ed866706de2c4415983b90546247c1e38389216a0a0416082c30472358444ac01d00460274766484b8bb60dbc15986290c4a4a7c42445e98bb60a8c21a80290d8617a4314870b16d6094a2f4c5db0d860a8c2f486cf1f5117a62ed836f0baa10d4213863b04c22b4a2edc613078e23ac21a84270bd218cc2d2884b06de0bec2ed86c30c720acc1188433079a3ea4569835706ba0d143778ef5168a22544d791e715ba2d940f184c9142d22561ab84cf11292b4e17d843508663c2c89883b4912b0bec21a843306ba0d143778ef5035a07a40ea88cb1166229c4548ad31155212e21a84270bd218cc2d2863906de0f2c44a8b4910963cb41678b2e90972b6c58183b90562079c4254b498c260f1c4754b03886a109c31c834506ba0d5c56d84330dde0e341dd81ad03ce07544fe897311c223fc4898ad381aa1a8a44ac435084e18e41b7801d004e0be4177884b06ba031a425cadb003a009c79e80c68bd317a41b7929f0566251c10089728bd30dbc21a802906be17a417d8b308bd30dbc1af8b11056608c431683cd085a0f242f4884b0b8a456c1c494d912e608144f4484b856608c4316917d06de0d7c21a8427079a00742168027071a1b7ca6c83b505760be47f0906701991676484860b13290dbe2ce826106de0acc49d899d086a00a4129884b040626622cec59d078e0dbc57f893a90970f341e585d50c4a16944cf89a11db22fea2cecad316060bd45a4836f1342267c3a089970d220acc17586bb112a26645b18ae10c26091c32983970cae25ec4cd873116b60a6410b85850a8e24242ce89950702212c06d87c696930dbc5818ad305ea2d8c5708435005209545b68e868ca70f341e486531d052c0e1b794aa95a70dbc4b2836f056622541028998912b0dbc313899c90934fac100820312dd19664c886590bb62b82423c65915c2176c4d746598bae1754576436f878e0dbc6e8439d95a626ca1b7c89507360acc11883cd078e00741e58023074a0eac144839d1c7e2ddc32c88470b4a3b6411c8d7706de2b844fe85db0e8a01e426789da86df007401185d70c4e01e41b580bd06dd211e1e38d371605) (ReplayFast.packedGroup 6 0x1b1436f840505463ea435781238d62033a090c121063e07fc091816105e9048e0ff812302420c7c03b82b3086a00a410487430e7a088457088ff16f6281a110c52106ce0d52104c1ff0246048418f82b30442082429083558d623bf41f44221886a00a44764209878e048c5b0831f1192077c5a941ff8246048418f807705660f341e383cb0412163c11081ff15c22d846fa851f0d720dac501897516fa185c76c8949077e2de41028af9086a00a41aa436b844208242c781ff063e04840918b610a3e1ae403b82b3079a0f2c3a1873d12ee281c76c859d15be0daa1aac35504a916761038263129507fe110812302420c7c29081ff0a4f276c202c74713f107fe0918221063e048429083e90d8a082415983cd07960a8c38381ff0e8e25d41038263129107fe1f4896d13ba07fc102892883ff46844aa82a30d8a1b7c7d4868f056617444ea821d0ba2275416d81ff0d990fa61f489e50e7a27721f4c7470e7e2812110c12302420c7c15982210a420fa42028a1f0a4e1784494873f1269149e1598405143e0c7c0908521024611b6500873f13b510163618121063e0f341e383cb02be464438343e984421a9418f81210a4208242c7812305660fa4345871306d221221f4c6c3079a0f2c3838a1f040a2b5a110c209044225dc5b68b0684430824091874504420fa4202820512d9101615983c71bea082430b831f040a24e41df88b287d308144b9422184121a6409187450242140c18f822112e6276c25a851f139626fc22d846d103e1d748d184cf11c10886104869902461d140908503063e0acc1e38df50de6178448e8929052e147c25a8925124e1b0422d822108d908260918121063e01dc159801d004e0fa41048405166227b43a289d30a3e2b62202cae115f217644f6874313d50fa61e683c70a420fa49a489d30e8e27aa1f4c3cd07961b0c59889d30e7e27a459989ee8413048c18f82b3041227b43a289e913a623041df88488413048418f8077056610cc21383cd078e16b459886b315c2149c10489750402252446483bf83be2dda104c2b302462cc418f874312ee2b7c100894a8247048403b82b30866109c1e683c70246163c2d68b310d5a1ad43598659133e268457089650a4e1cd43a08df50bb2171c8d489a31242266c43f88870402085c4b5884d0ffe16dc9f484048247048418f807705660f341e58999125a0a8c10489a10a42265c09189210ba217844cd899f0e76268c36291a10e0e253c1df821d12ca46a40ffc87f109a3ccc31f8668824701dc4cc820913420acc1e38df5063e07fc1b48123109107fe03b831f024208244d08521132e07fc1dfc07705661ac417a8713133e1b7c1b1c73b1345082615983c7125a37d4090831f00ee0f2434c86fb0de6185c49d8209133e1aec39a87411346265c28f899306c6248493882eb129e08540b08d430b2208144b280bd11ae1b3443f88810182394c2ce436382420c7c159843500522d240af835116ee09545bc8355872e195c8c1420980ee24b4090831f04121784490420982c20bd40ffc20512c9048e1b383631342185c49d4121863e1ef421a807702420d544d04121878e0acc733807702422cc44cc8123124208141018970824717844ce4121878e0acc4a38e670de201dc45283bf0792267c57087351bea268c37c8af70ba2178c2ec899b132226641f383e90c2e18544ca893b0c160d8c1a88ab1121225944bd8e31041207fc0908123208d2bde03b899f0e82265c39a89a305660f1c3788ae11bea2bdc58889990cb2171c4b5899a9623185c102897192760d8c4b2496b87f601dc15983c707960f242d783e70bda2654a508f26925b01dc4ce48ed86c652ba3dec31f078e0acc4768e670f7a0d8c49683c70566395415983c70e862cdc1d58b391c8124b615989470e8a2cc449689db13d225cc25a89cb040a24bc26585d3135e0f9c4f84947878e0f2473686f91cd524b61598b310e8a0f1c1e48df50df239ac2f089470b9a177c4b58205125224b449183e7096a249a4b5c96d12e2259c1f384b512d5251e1e483c71cd6274c2e685df13ce26ac1f384b513911ef63a282b317022c442f08b31128e27a430b87bc96230acc5988b11125e251c10189e896230acc59883c71bea1be45c28b110c2e21244954b85878e008c48d8943099e354c2ef88d31b12016c49e4b8380b6361a5c0c7430de201dc21a802915c22dec5be48ed886a23b418f835585660ef41b4802906a923b6476831f14061cf4503807715c210d40148adf16f72dec1274b7f879a0f1c100820312ee27b435a85ac96f710d4014944f0dd6094a5bcc023085a025404b865717cd2dde21a802916ed2b7e03b8ae1056610d40148adf11962dde13180a30cd20d4484e4adf96f22b7a47fcb7913c60d8c5a188ff03be232a5a1c3ab074e373a47fc3c7168638fa476c31f11da23fc5bb836305e92dde5b6897705662c24598c3cd078e2cc25b6c5e113f92dae2ea89fc91ff0c7c15983cd078e2c4447f8b318d4e16b2588c435005252bc17a48ff91da27b44a588ef840e25da476c31f056610d401483bd0d4a1c44372836904a51ef61e38df4863f01dc15988f1063e1ef448088ed0e8a1cfc48189050d4a46aa476c7bd120223e4474c4cf004e0074467c4c101911ef618f807711e20acc17387430e8e1cf448188f9120a))) (q (q (ReplayFast.packedGroup 6 0x194434d845b05320fa693489ac863f069c32883e907a2255c49589e711be272418f898487d3254c49289bd11b626dc4bf831f850e1afc02d80d7063d088626585e1044226ba1d6c9b513de0f444e243798e8a0f243e1840512aa182c4e385e1080a24a41718215050e17342ea85df13aa274c4d483bf07ce132491b88dd10ae1eb495141b181b203743a281b1080a255448785e112520a1c20287c3079a0f2c2e685df13aa26a435f83bf09921aa446e8ed901aa016c4c1831f853243ca0d8c0d903620c7a19ac20312490c7e06e83cd07962b544ad8913098212d41bc89bf13961b0418f89e90bba1a9c49784cf1db20b8c10a828711c226240da8299064619ac3f1431f80ee0f440edc4cb135d06c606c80dd00ee00a400e8023004e132c0d888f30baa52fc1e884c111e906c606c80dd0996008c216809b03620c7c2f081da863f028c45c41db898201dc0ed88bb07a2175446041db8996076a16dc5d5098225141e8893e83b7007401183e9014906e648883d1121506c60ef88b103be22ac06c80dd0996076c0ef81ad1172229c06a85e1115a016c10a82871dc106064d685d1124503763a1839b004610b44808ae116c207fc06e818113161baca27809b1672028c464418181ba0e6c3a186d9064606c459a818105b602f44ba4181866a2d8414c8303073607fc0dc891506f62b8418f92990a8e273406d83ad12920c1c3ea877b03020eac42c8dce875b10d4014825704a50c7e5b081db085a0c7a19acb6103b607fc1cd8ae1085a195c18fc069119106c619186d905320e6c3a18b6103fe06e406e891506f62b8417281b501aa06c43bd81c98302194432b8af1043a220a0c0c213079a0f242e28af1043a220c1cb92990a660a0404181810f2e0c1a0dccae1079a0f2435f86c115e2273432885c50a8e0b2c39841b18e86037448a832306f61f5476940dd83fe2d841cd8ae107322d742a5919d0cae2bc444183990a961d0c2f4898b16ba195c73f83c90c16467474089cd039203743a1821d06460a6447182e501ae185a06cc7450e860e6c00e8027027e0cd434c8ae116c207fc17980d9018e238c064831f05ca06e44c5829906ee06c448a839916ba12ac2a5919d0cae27345788e811106035c10e8ee2836303548fd85530fa9036609f87450d322d840ff82f307362b8419a8743039e24540d880d906f6030c25889750c2a273414b82db2542262c36080db0f763ba43758ee71dca1e4c3f2944f0a6606041d68267110503660d88335027e007401380cf13820c7c286898b06ee036234cc6990992133c26883bf13511a6609f83cd003a0f2c01390bd0192130426284af0f86101446e8f45138e3b642e682e5037224a436080d71306275410b80f505320ddc74c46178ef61f5476a4615866a04fc00e802712ea031c16d92a10f761f448fd8915039f0e640e7949e88db0e6474543e9899e01e21dfc077080a26e42ea82b387a2274a110c0770bba17840d3c9e907a226fa091c7c31346268439b8996824311b44ce40778c2a0acc21a802900ee0d3c0908221077904860918121027e10cc213801d004e121406484cf0a5101de1df81a700ee048c56a85e1161617342ef83c7003a008c1e48a07136627d439f89e3099e12d403c839d1b0e273a1dfc1a700ee0efc3bc4077834e01dc4d189a10e6e0efc4cb41a78246048409f8077056610cc21383cd078e0f2c01383c9034e0fa44d086150d563b6409d897b077e265c296850b128e38c44ce811f0bbe173448489911336182c5aa46158246048409f859d803a009c28fc0cf0992031a0d3c123024204fc159801d0d4a1b7c58281a70e210fa60918121027e0acc2198427078e0074011802707920efc29684050bc217342ef851f00f2032425783e911ca273c4d98933170627d228fc121027e10cc213852d02460acc1e383c9099212f41f489cf138626cc4f189f507ce1424735440593fa1d144ed43e98e8a251c4e389a907ce27521dfc123024204fc474436387d220ca091c121027e01dc21a802902462b841b1899f13421cd43a089a3132e0bcc1df86eb1d0e513c127834b0bb50efe090813f00ee0d8c09189a1133e1d044cb873513460bcc15983c715c237d437c86f30df610d401483bf12122cbc5ad43bf92f604fc2198427078e047c1848e310fae14bc3c8814b035e0dae26188d686c7048409f812316c2176c090813f02462d840ff82f300ee2b84159927103fe2c8c18fc3cd07963a1c1578ed885e710cc013813b0bd204da0ffcb7d0e861cf45034123824607fc159834f024201dc179820984120ef2179c29f0d622c14013813f086a00a400e82f313461cec4cb851d0192088482241e583ca22da179c29f0d622c14013813f003a0fa428e80c905e60c7a0ffc121027e007401380cf090a07fa1aac6c50dbe0a8c7d441ff824204fc00e8027019e1abc03b82b30e22176c36f83e906c6265a091c121027e01dc00e8027133e07fc091851d019e048403b899f03fe1474159834f027e0074013835501910d3e35886e5069e1c4a1aac2f30d620c7e1588209886a00a41104123824201dc4cf81ff027e0acc21a8029077a048c5f586e50442176a091c2b3077a048421a802902461b94104822186ca094a104c13f003a009c06741238566048409f801d004e048c38841ff827e007401383e913ba) (ReplayFast.packedGroup 6 0x7361c382ef0685040e06080d9086a00a44cf8a05071a040c17794d90bca0ed2081c97501b2267c081833903b1040e06c899f12ea0b7408181cd0972238a0ecc90103ba23220e6cadb13ba03644cf80c1140a0e340d682f9039a07641da89151202142c11e8aa5131508f621a80290479040e06c899f0182281416e8adb071a10d401487bb0fa2040c47182f9039a07641da8915120247ec4c5823d8dd60d14091d44f049d040e0608a050792040c06a80d7122a182c4e6410381b2267c4ba81ad1192077435189008183036438d810311d60b4c0918735133e08f406082dd83d22322060c0c1070e007401383b907760d1c7fb40c18e6a25d436a86bd086a10cc014802713160e0c1dc8ab306ba240409d80c112620bdc535825481832af4194869d05ba10144ae821501820eec1c5891506121efc3ea40c1852e0af417c88e325421eec06083bf1dc9101616e8329052e0e243298a6b13e60be410b88e325421eec3e88ee506120efe06b8915139a15240d2423d820603640918735133e1c6c475843500520bbc11e8a6b04aa0d661778387276d08f61778735035a07540f381e1122a238c48080d5047a262c1c3834386860ed211ec6d5065a0c2408f81b70fae14f43c889cd0296143425589c08247040c38d88eb01b2007401389a1047a0efc266812303c20322091c1030e3623ac06c89a1024610141ac8f3c880b040c38d80d91342048c17788eb077e08f42198427085a14bc2c184b31e3615821dfc23d138603644d0812305de040c38d82d3054623ac03b8afb07a227b435a831f234e2d5c1cec01d004e032211ec71b02060b4c15180d91342048c35b831f11d60bbc11e83ba863f10d421982cf070e29fa171c38b281108f60f488ca8247040c50180d913421c6c169897705c21a5c09185d113ea17644f692e510fe22044268ee90c8a257ca22831d0555048e49989771612048c4e18103140625dc34b82e1052e1c6c16988eb0b8e175c4fa8afb042e1af426184ab0d9a23944e7887f01ae0f9c4268ee50e4216da091c977047a24cc0918b08847b040c38d82d300ee17642f189ed07a22bea109c1e90775048e0818a030d2e295c4408ee905c21c6c16982011296189c155831d04c5040e38d8123047a0b8c08184c1053e084a081c23d05c613044df807712e612d426584cf139626bc47081a705be17742e4892f13e2016c1f3810285c727f439b89da847b177c2ea823d13da1c6c03b8433003a008c21683c913660f444e182e30b9a178426484af13c627d44998079073a273c2ab853507ce363a11ec5d50546048c38d8737047a274c2608213099e130400e8027019908f62ef87370e361af4219801d004610b41e4823d050e0b8c4dc84c9095e23742f089c70aae1734494807901ae275402d82e907ce085c91c8ccb1b1e215c39187ce85c70a8c091871b0982084c2608969040a17844924287935213044d2423d8e6e0a8c091871b00ee119c1e889a90bc2248c1098221840a259a109c6c3086a10cc00e8027099e1aac7d486ef070e469c06441238e36036403b8123098226744c985d5099626640ffc3d11321036603b839b01b21c6c39c812303fe2b5426584c10baa05264d980dd93860f444f640d981b2281c06e839b14060b9c0a489ed0d26084c8b081b08427036450380dd16c20e6c50182e7029227b41098aed0966273c34986bb17ce0e4c48b898d06f60a6406d87c515c2076c2f18af88427280c03b83d113864b9443f888b109a3b440d88be7122e0e4c4c682130956273a109c6bb01b648ec0dec3cd0792084c2e28af1043a0f9c44184990a664a620d8cae10c7e195c328888315e20874799414984420e6c06e80d9140e2b842e38af116c2280c17381b1037a2be40ed8aed072e195ca27873117ce1bac2998547122e26344e7837b05320f9c06d814884430e6c06e80d9140e2b842e38af114060b9c0d881bd15f2076c576807711060a1c171894b063e08f41df863f04410efe3d6888b0f5221342d9866f0d990c7e1e4831e85c70a1c17383c905c608f418fc40307fe395a171c2e70f521eb43e8888b0d9a0f341e5866d0d1e3a3c76c898c8443189c33441db95c2085c10a8af10ca6220a0dec5d915c106c606e839b0bae2b8206ec0d916d6036403b89ed01ba06c420240dd81b227b403b80dd13c606c626589b307a213044e140dd81b2281c2e689f513da01dc1e683cb0bc2177c49989b307a2270c26486a911ca3b640de898d042e1afc1bb829909922394172805b095e273c06b8e991b0103663a280d901ba06c447c84050baa274c2f089290bbe26a41df8205018a25b20d8c1b101b2037403b84c10442076c2658653075a12d41cb8657289e2f9c39886d30dd614cc26785e1063e06e41bd8379124a26f446d89b705c625fa1bcc3d11256279c46f89c9130a0b8e171821701ae0f9c14c8148863f248c4d289ab11b2269c4be89ad05c6085c34d80d70d82116c14c83772419076e1108077034e076a110c39b079a0f2c2ee86a70b92133c2ea8ad5137e24bc47089f1096a3b6417186bf042e272c4c4845b01ae0a641bb82b91052125c1f388468363036406e807703620de42608221063e2b5426585d507590c7e03b8435085a12d42f48be708da1b4c26784cb063e17242ea865e863f18fc18f89af124626944d589a712fa)) (q (ReplayFast.packedGroup 6 0x12e20ffc0c100e224d45028691017a040c10a81ff05f20eec17586bb07160e1c48c898f096e274452b80db2476222a0ffc01d004601e405388cc83cf0a8c05e810305de1ad40f341cf854602f408180c100ee073c1d689ef126a076c10289790d6e079e18f83ba83cb130c47341db93de24d4177820512f1073e00e8023017a040c77a82f900f2029c77a82ef158506f6424892b123a081c48d41b1918222e41e888ba80e301c408180bd05f6030477a8a0082730acc4dc4071817a040c060801d004e06c40de82a7039201c4268813883930bec77a41bd817a0bec0de85df039106c605e82fb07f606c40de81c98baa0a8c36180bd0206030403b843508660eb44bc86a906b229fa0dec0bd02063bd20d8c0bd05f6040c2ea80c10bc206c41028ef513dd06c677a893481a7085410b8958817b036405e896503ca034a09cc4c50199034e06c80bd12ca1a7414b80c113460f2c1e48ae1133e1d04170899701a63b9c4bd83290272265430584a9096e242416688d70e624674155865715e21eec15b88828273036406089a3017a259434e8ae1133e0b843a0899701a63b9c4bd83290db206c409c8b5b039e195c08e888306fe2a347a14139836203644cf81030182268c05e89650d3a2b841708741132e034c773897b065204e457680771212130c4c983d11332171c57883e710ee06ce41086cc8363036408180c1134602f44b2869d133e0b843a0899701a63b9c4bd8329027243044c984850b05052e0bb8da8827312cc2c189950a0612fc4c982ab08de20743e040d381b2267c3a08997017a2594170869d052e03044d185330a8e152c4ca890901b604e44bd832901a6235c0a58aed0366210c0d841b381b2267c1708759104506c625f8992829703644cf829705c204e44bd814b105222248d4414b81b2267c06d86bb15c203044d1849907ce266c90e8651037904e606d80d9133e1aec57080c113460f341e586eb1db20e4ca27863f0ca2220c5788385043a1f1c15c885310523ccc42189990d66264a069c0d90182268c4cf8741132e151c4ca854b1212036c29980bd12ca0b842618ebd132502f606080d913461b141e683cb053e04e44cf86910e82265c05e88f103623ea476c86d312f62afc0d9899501a614cc2a5890902960c2406d81af0faa235c41284c31086264a069c0d907960f3406089a303623b644bd8299020604e44cf86910e82265c05e8abf0d8a0a7c7d486d305e61aec5708077039224245ad8399039e068c32b8651034a235c4418af101a60bb41bf821d0f9e160c44b85030e02184c00741c987960f3406080d9134606c476c81030272267c3488741132e02f44788433084e05940a581af11ae130c297858283670f2c1e680c101b2268c0d88ed90272267c3488741132e02f447883c90c1612dc484814b035e235a0d8c0d9020604e44cf86910e82265c05e88f10182268c03b8433084e19f435b86b508da264c2978999121214341e88aed0966160c4ca8533241102f606c80c1134603144c980bd15da12cc4ca81b30cfa1ad423689991212036c06c899f15c203044d185e315f20bac3668ebd10fe14cc42681b10e5506ce4cf8aed0966265435d8ae1053e1b141e683cb1f523b64369897b053219642f185cf13322be4578858505d6394c93e40bd81b203144c980d9053e03044d186c500ee0f341e583d113321ad47d48ed912f606cc05e88d683672b842ec8af903b603644cf82eb0d760f1c90e890916b6199ca50413981b204e44ce80770baa177c06281ff133104e606c899d0bbe26441fd80d911e2040c03b8433084e007401185d505ba17844cc88d7124201e41e8805b132613044cb852d0a1606ec6bd41038182036421984270792040c09c89a30392265c4ce85cd13360b7446b81e711e207bc296850b0c1626542f085df168a24844c8805b0365079e06c8139020626742ea899900ee08f406281e683ff07fc4c9423d81b2040c09c823c85bb17544cc80770992264c1e884d1132108f64b281e583ca26720f3c99307a2177c4c841e58baa26642f082051241072606c8139039204e406c8103098207941ce4139820604e40f08027098200740f380c88273040c0608433079610b41e48139059a0b141c6838b070e0c7c1d789e5131e24642ae86ab095225e44e8832928cd04e608182fb076a00740138139047a0d74a6c851e847b040c2ea80c1086a00a412981cd047a25344bc820713dd04e608182fb076a10d4014813904a60d1c21a80290bca2c0a09cc10305f60ed41ae94d91605040e08187410182036409c89a3132e0b742bf8ee685bb040c3a080d90272265c16e81d3116d0b7606c813902061d044cb81ad029607260ef88b682970364484897b0db21d044cb88f1157e0c2408f87d50fae1e440a5850d13260dac1c08299018203644d18ae101aa07245f0413982061d040d680c1086600a400e8023004e0b4c09f82dd11d62b6c947838d011607440a68943121e04dc46e833b03b2260c14c86d9070247ec09c87d50a662f84666919d0cae275410e895485bb1d04169813f035a10cc01381d503d2079c09b88c71156233445382dd03b222d216ec0d5071a231c14c86d9065a0e0418481b70faa14cc5f08ccd233a195c461821d11610b4e16981e103d222a2169c029003a008c01388f903ba4a3a0ecc23d1d0d) (q (ReplayFast.packedGroup 6 0xf441908992850f0a8c0c0828706aa2d841bfc6ad16090d5615189d307a226e4190c2d301b10a1e1518b610e8e2c1435786ad018508861518354830326bc151822103020a1c190835589720362190c181044226444d4874713610a1e4c889a90e7e26d2110c181017a0a1c110838d029a26bc1518b050d5e1a9426d4221850e06044d489b5135e1cec4d885e10baa08841ad82f4844326ac1108922830306044d7428780e226ca0c0c181050e26c405e8071136606c419086290cd217b432889b50e7a26441af80f88643248c4d5820312790a1e4918563003a008c26785d5096a0a1c03c89ab134e1a7c22d8339132201c44d986c305460f341e586a50d1a1b944be83550c521c2c49e82890642373a1aac07113661b0c15183cd07961a9434686e512fa0a6436985d5135619a431f85cd07d10ce605e81e9014d06060c085e1136106062e880bd054601c44d981b1135606044c881e905ee0ee458083bb0cd20b3c38541818d2601c44d9823103020a8c173873d0d9a26d443f91a1160a21344a886b1043a259c79982070c7e24f4314866883631ab41bf40c38672270205ec8c701860d540d888bb118e0a8c05e86af160a2c7428f43558982101219cc9b107a227aa0d8c46700ee0ce4061858b099e0d540d8458b8672030c2c584b50b6e0d54233851f00ee23041d683d10e7a26c22dbc0c3017a0f2c1e486df1e4d0d5628f8a97118e02f435683548b170ce423388c70186101426b43398a3e030c26584b3099a0ce417282e711c50ce605e83390b161ab4460458b8a3e231c2c5873d0bae27aa2c5c8c7054602f458285d713dd152635686b112dd0ce646382a3017a0ce4464858b0a922c122c5c51f0e7a23322a9c3651e090ce6464869f0a3e231c06180bd0d9a22044448ee91e221d6c1038fe5063a0e9c198833911ee0aac4a04339918e02f419c89630a063c14469454b9e52176a236c3e71b150e0614f86b10d190df61be8377131d0dfe1e683c708d9030e0618381116e0dfc45f45278a4e26721c0c0bd0d4a0e0445f45498d6222ca28fc0c3116d0e0606188b7017a1cfc463835586aa23321bfc74711910dae0078dee865b265429a89a2838f0dfc49a40c38a92152c17783b5017a152c177832d119a15241c088bb0186147c0e388a908660f2c21683c9059a0e2c2d5940903da22ac254851d06d622f22a5c51f038e2c9a2a4c8950179147e05e84350052142e5a083b889e32c544ed44b98d4a2c120e3c1c7017a12de1b083b8877f0d8421a8433084e0f3421682cf070e0e2c7f0932e838f071c46342d38d5e2c120f0c3ff1b21071e0e381e1017a0d8409f8381086610b445d82d31156278406285250dca1b7c4598f05116a23342ae88af0a720c946f3438187020efc46380bd0dbe1b141e683cb05461a3435686b1142d0efe46688c7017a0f341e383bf0d5a11b631285ac877f119c1df88bf00ee23040d8846d116212dc32285cf118512de233840511920e0446080bd109a21fc1018297115e229c1af8c9488db0e0411880bd11fa2b0a202c0770baa132c0d843bf80ee1cec46488c70baa177c0d8438188ce22b446385d900ee178c0d8437f86fe14e4483437f8a6614d41ae892686f70f341e5829f28250dbe6f482591bb50dae29e8fda84470f341e4822286bb0f2c1e480e509510d6617682e5133d0c8e36c837706460c1a1a3c21f28910b4616082d081b3036403889a0818301c40608a06868714dc4e841d989e2076219dc60715550ce634a846e865b0e346aa40e786f6039a18fc6c514350bae20c921285730bb495442b3888a170a155c3690ca90a5e1768672847b071c6be4227844e162a10ac57b110901c6378807083cf09049b941e580a649020ecc689230d073e215913883434eec7f4410387863aba07dc147266502f64658071834201c407d8adb11d602f4081843500520ee41b7839304a5068605e807101f623ac1c68103003a009c94294d915b903ee0e784cd017a040c00e8027077203ec1ac93b481f7030408180bd034203ec4738ab3077205949428345156224140ff898e81f706840b281e5017a040c1dc81d9250a03ec1a28ab1114e22d40ff88a883b3040c05e81e503ce2d8a0d0c1e5017a040c0d081d905e60ee40f38347164507660e781e5017a040c060891907160eec17b82ef126a25e42eb820513dd068605e8103018201dc00e802703b224641c58abd077606840078ff9017a040c1dd82c30772079415184350866109c1e59285068e1bbc84041d983ca02f408181d903ce2c8a0f2c1e5042907fe0d7811f1b51073e0e781ff042b01c44fc41ff839e079605e80c114020e3408183b907760c7417c82ef11c225cc10a91a8839f01c405e8103018201dc15181cf05ee277c2e88a6b077628144fb896107160e1c18f86bb0d22087448c898f0bb20eb435b897905c248740f241cf80e202f408181cf03fe24c43488ef507720b6417c82ef063a234411e891c83ff212c0ff843500523bd41dc81e705de25d41008ad3129107fe00e802300f21a441758ef507720bbc0ff86cd11023ba4053831d097222ca0ffc2ef11aa080446980fb114d079e77a82bf086a00a4a2786570dd64bd412980fb16f1073e0e78071017a040c0608a05126a1a4417581e712f207fc4b08a6b07720be418e88e7047b1b3410ac8811dd2) (ReplayFast.packedGroup 6 0x1a409180bf00d210d401480c300de0bec2d2406f817e030c03486a5086a109c06e806f0dbe088431b82230a4a1c42037c06901ba06c42f085cd00dd06c60ed806880df037405f80c3030201a4352806f0d860f341e585eb05461a3437281bd158a06c41be82db096a14842c1853306f20cd44dd41bd81ba02fc06180c50379037605f80c300de01a42ea81ff0412048426080dc84131a945828837143d07fe3618b31106e1c2a06ec1210a42007401383bd130e0332061c06906d20ee406e80c30c5a17541de8a1f0a42048206ec3690982278429286df1e0a0482061c369077201a43528181158a030c58281b105560a1a061cb1f19e101be03481810992037403781230c5a18a40d3406f83fe03740348301017e10d4213806f01860d841df83b683c307841fe84031b1d07860f08e7683ff037403484c9017e036435284cf106e2c140d885d50241037603484c90412037411181fe81bb01a426480710d8606041e683cb01861a3459886a501b9088e034818104422cc40d3420980d2132403881810d1619f40ff8b05166203720ffc069099e132405f8b31036303040c083ad02721cfc25b8ac4817f02fc0d841db82420726260828683631674034413b8fde343205fc069017e048e06081c901b102fe034801d004e261c05f8f890d860a7c1e683cb0d561a343728208817f01a421984270992133c29480690d860a7c1e683cb0d561a3436f8181077a0d6c09085d505ba04e4045c73f075901be31d85d50c7101a6034808b017a0f341e380c10d5a02fc574806f03d2030c09d82f704260ee416781228277022c05f8ae900de02f40f480c300d201bc05e8ae903d203049dd83b90d5a0f341e381238e1616b2061c2bb058a0eea05fc069011606c40604069811602fc1b180c303fe147405f808b017a10d4219802915d201a40ef81d30bb640dc2a9919f04a501a603480f6817f01a419c8069017a02fc0f180f7814e02f205fc18100d20cc406181ff0d5e022c1e683cb26e201bc151868d0dca03dc05f8931040a4a7c4ba40bf817a0a8c17b85d1017e49cc334870b07722cb405040f780de03dc39d88dd0dba21fc426812305ee174405f89d50c8a2552091c6dd11121d6c494805b01e6080c0d6820512860ee41ab896c81ef01bc473898f05da1b7414c887f11121d6c07b893503b6016c0798321035a3c6a07bc8e705460bdc2e889f7017e49cc4b08669056e1c2c48c838b1f4902fe05e801d004e29ac47e81dd018d01be2788a0080d30cc40458181017a01a436486c705860b3c2f385ed00de02fc1098f44817f02f436385ed00de1b2402c80f680d3022c0918363024607fc06186af079a0f2c111868d0dca022c05e8433085a009c16484b1017e078c17c8557027652dc5358068859307fc00e929f017a009c06383611e75048e02c8331018607fc0c0808b017a10cc011842d0a3a12ac261887b1dae048c2e880f703d2084c171858281ef0b241a18a0511c627344f9835901ae0f9c2c280f70efa213476885b10e3e12621a1c69305ce1cf436689d10686239a164c99f132a235c06b82ed1e1a1b72091c02310f6022c05e8435085a048c3308ae903d229aa111c1ff011602f421a801d085a009c14f82a30be2048c03786610446031c0ef8bfc84470a8c15d82c90542022c21983cb085a0f242938223017a10d4014825303a218aa198c0c303fe022c19889ea8687222406b875b01ed0cc64f780bd0866008c216873d0e7626644e983390a3a07a42c1887b1e365022197c32f13ca0d0c48c432f865e243c29a890c865f14e429e89c686432794473832f1231088e2ae948e83ff022c06040c3811603040c0808b075a030c05e843500521cf4562873b027207a428541238be2088c2f3408b8662048c04581ff017a0364190838d04250d563c293ac8663022c0ff8ada865f0bb4371432181b20bdc2f842f39fda17c20ffc12301161b1421a84270dbe0b840ff82f30d5e14745f5854b0e290bce091808b050f069c0c041ff83fe0e6c045852683ff1b1436f82e1011607fc143897285c30f341e58380850f048c0458181050e0b4c0d3428785c21a5c16282bb0542022c0c0843500520a1c59f83b48247022c36281230dbe0dfc1bd82bb058a07fc4b982e105e626741da831d18a50bce091808b07360dfc67882c50dbe1cbc29383ab0afe34ea143c2c50dbe149c3978e930a8e14cc484899501b61b3475e887f1112264c768875b0932130c1ff80f711ad07fe04589f8836f01c405e81e9071a4a141a2814d157a240c179898d11ca07fca4e8916824701c44fe808b8d8a02f41518287071a0534038832106fe2394045897705de07341bd8ef5076a263436981ad03d207440ee831d13c6245c48180d5023e0c240db87d70ace1f62045c0bd05460dfc045843500520cbc3758122865f0a9c05e808b00e2252c1b8820112650c861438071017a022c190894b13da23bc05e808b086a00a40e68252864302f4143808b086a00a48d0824e850f0a8c0c0828701b2468458282d306fe1a3c35880c3158a0b9c19089691376254c103893f0c5219a431f8651137a08748b08f328643060419082e70d1e0f44605854886431ac41aa83d112d20cbc1988321127d0d562a4832f06622514190c2ab11ea0f4447d428785460a1c1bf80d8850f0a1c0c082a31332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10fc75a814d297a19fc2dc91eb0b1907fe00e8a12834f18041fe932125fa20342c7907b2149039e0d880e7034e3c3c6e0801d04c6356c6de8dbf03fe028c6ca81c91b9a284c6e490dd083a36a40d1900683ff095c0238d5304620e947bd9320834f06c47878dbf047a356c6de841d077207fa073c1b101ce3c3c6ad81a71b82028c019806b1b7a33b46ca841d039237340888fef24be21c49d380490482058c87b91f527c1069e6e0801d0062356c023803304c6181c1e1806b1b7a33b46758ce71b7e371c20e887b02224c946a9823f034e02cc7f9802b048a09249f780d2834f36a47e8816301023f0c5578025015202c40798fd705ae1df412a8b2b06060e441c3812915fa2d2c3c683a1043219aa073c1b11e1e039a0bec02501624cf2073cdbf1ab608f407380a3083a292a073cdbf1ab6069c11e946d008e020c0358ced0222107443d8ac701e61df43c98287023a3fcc5b880d501ce05f45f6837507650a1e7e88163163508f612c8dbc844709bc8cc422190ea15ac8f842178ad64fe4109cf7908ad08262af912284033fb4a6941ff874a2fb2009c013083e41620f1c2b504ce3bcc79941e18dfa0e9429e874a83bb0ff401892fc80df05dc03741dba5d61bf42b88fbc83af3de49fc41cb8dda094a0e4d08f1d5106ee016803f07862034091880d03761fd435f92e6838f15c46e341bd804a40320ddc07f005a00fc20083c3101e20344088e910fea3d2474a914d25ce46dc030821d070a036c11d877b0f9e1e5442b85b30b0e1f3480984e502fd06c60d88dbc8373134c2ef84d4836f0e9414a41b1a58e370a0d3c00f1c8506068b79192829b0074300844d087e5334846414988064bf209dc14f256504e63038254825f0274049412385360a743a8412186ca4a7207bcb8b171e0f445c640f188ce48f206ec36517e903668ba94a681a73e4c05140c5803a3f64a39872e81830b943358872817f100475040bd809a11149e740bb86220952047c31102a2022e989825480ef09541a5824e80e3097c96e40238bea157c30d401d80ee008c00e80d880df1594a4b4069a35e45b41f64029825e114a013c02f01750076038801d0046009c50184c5004602fa013c023004e278c00e86cb00d200a42f184c7126623942eb89ed0a0e22243ad806f018a240c25681bb0572273a037c023126627b4102897680531b2c0458027803a130425f8068803b0e6c01180bd004e0e34014801d03d201bc109807112960bbc59e820112ed022e0118ada803b0074011802915b50076013838d017a3c2c0a6801c8053009c01180bd086603c403880290baa177c0a4402980e2008c21a842700d2178c2eb863b005101be0db83b8805324cc5bf894a804f008c060401d803a009c7b64023804601bc045808f00520d8479d80bc8053008c014841d01ed00a6045806f004602f401481e309a20d8a014c0230052022c03780d303de02f400e802701422cb447e80c681a702f40e8808f8242177c1b1408b8046132c04784bf099a01bc05e801d004e03240ef82ab01162ba2047c027011e008c266801d097e0322047c06f0046148405e81df0996048c0628433085a12cc2c18561047a0374574853306ce13342b1841d0bc6173c052929d011e0b6409c8dcf0276034c0c083a7133e235c4ca86950f5603b475e4181879238e46ba8e3b1a4638da09dc935030224c209cc937027204ec49a81818e7a248209dc2890506253a09cc99f051224c2091c023099a007401384bf019903764e289c10e7a264a045c35f077101be0378023017a1074a1c406f80de184c09d82d280df008c219842d00de134425d84cd0116199c7898b5f0ab1022e05e8527071a0532037c0270d8a1b7c170801d019900a620e8023824601a401184cf004e037400e88cf00d1008e01380690d4a1b0c0d38fa90dca0f240c0802301ba01bc05e801d00520784045812103c6074419784af0191022e0c083c903c203740378069017a17842ea85cd0116074419784af03720eb429c81388117022c0f784bd065d022e0d680bd03960d7404588dd138e260c4ea892913ca016c17486c101ae360414c8383042e3a62045c3c90ad6071c196873f11ce27444fb805b08d900a60348181017a10cc2168e3d0aba12bc0e881210baa022a011c069003a008c0d880790bc2177401481c900d100a6034801d004606c403c85e1086a10b42e9865b017a01bc04e86a50d86069c7d486e500520f2c11f812125ea3f1a0d8c11700dd069e0378069030202f41e48355013a045c15182c7058a10d400e8023085a01e42e9865b14c1048e06e8069017e1a9403786c3030202f41e683cb07921b7c5828ed905c20b146788355232e027408b85330afe5094091835f1e15048e15181ad079207bc305812311e2235c4b2897b175e2652091c3a513962384338897281bb01a405f86a500de060405e801d00460f240ee81d703be03742ee85d500f204841aa8b0481bb01bc05e81df038a075c0ee8069017e1a940c08433003a008c21683c901ba01e41aa8b050aba078419784af011704e40458ac481bb01a43528181086610b42f08121160a0b148cb8559095e069a05fc0bf01b1030e0ad82f4817f10cc03780bd03ba07440f481e300d21b0c0c08023085a0f2403880c113c6245c1c68b65053e0e742578555139e156429b81e080df) (ReplayFast.packedGroup 6 0x510c2b9927529ae51ec4068daf1be63a4427d914d02ca2ad21b8c0e706e20a1a1bcc27b049d0dc602390ff1a02107433380e703c6354c43d8df10ae637442c183ab18c62b3c1dd838b141d0d8e073828721fe37c42b98dd100d6377c0a383630146366c0428df321fe340420e86671fde497c024824123ea0cd21b1d0ff1be2377c6e883a30ae643fc680866703c60d8a1b3c44923ba3ab40d843638772160c6314359828e1f7c96542878cce029c1a1828725860d361228d60868737c46b3841708022a02122d46122de02fa0cfc02901ce067c87f8df71ba237c42b984570c0e20543db946f1b36011c680806b1aa608c493c8ddf04c209447f693291be637dc6e88abd0b061cc41d5871f18d1067e01480e7033e49d4053819f048a0a1e9618dd0848b091420092c31ac109164088f49101e3e7c2b980bf1ac235b420b843d0b4e439ca378a7d07be119c6ab8583002e14449dc419f9ace03b66eb8401017e3d244088ec08053039c076802907fa199c0cf8245014610741fe8a80848b199c2b9841d048a160c63f42458c02199c22691dd03c7011c20e8d5310f608fc090419f883a199c1fe8245264200c41fe880f101a1fac40383d507a6163c2cd859308ce1e840238d191a26345c20e86671aa621ec1b1823f1b6a04842758e0b0ada4c7a090c06b26520a1a014c0ed01ce029c31f83fd0cce00c41a185732386203c40688110fd61fd47a483d507a6163c2cd8469033e3574677803f00524b9c03086d10b5e08c4101820524d217ac37a84cb14ca293c0908a98833f00c41fe91c3101e1fac1e983d510223d2433380a70c7e3a8c0f18cbf1aae11347fd83ab14f21a845158abd215e299c51f40ed8062039c076835907fa470c40787eb07a6119c40687f50222067c20e834d0146365c92f8a81238a178499f434d99ea04441fe91c3101e1fac1e9846707aa163c3d080471aa60d341b1c0471aa608fc118841d10f64c94088803300d602cc7f980cd019200ac153815503ea521417a820b04ae4c2c069827706b90d368e1880f1f3e15cc1e18dab028613941aa85130be6076c3788dcf04c2094431a85e106b9067e07380ed06b20ff48e1880f0fd60f4c0888467101a1fd420e819f0146497c7f78a8100721784849419f81da107407383592386203c1fe87eb07aa0f4c088803308ce163c40a87b71f3e011c6a9823124f2067c05980cd0192055417a84db0b0650741ae419f8c0e011c6a9823f083a21ec0888573033e098412883bb069a13941ae81430a261784981435d883a01ac26d84d70b061b24a68434d99ca0eac994834c833f011c43d806b19f2058c7e880ff169e3f5c7f6819f0b05078e8e1880d0fea3a441fe804528fa4c4474a853103c647121acc0e701da0ff47078dd703924c846d088150f6e181c023841d1bae34640358d5310f608c493c8de504c209441dd8fed26520eac2bb834d8b06316a136c58314f903b601880e706860ff48e1880f0fd60f4c1ea80ed0b2611a4235858f2386205c3cf880d0fea205441f87b7101e1f742b983fd1aba029c65c8d6d197a07246ab834d04c209b46af434d997a32e41ac8d5f028e0d321acccbd19720eac1a681430a1a35643a592490e3e35a21a6c3ab24f607040b280d50f021d3c3a686f10dea1c7c9858e9d012a00e41f5426d828e0e8c93c8f6f249648140e18237046609b406a86f71d3503b61fe80e72386203c3f583d307aa20447a4857324a24654751823b040603ac076914f0d7e0ff407391c3101a1fd48db88111e92203c3f580a719de45141a682611b9e051c0ed434d8922119c5298a4b069a177c2998ebd14a90d560409168869b160c0dc4343a64220447a483399bae3a8c6b343358c0211249a3915b0cbe1c9439485b91e5a1a3436782f281cf039c6e1433188920a6a197c44b008e01ac1188241047e0a3c889826501a60252189c31304a50cb60b2826520650c8601a841720a21224a06811127da497c212842b20be012402585d90b9603348ee8f1729050a1e88a828686031064023844d209e503476b842b0bb2172c9bd420d9fe20b6200ec01d04190be600e94c081bf007406f40e1803a0382177c01d1d690bb600e90d285c7007488c42e1803a167a16ec01d213d0b6e00e922c85b300747cc42d3803a433a164c01d1ec10aae00e86e0853700748964249803a3a920e3c01d1d6d06c600e84388057007401540e781ce06c46ad829b0556071c051841b0c2600d4676806b27da00840248a8721ed071e07381b11ab60aac20d844d008e00d4676806b1f7e3a146e3827b1fa60594124823f04820a1c6e481c7247e137c40688070a861c6c877940c855706c46ad829b1b7a0aac07342c3846208fc120828f1fe640c2155c25b0556373215bc80d247d0aae7df829d1b8d0946186827704a10a769d4885d25d50a6e14d8dca818b153c062429b8362356c87f80e6850f01ac8898a0e8493011c76b40e781ce50ac6e0423d8036534a10cc4fb2239039e0738dcb1e1e06c46ad82191b82199c20e823d048b028c540423d8cce18042268d5b008e00c48da8d5302222b94079878711160a5c64485d326f508666e68dbd1b8200c4676806b25fa46d40e4858f08ce365402382610c0e4f2420e803310f6044476b817d019203341a68367022618d499485e1282d053600e86670c02)) (q (ReplayFast.packedGroup 6 0x15b41e5415982b20cea1e5c607087e4cd4378935b0c7635641308cd31abd0f266b68e130ada01821e3d0ff1bed0d8e1308620845f0d8c1178da5076f45ec6cd422f80d6112c1178fbf01da37d2117c57b09de112c7bb806b01da35ac6fa8401007e10ec24084171ebe376c1ee85a1045e00649ff8de886c70ff42bd8363076e10742bb80a314f90ede171800e86c701ac1b1844b001e03b62bd84ef1eee10fc07681b086c714cc2818d5706c646f2076c43f02de03b21d6c485083a044407f90ab016a12a417a84d6872313bc16c438384b609bc75487750f6e4bda1b8c2cb034108f61fe93d5264207749df880c82d70ee4539406987fa0114a3e8031292e46bc034816b101e20343f58e910fea0f4c1ea8e95238a164c10e88431de616ca117d3690eca076611c9278837f46049b44195805a10048ca91af101e2054406881106c61fac41f87f51e924bec91291b7017e166c2378dcf1e220e9c38f888107950186016803f080201a48d7880f101a20441b187eb0fea3d2497d9225236e01842cd8b7482df1c24a4640ed83b2429a014c0e7005203b40df822f047a05bc1b880450706039c02283710722020c051816f032a0c84a3d8d68832b039c02283710722020c051816f09f60c842b98d5d2846115c6af880d06223a440ca439188820b4ca3d8df28707020c05180e7284e36bc1908d5886031be41018618847b03b407381bf045e01ac11e816f24ea203c4068e91229a3a540b28265008a51eca1383830602384a1c1cf47008a509c03f946f020633d46d58d5d0722137401a8311161a5222180cd6d1a5a36ec6ee803509f6508c5868deb0622522213ac58f1a4908f61b88df728de3742117c0e701da06fc1178275047a0b0e04182c284eb0e1c6b3423da85637c2117c029037e03b47078dd7004750ac6f88b0f2822008a0dfc0ed0052039c7068383037e37d2116c111016605547b241bf81ce0114a3d8e111c1a2b046dc806b25d634a44068e91229a0594a069347256a0c6480a4195a29a3a540b28265045a04f2090cfc504a609e413a83c681db06fc0768121047a065411782c381460c82117c0e70ae6369c6cb8457101e3d1c14341958242011c11e803501ce03b40df806b045e33d41618301032a3772180c57308ae203c7a3941b07210b0e07383c31b564d7c1808ddc845f0484023823d006a03b40df80e700d60b0c11787a7032908be2b98457102a1edca11806b04b60d74696822f1bd50b0e07380ed037e048411e83010ae6115c4078f471f3e3f3c6dd82878bea096c825423d81da06fc073823d06e2366a11ec0290882048407380ed037e003c1438df7089a0b642b98dd1008e3f4c13d844d08ae20543db825b1a0201ac1d683c9058604cc0cb823c875b374468083b703c637ca143c0ed037e00a40078dd1048b096c14e422f808e4c946a9815501220b0a090c0e701da15cc0df8121013e355c200946106e200b44068d9b232a1fd420b80eb236e1244a06848909ae1754540412181ce03b40df8029075a08bc122812084ab00e498f41218ae6029c6ae8cf51ff61004a30802d101a46543fa841701d646dc2488489209a135c3688120848b15cca118457014e0a1c407878b048a183413d90ad141e00840b2825506060c446ac8143205d0f261b88dae875b08bc2b983c3075a35746ee840128c200b49af880f101a46546d58f470fea03ac20b8391236e1224924849120990eb62b9825b048a0d746b6422f801e08ba076c1bf0052039c6d080ed1ace003c6f8830101ce0eb470742c3808e0b0a1d6cdd7161e003c6f8857706bb50449f441bf8052039c6d2800f1bea06fc1ae8e14832b3f4c0cb819504010d760738e0d07920c046b541bf9c1a003c6fa83c91ad6376c20d804700d606fc1ae941907590f2e14b874c875b106c01a8d291dde0eb41ee435d8ae6115c40b879f102a1edc1b78de9028e0e8c91581c3046203ac7b541bf9c1a37d41e48d6b1bb615cc22b880f102e1e7c4068807102a1edc7cf841b006a0f0c6dc814309ca0d5428885130be6119c34d83dd07c20f2c1ae8257079a38440b4935910fa06fc93f830a879b376c20d80471a520cbe1978ed686bb011c69482511eea01ac8728d790bba0d721e5ce0d1b7213940a181db1bd10f261228dda878f43949d343bf8942335a1b8c59906e10ede2b98457102e1e7c0a1938c870749d44068e9124c23a543fa804528f601fc2b983c307fa0dc40188069262a47142c981230d7e08744218e9d104e138c429838322e50eb623f831520290e760b2888c82df51844068e911d2a1fd4973821d0d7e10048db88111e92203c7cf917102d605bc022947d00fe15cc1e1802d23b24344091823b035e43ea1c8c0710dfe373a1c3c38720010e3622491df1eed0e1e200804528fa00b403f83c3101a204474887f502463d2474a926124624b9c8db91d90d7e087411d87cf10ae20ac24a867708ba517c2d943838bfa16ca1c0c01922bd0dfe20e93cb06fd0dc61fe837123850dfe407880d0fd61fd484483d486fb00fc200947d06c64c821bdc44905560d9a1b8c80f0fd62b421b1c02f07fa203c40688110fd61fd47a4922507aa46dc8fb859b22010d360b292d4850f357c1228dce845f0d346e8419f8b724f42087c0ff05ae043c11740298052067c073828721fe37c41b183711b36) (ReplayFast.packedGroup 6 0x3a443fa80870a624714133821d0b0e124c33686d70b66143c4278f1108e102e61f2801d026e02e40bf421b808a3a443fa8087065a453205cc3fb0172183430980450ae2115c407880d1d221fd4043914d04ca05941c884411be6096c08b84490afe40cc10d82d90e52119c2a684d28723096c078c57108ae203c54d821b0b1e03c21a1d0330e4a0f9a05cc3fb008a48fc407880d1f3e3a4484290c908ce096c54d858f247a4bc46d7408b81160c6483880b880530fbc014853e856b098c52940b9806a0f7491e842901724052014c5af00510aa621484f7202a3bba0bfc455101a3a448a687f5238a036c29886bf02ca20543db880f0f1601148cc826b04ce0f9400e81ad026e18fc1e1825b0552158c2b2817f06aa17dc2fc85b3109e215442b87d31052125433c845f0f9e08dc14a839b07420c1c094813f1e3d0aa61f2801d08aa203c7cf8815107e2034748914d0fea471412d80db0a621afc3d08f47008a46641358267072233ec08b841d04362a6c8258343056a116c2c885f910460aa4415439184b611544068e91229a1fd48e280db0a62203c022919904ce0f9400e81ad0c7e0f0c1c8817f06aa17dc2d988551052210c10d4391883611544068e91229a1fd48e28815107e203c7cf83e5003a045c1a142a984b6219c3e782a90b2e08dc00243438df21244864853d08ce1d2436584d6837710f42d3808d21460f6a09bc1bb026e35846b5843d0b4e0d0c1fd90788687358433380830142301a0ddc137010602841f48e0d0cce0d0a0b9c401008a01fc1e191db005a08e40dd87630ec22f7c8c98e910fea0e440439223236e05cc1aa82670b0e08742d9867526ce21521f4c3e5003a06b403f863f037640021f3d07126c504de09b816b1ac104de09b83cd9ace357412d83c7a81a163c54d413787ca04dc0d6801c826f100403f863f258e0f1c6eb40b9817204da1e4c4df0aca3ef491f43c78376463a1c8ce910fea05fa0e5c44905b218340e543878ae6039a10ece910fea3a5429882670b0e16cc42885fe82ff453474a8531238a0e1410e80db02fe46243ca43838de24e6a1bed09503573d8c0d5915686c742c41208fd4865f223c8c942839e9202fa0b6c283182103b622580ec829b099450741259c2243fc6b440619c2a0f1c6b640298e36197200ec0e7005205b40a68061003a039c014816d00c204948078df3288651ec6cd412581ce00a40b6806100d613bc224857b1eee0cbc07385770af647c46cd86131d22507c8a68daf02ca028ca20812504c6293a197c43b0902105c7af83dd0b52006486b8608803b007407341e388760e4200ed00f003a37cc2b6816b1ac2107422b88150f6e374412d804707560a541188ed6803b113403584ef0af63ddc0f1843b0902105c7af801d07ba16842798019154d078e2268f7702d6078c6b0416ba58e37420a6c06100d605341b183b703fe199c300917b1be615dc0b893c10ee61e740b58d61065e530c6ef432f874e07040a090dd1b5d05ae022840128f905361b18069889a0532030d42b0aee01ac01883fd0c7e140c8d7806900c2203c3f583d50b1e06541978da5087e1804333841d0c661c3c6cc83a7014605aa197c44d001e0536300866723ba05320cacd6b1aae32fc0a6416d8052039c0b6942b032a0cbc1c3804528f617d41be8fbf082e35a49a0922086fb0e0c6e8432fa85606548078d9b0aee37449638d61083a096c68085f50c26115c40a87b710de20fc1978df31ba219a438f83ab0c8e1d3414a85af0d964fd2197c25b08ae20543db841d008e0cba0cad00f1bed05b60ca802902da0d8e8078df482db00a40ca822f02da039c03583cd087e020c1378ea90eea1dcc3db879d1ede45ec6808ddf0e1e0be40ac844f1b5e15ec29581670aee0eac09f81c0845f0f2470a419582da00a40ca80e683873e346d54195808a0ff4a3e81951c2607246ec4195832a0724281837d07fa020c6ae80a30af610742bb8a7c832b15dc034415989ea05620b6c19501ce00a4117816d1bea38447df856d1bb635ac20081c282db00a41db802901ce0f340b6840122f63584023848522f637cc035917b1a020d8c6ef870f05f2058464843638ada43746a98daf0462334c937927882db00a41e483cd01ce05b41b143cda2f637421b1c3c90aee11644088f49017e12148738df31ac2107438f83ab18f6333462c416d88ce05b48738dd0838700fc0df416d88ce00a421f80e700d6439c6f98d010ada116440a8811102e20fc7a4879f017e3584023836323da1c7c99a83ab0de21d34297813f26ca070c0b6878086c7119c87380e71be615b422c88111e9202fc6b088170f3e20543db836300510f268bd8df6832b039c014822f07fa06546d3844f1b464ae41e4880c879713d40e343c9900e15b46d2871f038e137427a854302d2364a0cac00f01ce00a401883fd045e0f2c0ca8dd91bba10742b692b925f620542c7883f0e3e0eb46e783b91686317c3a587330e561cc461d867d057a0ca41588c26832b00c41fe80290a06039c1e48dd91aba15b497d81950b1e0eb21e5c0e7005208bc1e5804703ba163c1fe93d508ce4c8440b879f102a1edc1b143ad8c0e09849e4436381ce0d8c01990dd1aa608c493c8de7075a36b409f938c87970ff428183c926422054408881727aa077441f8f490f3e119c2c78ea31ad2))) (q (q (ReplayFast.packedGroup 6 0x741fe91b526d60aa62338ce11b32181c08b841d0066056c06480ff004a0e047f6830d04a50a0e01183fd23c607240b9932110223d244068807102a20fc01891b503ba166c2c9880f258e0f9400e81ad07860a0c65e8cb91aae0aa419c8469021a15c4180857f1d9235641aa85fd10ce1dfc0798aeb159218a41308aef0dfa357a180c60708ce18fc6b484df0e3e150c0b292811abe0984128815b27e24f143988b250a1a3022154d2c70392355c9908815107e07742c782e3075a35a46af871f0ad60e941c1874a8507008c1fe91e3039205cc1f2801d05064c8440a87b703ba166c2c9880f258e0ff401881c907860aa4177c09d083a450c5408a4b04621784314829515061d0c54242a9a36a119c0d68da119b6337c2b88469022e10749788d9306aa17f4433877f01e62b945718a09158e18a40ef8ae70a1a2aba141c02307fa478c0e4817307ca00a400e421b8b022a520f8c09d0b02045c20e9143299e2a020b9c00f1b4902e61d780b8826f4e244014029883a02fa011c3e50052008c09b801d02e607c46ae8dd704364b0c6ed421b805a10046ee845524a2203c7a38301280907c66ee90ff1bb617d40b98dd707864b846cb807f02d637642fa829d25d601c44078faf06aa36aa0b9cddd1f7e357467a8cf11ebe45ec2c785a90b42376c9648ff1190601c20b5cfab056d04de0118dd0820b04640828ef6817f437421f93e326320df2011c02907ca007401181731bee340467e8581026e37d405f8d61022e05ac04e9143048208fc7aa812f215207c4a25815f076905ae6fb8d0119fa0f946cd8ea904de1dd43db93f91bbe3d3422782f8817f100401f81bf017e1db42488d9b1eb615ac6f941378b02340467e83c302d6096c2fa8d61022e107410d90b3013a37cc8a1905f048208fc9bc8f551b5e04bc0f8934b0f5e04da10dc5f507ca366ca218ea904de1dd4748925b0f6e20347764173a01e008a030cfbf1ad9008e1f2801d0052008c6fb8df1258e358420e93190552366a011c02307ca00740148061258e4b849618d6a80c30f9400e92c700c209149708d6680c34b846b640238052008c0308e0f1c1a368475490ff0ee20a0c6b3406187ca00740d6802902e6016410d82a900c105ce0b992c71aad05ce0b982a99d523a4440692ea82e705cc03040238c260aa41778e0f00463682177c41b07210aa6963825b1ada0a746b342338c261fbc03440bf817e087683291b6841b201c98f4137873609941c4870d051502e688a846080530f9400e8029026e403c05c41e1889a083205cc3e5003a00a405c81379b3633f46e88d0106c64b1c6b040b987ca007420b80b919e2365c6eb8cf5089a04dc6ed86010cce439c21e85a7011a0aac1ef8175843a41c209bd2e11aba33d4678861302ea37642bf813682eb100426f8565232620343fa8807244616bc03c40b9882e0f9400e80b90fde086c0ba82330c02199c873843d0b4e0234243847707be006c0cf837b1b4634840f04233a58e35aa10ec01b033d086e87f92e11b4905d63f7841702ea180433390e7087a169c046848708ee0f7c00d819f0436137c2b288130375086e6d08d1903c3420c17741759c1a35ac2008181017d04de0c8860d1fa62234010805106f22a1c131834501fa0d440f740b9882e0f9400e825b258e0f3497080f11b4101e6306827b089a14cc332871b1dce0e742a14029805202e47df83e5003a33f46e88d0100f237d43008667026e377c1d281750ad607fc6f941758b022a540928c62826f10fc2c0870f02be421c319412583a23d8a03cc581022e3efc6808dd119fa1074309825b024a37cc3f9817503c21fcc22484ef0c1a160408b841d11464ac432b8fed026e093c010801b00f105d67df8cfd0fe6160408b841d02ea07860c681e722860e040e290d882eb1fcc22484ef0b02045c0d68fbf1a02374467e8cfb19fe107402c92b11fda0e04a198daf026e2b2c5b98ba501aa05d411b8233217504de3f9860d04c6057c94a83b1068a47d43c741259f7e045c6808cfd083a01142b58457101a3a448a6908502ca36bc27a815320064d3c05b8381062e3fb205cc02907ca0074041808b81421c62014c13707ca00740148dd11bae022c6ec844921fe106c01a8cf519e2045c742857f143215c422b8815101a20fc748821b229a1c6c394872502ca1d2415483e70d964ac42d08fed1469022e87f841b006a33d467880451d0a286491f83c9101a04fc7488087229a4214307826502ca022c6d5402987ca007409b80291be2345468c860d0c1e02e47058449083600d402281170afe45441f384290e4a28dc2ab8165031a064c0f38491094e4534368877109b61fe41ec938707dd02e6307860d0836346468a80450ad6115c4068e91010e4534842826502ca36d40a7808a805304dc05c83e5003a00a43f780450ae2115c4068e910fea021c8a6826502ca04946fa8df30c02199c08b841d089215fc819865f0b5e16e41f784910ab213640bfc6cf063d049602c90ff006a106c0928d290afe045c742860f068500a63f783e5003a011403f863f0786137c2b2817f07f648fc4078815101a3e7c809883f1d221fd440385f3010e4534842826502ca08746fa8daf0cce4fc401481e11bbd087687f8d291b72183c045813f02a24f746f4417f8aca137c022807f08a60cbc407880d1f3e) (ReplayFast.packedGroup 6 0x107405980330cce180418a8155237e42f406484791e5a1a342dc819f0bce00840fc93a7095e028c2268ff31e2e1552042cdc50ad210746868d111bc6051c0428d9f008e3b5c43d823f1fe64b5203ac111083a02cc019866706f240ac0a7848b08f201d418a91c11d561a3439791d50b723fb4a6a842f016d01d605981110066053c063902b08f210747e182f505820af417984a900ea3cb426c84ff03a640da037c01d021e37146d984e51a22199c20e82791b3e0e0c0238e051dae15a41068de3089a180413d880304c2197c8f9919700dd08360b48cc1041a1e6213cc143283e059c3b9879d0685043e20e801d1a1a34441b18d9f008a04246d990ff1bde00c401986670602056c130810f1c0a4d1c2bf822b067206340c9833503ce47d41c091be84570cc47969074821f0984272860102ee42142b3876f0ee63e7c3f5883d0a861c6c19d93010c6a2884115858f04f2043c1eb433b8de251e49e24301883a00746868d1106c6367c08486671bc6096418093470afe0e9419d833902ca06348a683350eea099428d433b8cce18041988f2d067618ca180c01d1b66378c0a28d0d1a220d8c6cf8e0510ea20b49ee427f84fe00746cf8d0d00d109fe00e8dd507d245ec333827f003a18046888d651a1a37bc1ed8ea307fe3714180876087d3437413f43db89ea10fc2c08153230a421c2968475090641d4381868d203a067a13fc1ff04fe45ec00e8e0507b300746f7801d1aca36cc016823907fe526213fc01d1c0a020c01481a3003a052c3338601298609fc1dc80a31449052e0b8814a879b15d437a8512830b061409d439d8166053c7e143918066011c16486670c0211348ee8363022210746a9838310f608fc13d865f22b6026c2e983992612160c26c43838066011c1648bf106f90dfe00e8e0286fb011c6a993291fd90dee7f68d7886f30bb42bf8189067105d61fd83df02ea0f6a1a1c3ab0aea070219dc71520ce19fc9b143398892199c2148a3710f21564958872509363fb479685eb0be216fc9bf432f84c20cb483a84fd09fe3cb2196c15106750c7e30082610622048218bce91214a453421794a8821f119c0874301808a007474890a521be112470242858c7a45fc18a84fb09160a12177c3ab0aea318a154c36926ed0a1634082af0a0202cc0aa80ce850702cc015427f9bc62d0c1d28e3884fb057c1d781ee84d7122408880ca84cf0ee453c414d835a492c1d18165029a0a2a0e1c1650385092e2b29396847b45d491f42378afe1c94839423389fe422a102c6070409086e0108378840b098491741f19b3642cc6f941dd8b460f6a0e4cda11f7e366a030ce0f00c237da0ddd3fb04964c320d3c43f090a4e041be4195873209fa091c5a7087a105c1ef801b21ce121c300819f06f6023206bc43f2129022e2b593e880df172c31a40238aca137c0dd401d87ca008c091801d034e365c0458dd707fa4c849ea80d7101a119c6ae87f5083a045c8e292f1092236ac269806f0afe3762045c08b005206520d3c02302460f9400e81a71bae4dac06b8d5c8373113432f827d222a3d54058804f01d1035e01881ad19e633bc1fe932103ba4f549288815101a20442c9859b08d208ec11a883f0fea3d248db91f701ae03d43be87870ebe3b9444585710e3a1bd43668748834f0654119803119e20ff499081dd27aa203440884670fea3d240d38d5d24a246dc8fb8205092203ac2c080ed09aa06e45348dd905ea30b20d3c3fd03e10656a158dda82e7160453e41238392008c1fe91e307ca00740d6934d2642077440685931d221fd40918d6d1ad6199c086817301063a5429880a104ce16cc505864f10a905ce1f2801d0246008c0e483fd23c64d34018932110223d240b98339236a04346b58d6d0cce205441f87b708ce07742c78d57089a15c40ca8d5f02b6098413d863527664f120cad3f904ca4a0438d915a82e735ac6b6866700461fbc1f2801d032a08cc11e80a10435048e01181dd046e096412b817304d64c8440687f51d22205441f83fd006246d42cd85930392478c3f783e5003a0f0c9b582a900fe011411e8e95229a14c48e2812304ce0a1435f845b0b66213c42a88671052069c70786f51cea1d2a0d3c667034d08de0119321101a1fd474888150f6e0ff401881dd0b2607241e1823702e6008c0e483e5003a4c8440a87b707fa0a0c1778da71b32199c20e826117ed0a0e99088150f6e0ff401882ef264220543db83fd1b4e199c1bf8231036d05ce1358023264220343fa8e9107fa00c48da846703ba164c0e491e307ca00741e78a4d02e63a548a68531238a099c2d980db25e221546dc882900de210a135c02303ba163c990880d03920ff48f183e5003a09ac12b8259050610fc83a83ad1bd50a0e12b87f51d220ff470a836f02e6011474a914d238a09940b2849124aa40246dc90851c2109ae0119321101a1fd474888150f6e0ff401881dd0b2607241e18283046f01fc0228e95229a14c48e2812304ce09ac35f85b301b6215c3e7823707520a52141c02307ca00741fe91e3005205ca0e4c02307fa478c3f7803107ca00740e4932103ba46d4963880d1022163c23388071e9205cc141825704b20c0465f8d571abe181ca3683ad04a20ce42b880fd02b6032c15682af02fa3d5416b917f01924ca48e98d731ad212449e1430187ca)) (q (ReplayFast.packedGroup 6 0xfb62ba940e83970b4c0e5433988960ce2070c01901c10fa602a906c846f13e411b433f8e360cfa1a4c4f7094901be223806e821f1844087416f887e05ba18dc34906350f7e242938487b71b2425343d9882232b21e9c43f1fc10efe3608804801b01fc00643b38d823a720f2c57f03c90e4621d848c85f350b417c4383881a0fd21bfc6bb1ca50de603f9110867f1cf4658416d975605b45dc4339832240d219acdf90ae237ea141c3a50505038623180e0866737f42b58df8865f160c18b8a7c81c3038425440d38716034a18fc04d08263b6a18bc317063e11f4723432994de328a18fc56f0ace391218bc5770ae215ac7244313897e0fca186c30d0ace15c472d430d9cc215ac72c4301951615b47ca42f3953e2a8c39a8aa085db438c8a582d685b729e454f873d15450a0e61e8c29065231ba0f9c1ed292607ca13fca43148a290213ccbd927be2f32133c48b019509566558c6719521ce463242498d924c9a11dc0791bc508d61cc83950cc101e603c8e02841b380c2b38e0483ff329c651873d18c506be01d947c834f086c106406f80a642e425983f8805318dc781932c8047008c0378df9004600a46868667088a18042de8f1723ba375489b84110042438c82d81a70da212746f185e7021e3cb20d3c667088a18042de8f1729aa47747ab91370822438c82d86d1093a17bc2f38f2d23360bc437486df0dd6406431783328247014c8d29091014d03ee37e80fb074e05949fe833e804700a403780230246358a0c0c581034d01a61d2856b1ef9008e01186130fde01bc01681231a1201a46ce81811ba608e48ed87611d2207fc6fe91ff246636c41ed80e68303100c8bd8dec8247008c22286010cce16f4a6a8f1705b502de9b48039226d008e0118029016e359c01681231b4200ec7ab866728b209946f8808708061dbc3b887eb1e920f54a3291d882eb124429f40b7816e048e99d8022816f008c22286130fde180409181750cce51642de80b71e2e06049688da2830316f46708aa90b1e44dc20890c726aa179a0bac03b02ea51647ab866704ca02dc04384030ee23d2496893691bb105d6a2c81450cce02da0a2c403043606046798cef0419048e0148023088a355c7ab85bd04ca535438d92d1226e10446b4803920b6159426f8087092250ea05bcd9b016e4b446f940b780761114300856509be3d642de826529aa021c38d87731d2220f4406853f232612441fd905a812f168c813408d828a21d2011c023005201bc6fd808d1bfa02dc6f6857100de358c2018dd3089a06fc01c827b28ea025a05bc6670c261fbc091408d805201bc6b18dd30aca137c0468ded0806480440688110cce201c7a4825526d102360378d09089a184c3f78601087a199c04685a70de20aac0ba84df0aca464c4078f9f0a1e119c8134023805201bc11a8d9d1bf6358c11c802d00462f146f64023816e36c433386130fde180409180231bf902de0d780b71bd9008e8ff81810ede0fec7cf8022816f1804333808d087a342430987ef05da37f40c083fb004620b481180b6830306048ed423580de374a10dc1770aca45da0d7c403005a341c681811d041a37f427d8ec91b8645c42b9886302ca48644078811256a4ef40d781b50fba41ac181924d1bc1083620183c1005a00ec03f8565232645dc407881102f205ec3f58f49244a0f548ec8469047608d40fe8752805346c410d802900de3544106422ba24e025210dc0290c261fbc106c069072100a68d8802883f31e6c3cc878b1d2243e20dcc04d1e6104860198282805300a40378df8805300a430987ef00de18040fc8d2f083a028c0dc826102420c347f7949524bd06e670d80e70cce06e470f41f98052107403780e70c261fbc33386011a12028c0fc826125220c7c6fd8ac11b6107e6037866701ce374c6f081b98746099a0cfca1125d502e615f83b2805346c40144075828a0882014c02900de37e403786130fde199c6848d9d1bf6107408b80750ae24bac4068e91100e02e46d8815b033e37f42bf8137268e2d6419a82650112059408f833903de311c1a2822a833f13943338177252e42142a1826500721c6c6a9915b0cba098421285cb20e902e668486130fde02e203acdfb1a12184c3f78de100ea36c40a6c4e5028a076a09bc18d077d043e1308312817309848e7832e816f169c21e90e7082e0f7c00c801b033e1abc83886e5271d02162b7933080f305146d9406f803a37540378d65047200b46868d1104fe199c1bf8601258637bc1ff8ea30ec61da43b087670fd61edc3ce83d308ce01e4702844928ae367c04280b7014e18048568261043502de9948449021a056c0c8857f019607bc15680b8810b37546f18259010a37142ba814c810b199c7648191026d01e600e8def1aca00b41ff8dd51d461d8c3f583d308ce1d9c3ce8761100e1fd43b487b71f3e08e426f92230b5e02146f180b71b8a48cc2b480791b3d02de00e8d651bde0ffc75187610fea488c2d791b709223434688810d02b6032c15681b91b3e0c5c1ec40858fea488c2d7801d1baa08e40168259010a37149198569029a367a042c01d074a4f74145814504ca36cc32f8317089a367a037c06f003a3752037c27f06fe01bc00e8d0d1a220f9430080751b8a02dc6f1808504b20e8c70283830492028c1dc86fd149218c453d40b78222) (q (ReplayFast.packedGroup 6 0x374a037cdbd1b2e028c037412f8ad604ba092c56b024a37b20c7c3b91686318a0c2c56b01ce05d60928dcc825f329c06087310e6633343958f13074e0e7c1cc8c470da643d45ca8169036a3d0c00e8aeb0faa12f42648825193221dc649412588ae036e22380530e3e15ac4068175248e201c13285af1e5647341fc406f82e24fca021c0a3152900a60378e050c261fbc014806f0086531c6f380db074a37cc690812f034e35a206dc06f1bb100a60378e050086036c0378df31c1615c45568de71bb20e948458233085e10a421b80291f16095c7bf8d6881b701bc702806f01b6382c6f38fdb1b6e13940ed40db80de010c0118e0b0c0e0984128873104c251b430382511a42184c3f780fd1b6e13942b8801d25d637f44078053088e3e7c12486d1076207fc65a9245067501be03781bf031e036c01181851bc60a646f183a50e3e31c40928aa283ab3c4c15e915905050616a63806f831e036c0378de3074a06fc38f804300460754701820d09be4a0437e889d1f3e4f74287813f08ce061408680cb0726073463841d58e3e380c6f18567250222747cf823b27b901be0c780db037e010c6868def1a2205441e08e0309be34441068d0b1a1a1c7c0118db30c0e0984128946d0e623014653826901fa2bd40378df903aa31c41448aa317ae02746b2824307fe0ab49ba8c8c83ab0984a36860704a203f41d881e903aa0b5c0be9077009e03a498084ab278901be65381ad00a6111c0379243080216bc1328cb325121f2c15c84910bf617f43bf920b06fe10c214cc7310e6633343958f13057a19f41588282852f3e7c44e426983be2a8a0c7cdd501b706fc38f8043004615ac21c8269052e1cc4399872b25320b341ba818f0d121b4c79584a90b02036a0bac44700a615ac38f8815101a491c43788070b5e40441fc842102e909a62288439037e010c01182970e621ccc90d8f1325320cf40c78f2b067e15ac38f801d08ae363440a883f250247cc6c240db8182311c60a8b9519320e941d4829904d21b0406d8f08867f00bc20192fd0b1e0fd47da429788a206fc2b5871f00860a5c19f871f0ad6329c21a845b803a358a21ac43508ad0a5e0178403052e46d2228c043004611443989299031e3cac22cc01d1bd911460df80430ad61c7c653801d08ae10d46f644398872010c01184510e624a6419e818f1e5600746bf4451887206fc38f8043067e357221cc1bf0ad61c7c02180230872100c228880f0fd6489414b87312532063c7958453803a374a14bc1ad194e323426684cb09662bd46598c9f052e3bfc15c4439808606fc38f856b004610e43989299031e3cac00e8e508873329c00e84571ca210d692385af00dd0cf604e833c867f0274551433d8e624a640c78092837f008c0df8e0884431f6c19e41bf8442010c01181bf1bee008c2b58deb074a09649b58f7f1ad906fe1108043004637dc2b581bf26d635b20dfcd2d00b2100c11c801d27aa06fc70084670072111c20888a107e62efc2e0815b021a128ca4d9483019504be04e8fd502ba042412092df216e04ba19bd4c9112108860118ddc8087010c70280431b3e010c1108337067e09bca638de3074a09648b1816502ee3e346d9433f866e0884021833f1bc6367c219c71f1c06083426f86fd2502227444d8f9f1d224f74287903b00f2119c9788d64867f010c19f8d9e87b31cc494c91f2867f0cdc1108043041a344419f8d0d02a236ca19fc177238e21043bb913e866f010c6ea42218086085e0118e08834f0964201823922d60a520bdc25924c5051690a903a8087010ca6381808183329c6668c62811b16041ec4043804602347098da30c261fbc0118dd904de00747058d211a36347c6fe857125d6203c40a880d1f3e1edc74893f9227e40ec7538de71ad20104021826102a2045c6db84e502b64bb4957833b0462030431a82930bba0cfa046c56b086602340a28d971b42137c38f801d08ae367440a880d082220fc40392810a7e36642488261066e355c02693a51576354c2e5907a828b10cc01886130fde023438f856b028a09bc10b801d08ae203c40a880d1f3e1fac3db886f1d22201c8b39011227e3a9c85f86bf0b0e10840bd8179008614fc2da885510ae20a40d38de51b6a34640a841a7803a21dc24b824b07ae19e4378858f0f9e18d412b927e828b10cc0468dd719de33cc0d38d5d0ad6007422b8dd3101a201c8e381831b5503060d68ca715462bd40f480c118e102360118da70ad6008c0a281091c1e4bac26f801d101e20347008f9f083a060c0268dbb011a05dc1108deb162e04fc248826106764c041f941459c1e05146b644339be6008c2028df708ae205441f871f086637c46ef92811ba110ce20280231bee1c7c130815b255e329c55181d3173a4fc46cd81771b5d05461308150886312fc64b442da0264bfa0a8c1511d65109e94391c6866f00c400e80230806115497e88110b1e18d478983371b4637f4835841117ed0cde20184551022007438f8c8d180a41ac2088d9c86572eec7658bd6864f31ac1e88c60864b0c945908be3064e2fa2192c325066e0cac6104325968e0c9459d41ff83fe109c3a3873f1965109e0ff8c710e7631b2124c41104920bb220fc3c11a6510162b8856b1ce5100625a84cb07e50fd6212843087df126c19c40c5885e03121e6c4e30799) (ReplayFast.packedGroup 6 0x3424682825b034e16647008a9b1bf61604063844909de1fcc30682d906da148c24180dd031a079c2c486d102e902d612d80790312160400e80b51bc244f4a5c826317fd02d61d286fb018a02d40d540c58df60e9420e80c7018a06ae131832718062fcc94f831b1e760c920c4c3bd0312379437d833083131be4198407980f237520bad1f503d101e603c836b1b3d054e6f186fb01c30ef4198407980f2381a05ac5810826045c0a980b503e63f7c03d40b588260ca40e8826317e501e603c913d022e060c976823101c2056c1338bc7016a11046f78e051b66380c1e084df02ee1be412d8d110826013403f911f22ca382413284451e820acc30682d9093a398c34640b582b62f1c08b92ed0066104c2c08d272736121493380b526e2009438382110bba174c2c640e1830644f40418de30df606ac070407980f2381a06ec41d272a120c0af857f0a561094277811704fa4ac42ac8fed095e1622062c189065101e603c857f0a66045c0d6805902ea031428180dd04b62b2c5ff857901e5031603c84411c0637e406281cb1c1105d6764857f1bc61bec070909527363ac421286b10e261b7c7cb81931e0e0bd40ff40e19bc60e941de823b06f205d203cc0791c06031e019811719ed01e670380c70a06045c0d680590df2038414c813f047601e41338a0b154203cc388877d0dbe1b943e88aa30db629b214cc6f90a0605d650e8aa102b60ef2070c6f90a064bc42458aa101a70ef418a8710818f05d42818441083a140c0ad8bc7022e099c0198083035a016414c8e0704b6038438886830da60aac36f86e5089e0b7c06380b1804a02c4069838085bf0c740d6836506b62b2c6028be917e603cc39f877d17fe1f440e9830916e5038612d86f9063a322c6018af301e61df43c1877f0fa21ffc7748407008a0c1406580c7186e119c07082df193a3f944048670860b27ec18e8357069631bc62a8377060a0c1c2fc880b1c090a6655b80f30efa1f4418e85031c0e096c37c8b2116ce48d41a98711169a2d1c369829882eb05d46f183a50dfa140c1de807906f332845b34175822e4bc4245841d00664f4c1ce82f502e90dce01c8ea686db136c26986d109420f6c8fa900b05ae3fb400d8ec286cf0ec41d782d68663098c60142b1a36238520e5c3c32166367c7648db309ca0ac209bc3c305610316198860d026e15fc1c681170396056c5e3826706ce03140fd824f23ea0ec4156871106e5099e1578266818b072c0ad8bc70662183409b857f071a0d9c0fd8a87018a091c8fa83b1055a0db2062c44905b218342bf8fad0cc20d140628f1e83970cc430680330afe045c8598263284a072c01281fb06ce122c85e9211018640e219bc01d1c01082666a809d066d06a60ab81a8817b124405e41af801e100c0d78d9681c7038c026840f04110dd636383f686e329247f58a38867f00748d88dec856b0dbc15a4329822e16040a99003269e3c7ca1f8380864f098c12d8a5281bb4e6c24280dc83533b1c2d580ff0351036606c845685f7002491442f3803a37fa177c0391fdd0af6222930681230f04048903a85730f0404894a685630244754429986ee0c1a144c0a3037108ce119800c85074494212940d25da172c7b442699b9635ac9668da4846739f429d913e84130824a3f84b104664ba211ac01d1f7e37ea119c42507e5085e9058f231e55082695d8425006a103ca1a83e083d3197c11a8ede81c3009407041d59be6003c6d141a784b608220c7c26f237106167dc91ac82eb09042c441419fde497c010804901a72a1c7f640918eee0de2037c383257e111c8bc404380de3814037802902ea007402180d309ea02441dc8b4314f237f427680a281a701bc0ba8043003a15dc01480911bce0ee45a1818f14f2028c6db8dfd0282111c5a68519038d0246a6380438052160c0ba857700de0614021818f152a029c0aa80b3012247046ec8e0b05de0eec53580d2830b00a42c181750aee063c014858302ea15dc037804313b201ac6ec8e0b1a4236dc17792eb0286007454a8abd101e2d646fe80a706aa4a1422385f3034d0526017814882eb00a46e4806f83aa10fc0ba806f0052008c10b871f298e378c1dc8b43030a37520edc4910b5e0fda0eac1750ade00a42c1818f00de05d401485830046085c38f856f07b2329a0dfc4112415061663887310e66486c0ea4175805201bc6e2412fa4361cac37481b0824b115c060c815101a21bc40393d880df01bc2b58029004604bc21f8175075600740c28125262e203c40a87eb0f6e20fc060871f01b64cd43a686f10d96181ca638633077237842c78c7124f200c41ea873104620fec1b840c1a62e205c3cf83ab030a007421f856b0046380422380c1298e0ee46f58a7919a6029c6dd841309ea482c62e81b1096a12ac193921b0c4632d2060c0c1031e318c38d870f1cf20ca46dd82fb02d20eec1c58b94824b00a4037812f004605d41d58185003a04946fb41b5a03e14fa0c2c56b0046010c0518a79157a0ee466694810e1e0bcc5518a31096a14f454841758ad6039c0ba80a31b9a365438f826f15464a6452f412f80de15ac014806b0046160c02181850756063c0978a9518c61c7c0538abd1c1e09844ec89d702d617cc00e8e01088e34b40d3c251199d01be01480231bba36f438f812f00de15ac00e845701b6))))) (q (q (q (ReplayFast.packedGroup 6 0x30c6ad40c59e6a0312064ce9121c20272061c40d0886487c24f857f07e2015c06181930c920bb2063c6f9079103162b2910a8187110c2bf921f093e405c00b8f532915030671280231c4502fe22380530946127c11540b582ca0276221809c8163137ca31409da25e44ca047c44308220fc4331408b8afe405a03cc3110166055495991c11fe501d60b4856901020f04233846b08d24134248909b221a17ec2fe883b10821f847cf878b0f3e1f54965812706460702039d02d04de21943dc8f2e80c3011c0cc81bb0241012e00e8dfd1bf636746ff800d1c0101267cf8f47219209d483040458c1a023a014c04521fe00a433480450052106408b8321281a17642ea838105d6077c7b240458052012c02480451ba10126022804900e601d408b841d00c210fc387815f0b0214b49b8842f05f1018620e80230782375c00e8dd3227a37646cb807f1bba01c40b5887d02ee01846d5407380ea011400e8dd300f200a2024c0490302022a024c075009201140394049808a01d41fe8d971ba601248348dd6809344f46ec856b0092115a045c08b00ea01149b640739b2e01cc6eb408b80ea0ff4014804500f2374a03ac0451ba901ce00e84551ba601264068183227a36ac54988751bb10116022841d009202fc03a404980920114306858107be4e2c758802513010126022802304c6183401990dd1a4e06f49cd40458052012c0248df1008a012400e8d9b1bda01cc6fb826f082a15c497580c1227a37ca006d23f09be00344064073808a012419f40718ad60492024c049008a00a400e8dfb1b4201c420a8183227a17446da8e0b274a13a40bb8491162d01260398045013a008c014803305461074024831f047e17449d286c909463fb41b3810902b600cc0588f1f09560324012808a81630d1c8f94049803a34246ce8e0125d609bc40a87b704c2012204ec045005219a400e91b102ea37fa03ac669005101ce022801d00ea01cc01180331bf636846f28e0f03060c7c89e826f1b6a08c4705817704b2459203ac073004600cc022809d03060c7c89e823125d6205440687b71d2201d412c8deb1b3236b48628de680eb0a3c14a8075074a366203ac26f1bd636ec03a8e12813b00740118d9d1bc23804975826f03ad01ce0398045005201e4049c01d1bf501ce014807300f346c43344073808a007403980c705e501ce7d18de0808b37bc01480450097011c04e803300e501166cf8e0300f2008c704826f083a011412c8de3012637e489e80611c0a0834025409384b2378c12b80291b3e008c704826f1a223aa43ba87b70093181c08b82a30066056c0248267046217442ec90cd0526430c012839b019211e4346870529950116014841d1b3e380c03c80231c1209bc15180451bf244f4702820d0866378c030804b9b66109c85f40458c0e008c704826f1a2201147548b510eea08c43db93f91bc60984024c117083a0e046a9815b0042012c02491c1049e0e3c12940798062344401482a31c0e19a437c825b0b321ec483083fb10be21843f68ebb07ae045c23392f1006602c46d980cd0192139409f80c3228d01c6019831e80c34fc41968205030e10bc9459258805300a487f806080530184038913d005101c603884531baa01c603090ff00c200a406b8079003a018401490b31b3a01e403080290046007430987ef1d9237ec7008ded1b624bac13784e5101e205420e8f9f0fd61edc43793f900e23782045c60704c2433203cc061005215fc08b90b3004610749b88def1c0637e46868d9f1c123aa4137876f0eea3e7c3f587b710de4fe46f181511b661394038c261006215fc08b9371268e056c133807100f2022c19d8635194a163c28683d681170984018850907ae163c101863505261c1439f868d286e193203cc15b022e4dc403c8293169a08c41d883af20163b5a03ccb5907361d1439f81ef16ce2d7c5b4407185222ffc1cd87450e7e07bc6018b5f1809018603880611bb501c60388fbf00f201c40458061081e0bf489e80b5236236940498e10816b15c42b58e7a811701e403082f280f3381c030c0711f7e01c4045840f00f2018401a913d063e0c346eb8dd90df2115c4078f9f0496119c7a792bb084a172c92c408b80f2018422940799baa01860388fbf08324b8408b8079079e016412d808b288e44f411880f10392382c2b58457102a1edc147826f23620182045c071083201e4078823480f3096c03884191f7e054c0458bf71c06106437c80791915022e0388fbf1c06096c03886f9022e0f3c0d68059081220043c38fbf01c201640798acb15e601e61b4836504d501c60458ddb0116374400783c100f2022c6cb807f0b32107400e8dd3227a46c46ec8ddd0ad617d422b91d127d205ac06084e904ae01c46eb826524aa36aa045c08b1bea022c03c800f003a36946ff913d082638448d8856b012706ac70a408b8116340467e8079016a366c0f8809d216615ac1048363228637b46fb833d25be0f0c2fa871f13fe024c65382650b0210b46f840b5803a37b489e84131be615ac22b91b11bee09bc060408b816a01e406291b1227a003c06e81d51b4e096c2cc808a81bb44f40ba80dd04b606320d5c26f024906360c4856b08ae203c7a387eb0c3d06260d38e1282eb096c06340dd834e383a063c5991535031605a8079083a045c007801d1b3a) (ReplayFast.packedGroup 6 0x1c0578455101e203474883c10016028465c8d671aae09bc753913f000201040b291b501c235640bb83551ad217ec2fe8443093e15fc1d985590ab62a44a438a5a8017001c22a913501b635a2003c00b002a009c003403d847201a2013c1490b1e0eb400e81b71bc1001e0058015003a00bc20186130fde008c6848e011bf611547e491b5101e20544088d9d08ce1e2c3db8f49000e039c0ec8de1004e37f41308607016a36c49b4816905f5009e3c58d0924924ca40138db102260c0ca0a9368800f005400e800b1bf6100c0118e01005e46d422a88111e9220543db880f08d2119c0a4869f0b1e3f246ce880d1a12184c3f7810d000e37840ad80cb04724da4130860704a202d4156803928da4f140be82431eaa0b5c9858a89013603a49948265253212cc25a829310362f02003c1ad1a0e340c1e080651bfa0f042c99369007a001c9c1877c80cb06b46838d031d9236c41aa85fb0bfa219c3bf803d847209649b4829500ca00f41d080f4801703440e5800b0806008c0508da700760734709841128fa05cc6e641cd8046007430987ef0399072e00581490b1e0eb406880151f9236640dbc40308aa20543db823904b206da068c44719aa05242c7800b087e184c3f780d104ae181c31d939f07a5002e00a81cb0142052400582570806008c11c82070822181c51e8a63219a0bc40fb82428397100c0e5800b04ae079c201802f236a119c0ad8cd50c261fbc303825128da03f406582ad02fa3d541f482d68397072c0058015004609646f541cb8396005400582591bc9072e0f080a70806104489a81ca83db190414941e18806005422a800b04b20782005c0150292100c0178455101e20543db88111e921e840f680d10016029413093b080170c740d6800a83db034400a802303da07c49368e2683e307c401184031b9a369c8b893a302ca05c46dd809d1c2507c620186130fde008c1e78deb0142023c2088a4b00861bf43148a8483db034400a8fc91b4200542018455102a1edc7e480d103da36540ec8d9883db005406884030c26115440a883f1f921fbc6cc8ce10cc615c46d1871f2501079e053913503cd03460688403002a07941329020801708e49b48065052a002c01e82e501ea082c935877e83cb029c8d241e1902a21bc0f281e081a3100c0178015236a115440787a110223d242338053088e08e49b480651986002c0758265041641fc06841e9843e11820f3c411065d078606d8de683bf099492a401f90da015c00b801f08860fc45388155061e46fc1764199833222420eec2191ab1064e21f92d90c06110c0c990d502de1b1416e41c387f6472c6b141af84be410208bc01d2756358a078d3050a2902c601c8116815f357400ac0c9002a4b5c6ed4015815e005406480b1080611544068e911bb2365c8ff81c3021502c600e8dd3004602bc064840302a21152057c01525f2114a00ac0c908060054053801d015e0c046eb8dd91b7a374c26f81af2572008c4068ddd100e02c466c8d96816b0a1418891d6815f005400e80c91bae36f46e980b5001e376c6cb80af25a2377205ac0c9080600746e9802303ba365c9d19171016a36aa00ac0c903be0c346eb8dd9002a003ca1c80f11b2e00748bb81d71ba500560d680c900463774201918f1bb2007400a8dd301b6365a0efccf519e200743318dd283bb007489a8dd283af059407041d1882228520b9c56b02e507366968e01032615ec10a9133093e10441cc816521c6483c36894a481bf014c44880bf04560fcc1fc822701bd035689980e6815f01fc0178403078211549a191b50292203c2828f47044a1872013c13f02863e0c6d84015807601fc01784030782115497e91b5231a009c3ab880f101a11a41748e9103fa042c0438015070a035413880f50efa3b94057821b1a3d072e2b8826c819303246e841c981b601f20c3c1872359061620683f107060612064c0c9003a3cdc6e941bd82be4bba064c0c91bad06ee240843b20ae500427941ab803a342421d8f5f0b4216a40f041938af649920c6c2650271061e55c849d0b523ee20c1c443081a0fc4206843b08860e4414d83dd23fa00641a4901482eb00ec00e8dfd28f6039c9608db123fe3a44406833308ad054e3648374827738346d28e11007604ec6e5900528f904ee694815f0706123a064cd5d0192114a092c0db2379046e3068108819303246e840e1829e043481b813b03da07ac21781cd27a6032c00b84ab06250326064889319e2049407092c5081a42e42d780a7234a099408d40e1881a482c24e90b90b76111c66a92bf01c2029c2439099263602fa092c503236604920a8cddd01b6376208dc11b247e3762092c40d2416128c96290b9088e014c8288489021a503421586690b92136c92292431ece032c94c8025295a32d44c083bc823720544378ddd2372376a070c43d0c0a42840ee40c981c2046c06441098aca137c08482b68237365c6de803b28f64b446ec40c981c203246cb8dab285236f2064c0e11b2e36f401d857308ae51ec40680c91bb103c66cb8dab047a47fa070c0f101c2365c91f880d0076137c2b284450c1a1d542de8117892204267488807010e03ce29f8265023503c605091b301c2159426f8d971bba376c03f91d10cd22312070ccf101863762058ce910161037601c921e816305c4a3880b081af)) (q (ReplayFast.packedGroup 6 0x4c00c80e710b64d2c9b7404580020324003825b003a00f46fe80150aca0d72005c015007a002c033856b0089019e00a800b0876103485c85bb2416124466a8447007a0004064800708ae205440687b7100e011481e8265234a3cac09180a702ca074c0e2854109ba13a48d6852919c611ec0e74045881a482c66a84471a3a01ba005c00b0ad6002c01e85711c15002e00a840d217216bc9058491088e0004064800708ae205440687b710de201c022800b237209947958123042e05949ab8db48017383c12d8239001501164078f47007a000406480071c260a1c7054041808a2f7201ec03d226a0054a18840d000203240038041015e09146d04041800e0004064803d25a244d400a840d10da00e401080172862110c1f88da71a56383c0618b0d04b608e46e690552852508c1328dbb017637aa01ec00101920074003803d008200546ce8e01007640ec0a285f504461dbc1fd8f4724420cd2020c01d089600546848d05008237ec21d829b0375010601e8001019200747008245000d00f601e84ef0892019c00a403d8002032400e80070c2600f46ce8dfb014200ec020857f066a1be49758a99101a20441de8e911e92042c0b2825b0472293c02e80eb0551010600080c9003a367401d80071b86509ca118db1279a378201ec01d000e184c00a8d091a0a37ec01e82370afe064420b84490c1e3f4c1f38021150e041201ec0070002032400e825b1b860e1c1d5823904260a5200ac001003a37b400a80010192001c12d803d005a08e46fb8d9b088a16f401d925320aa0fec1328e970c1a3e14968905c807b014c2238083002a000400386131bee0af4248827b1e5651dc091816503aa00f46d74015800200746f680070002032412d80150472414c6cd40158106001c30980150392075200ac0830029001e00382f32586000400e8ded000f001c0208d6a808b2e8c5f74041a36600046b0400b851e099410b40078002032400380830076002c6fa806900823844068903b0216021c13491ff1c2a059413280451b71034670887ef1d22203491f813a8083002c0208df480d300ec0208e1100d2385422285bd0c1a31e43aa8e0d09220422034c36f24c501063f781831c1a01040a292d11c2901063f785730186372a005d1b3001500f62748b168017008c0058df71be615ac0a2400b80464be46f88df70ae20512003c001007a001c3f7800b1b4a01a420687ef000e002c66a844724160344020806f1c19010670880411c2903463f7800700160342034c7ef000e002c0008df48017002c20690fd0b4e4afc00b801b273e054c0879070801700046cd80010016335422382f91be237cc0208df6801744d40059132800f0004003803d804637d44498da4800f00040648007007a01a41fd80db014219a415a40db8fde0004223920b1bea3d7c24e85a9030901be1c1818680d337d42068da506de098c85c8bf7047217445d0403d81b6001c3f78001019200f41db83fb087e181c00080c90fde3354223806f2172071c2dd91ed07a642342e885cd025e377c6f9822f047215ac1d2871f04f209fc07c8bbc807b00f46d18d9904720964034403d99aa01bc57f8ddf007a37ca06dc0070fde060c97c80e0800f001c06d8da51c2a38340208e1081b7001c8d980011bee366c6f980db08ae000420240078fde001c06840e1800244d471040d1a26a3692003c443000e0fec1f880152806169c95f84f92921005600091351b35001e00391b30002029c00a81991b35005605381631fa20742003d3ab000246cc6ef8df1029a36ba000c01d002a358c068800701d2000420880e081d30054748880d08ae15ac6b440e1888a183489b85bd1d2e00e404380d984ca49da068c007003a00549688d62800f00540038d6c8003000400a800f1aad02de6e6947b1c25005600a926d25ae000400a800f003a100c00380c11c5211544088f49016d02be4369049007216bc753912b031d001e0038001015e003c06c4007800e18fc0008403002a3f2400e80a7001e034206ccd6b034e355a003c00128721c6400340d182623672003c001015e50e4007800701a235ac6b38d57022e00346b440d1800202bca1c8007003a358c0578001001e50e40038d5704de32ec6b38d59252e023c6b44007803a003c7e48d9d080618fc0984001800200740038d628003001c0118d6d015e000400380d1197e356c07a81131abe03a46b4856d01b203846ab40f5800e00046ad80d10c261fbc22a931707f603d46b44113815e205c3cf92f91ad215b406c8cd31aae356422383ca81eb064c42240e9a5f2034606880070002356c0578d6724ea20344038573014e35a426f80d919b2355a068c0070002356c0578d6724ea203474883e501a20fec0e1886d06e6355a068c0070002356c0578d6724ea203474880d101d2355c74681dd227d03a600081e68017098400540d1815e000405380071ace356c6af9275028e15cc40a88170f6e1e7c7db81651122355c046c26f1edd000601180071ada000400386130fde03440af8cbf0119038622382f881a300040c0800700020b8c032c1c91ad1009e30382610169002e303802100ae094c86592bc800302bc00380011ace01940508d5704de002c6b4923f252e20340138d5880cb001c1f281c31ad2010606d923e804f3a440eb913e8017184c3f7808e8003) (ReplayFast.packedGroup 6 0x39c2025c0011cb501260008d30808b0004719403d800235c201cc0011bf100760008dee802700046ea400b80023442003cd9f0003001c0058001083a004c00e90b9227a00f4976401d800e008c00e83368027007400980070046369a00ec001083a001c005801d009a44f401c90b90083354c01ec5d1008500e600080290081007600080390052002c01e841d0026001c30987ef0126039c1c38457003a203c40a8ded1b3a00646818d071f3e1edc0238d53022208c411f860724f2378403c82611b6209440a1851106fa01d46fe40398002001c30987ef08a644f401c82091b7a04946ec403d8002107400386130fde00f40268153008a111c85c920b0b7612741708607211a17446a94045800200a4144803c8083028c7f7403d800200a400980070c261fbc01180e7003a36740768dfd0ada4c5c406880721ba4caa01cc0131b2d006666a8d08802b05b40204013802a004c0d68083000e008c00080a303720cda00ac00100260064a348015007206b40418288807300746fe4015800244f401e8013003a001c30987ef0126342493a8039102a009c3db8014807b004c00c946904de00740d680830002028c01e81b91bf900f60d680a3000e008c2bd857714ba0eac53a8a6b057e4bd200cc0130002114c026913d082637642b68171262e1c7c40a880d10de201c9f3803c8027012400980e70002104c00380231b9a37246de826f0089001e0038019001e3694000805d227a012a02ec00705e5012e02e804b000e0004708946905610176000804b0052001c00c80e7001e386420a91b11c9a09bc02680d5008a392a025c0071bb5011603880008033001c0058df4800f001c00580010032003c014801d008a36546cb81d51b3a4c5c8d8880f2672369a022c0070032000401488190096011402e82ef28f5017600080e723623732022c07f078217d40b5805d262e15b40b89469101e20346eb8f471d224d2c2cc81af011236ac9f480451b9d01760008029034e36f2025c01d000237646fe91b10311011612b81de807b191c0ed85448033001c00580011be6004c6e08dd1262e007440a880d1bda21bc8d88df7003207246cd4007800200a489e80e7000e00f4007800b0882024c00e8d9d00720b4c02240078092004c01e88190096001c2cc91e307f615ec02e800104c6294452985d524cd017600e8dd30af60eac8de8577101e293c53a87eb250a0d7c321404b803a000489e825b1ba501260098001227a039a01ec001227a00f2022c00b066e00746e98ded001e069c6ce403d80161162006c25f1eb9002e02580450002002c011803d001a011c02e840f1e821244708834d009101760058023008a0bca006c01d0019012e00e800b008a0004011913d1bfd00f6022800b004600047df8e0c801b0114006800b0c7e00f40604049818a48fa022c03d000200a40738453003a096c7df8093008a37f498b8049101d01160008029003a00346ce806b0016011c5f8841b1a124b540ce8fed1d1221ec889400d807a00340228001046a08b401c400d803a002c0118001001a08d2022c0010052039c01ec0012362002a01ccac1003a36c2005c0011f7e002a006c0010052039c6e98de1284637fa005c00b0126000487f800c802b374c0468de0801b002c00e8e01003a002c6ff800b003a09146e9400b8002003487f80130016372a006c00121fe004c0058e15000e004c005800d024a3842006c00d002700a4000400b8016003605180e30001002e00580070602054422b400b8002002c05180e28017001c0058e0f1b8e0494705400b84b60a74000840f0ae2115c40688071b9a384c10b8265033d001e89e8001800e00040058d60800f001c005845a800f002c0068d6718f2004c00a800b1ad2355c00080c9000e35b403e8815101a21bc00c400d8026005400580010192355c6b484df0aca001c0068d6d247e203430684450eaa16f405887e680333a441194015a862004c0058d571976000406480071ace006422b880f101a3e7c7a38e91002a102c43680c3004200e46ad808715823e1c1328d591abe0c447c240158016359c00a8019801632ec2b980d6802b004c0058d6d1aae00040648457101a3a4406e8ea68027224c00592c500ca35b2005c015201e00f40098015003a002c6ce8dfd1bf600eca3d92eb01ce203474891ff28d636c2005c00b002a1f9c01c8417088a0fc474b85bd007a000406480070c260114025805d1a2a2c3c114801880bb1d5424887e7007211142de811a8097005420b800b1d2e11141f880450eaa12442de8013000203240038cdd1b4208a42b284df247e096c11c8815101a1edc40380f3051d011600580150fce00e422285bd007a004c00080c9000e34746d1822904b6006611c80d920a9004e0058015003a224c68281ab000e0004064801d00160054449825b078e37ea005c015007a0004064801d000e184c0058013009605d46ce4013802a3cdc0038001019200f400580130c26011400c801500020324003856504b60d72022c0070002032401e800b002602846d38e0f0076096c11c923f016e205440688110f6e3a447a48295021601741cd816501d607ac09f80c680332c3c9318da08027368c9498e12801700740058e01000e17d401e8001019200746fe801504b600b411c80451bf610ec20b8f5f0902163c1ee92272212))) (q (q (ReplayFast.packedGroup 6 0x1c4a2e8078813b0194002808d002609bc041809f003e019c27a80a300f2529c3ba87b7038e056422780b104b20e8c03f80a1018e02e403e8247013a08c4209944d0279028e00f806701064f8c0c040a180ca0c74009808300f20e8c0b880c4813f028c01480a0813b0e548a082808123184c0d68503077a0ee47f1407f8472031a02fc4f90dce06c202ad3dd052e4a0201ec2c1059a01541244027807a004a00fc01f00ca009c0bb811d00be004c01e8773107a0302013c01f00ca009c03c817100be03044208777294e004a013c05f004e09bc009402780e2017c281807f0bea021c00580af002600a4013807d02f602c2047d29300f901fe00f806509be017c03f871f0ace023c04386f90c9621a44358f9f02061f3441e883921920f14060853f0e921d2c34a8179092e0b9c0d9408f803e01942b3805f0e3e192c435883d107203040b293f101624a040094073a6721dba01ec26f207644fc85f803d0052052a02fc0050119015e1ff83d4803f023c03c8057003e4f340389129283e033a00fc08f003e021c961801d000a023403c87730f3a1dbc3c58f9f0aea0f040498089279a01c406f84e502ce14449278355079a0704289846b08d217ec33d832280af023c03c85750162051c37e802d0ede1dcc7cf87dd0f3a144c26e84e500e202cc009825901a900b6002808d002640ec75480ce803f023c00f802d00720074002808d268e002c057807920a25034214842b0b1e40542d486130a0601fc9cc885b10c2517c41c84e500e24f3418c80d301621bbc38d83ec805b0074244802d268e002c0578083227a127c90f91250816027c02b904907c2172480a85c709ae43b4126872705b5007e039807d01221394038800b015e023c03c805f0072127c04e9133082205940cd805721c6007c08590ed0da202c43b784d7028e3e7c28b405f80e601f4047809109c200140468093011201e429983ff25a60ffc017803b0ec61dbc3fb805f24c23a5491892b701de09c4875407381221394038808f000a023403c8083002601cc05e4091800a023400981370122033e03e913d0071023e00280af019e00a403e80d707fe023c01c40d780261db404640cf803a001406780d7011a4a4c00940d7a586021a067c02900f9025e2448096817b02f405840b5a51a02d2061c58109ea12148878eb127363ec41a740c189be4bca052c641244501ee38783de80bb05bc85340458fd220b407883d6805b00dc00e4009a05a0e8c9a940058046021c0168009000a00a403e80830142004c2bf841704721224086940d09b617542ee8a3e805b0024014802d000a020c0388065014201f48ff876f1e8e1c640338013281a163ca2a402d801251ac002400980f20024011802d010e004c038816701cd00260418045014a008c0048087002601f412d8239279a02c413183a306e101161618004805b019c004844903c60012004c045010601e4032806702e200b40d18009013e01ea004c07900ce00b406f807100b215a426f8171000a0f3c43a81f91fba017441681c10f16144496582e524521a6c004830b24ad00b6057800b0046021c03c8005091200dc05980c100fa4b3490b876f09223e7c06b8ffd01620c540aa8f65019e03ac157802d20c61a341fd85a107c103060118087000a08b40588ffd1f3e0172022d00f000900361b381ee800b00340148005004600740098087015e01f404780c0800b00340148023021a020c00e80650026021c03e80a10e32019c37c804500e247fc3b78f9f0f4243247d38467027e032c153859904b608e4002404580ce008c04386f9005201f4009804501620ef412e9028808b053c03380870df2043413380d30b3208e45508a9d0bb2290a006c01d00460114006808700264b44060d01b0071011604180a300fa02bc0058140801b008c03c8065008a4b343b78f470182021c00680b081830114060803b078201fc032808700f2019c86f84df0ede3e7c3e685f301863f3c03840c39e8e02bc00580b504ae44ea060c079090a140c01d80590782020c04f8065010e024c060810b0ade1dcc41e931d034601c45148a2d10164d642fb85f909220efc34a859514663ce4265905b007101160118044817b04440aa826701c101ee2c1831714590116022807d00ce019403c808700ba3d1c009859928a901760b8876f1076453488680bd00710116041848500ba030c04181a3008a01f40888819145201ec20e8a2680f70fec1e8807b0bb228ba061c083090a01740d18045103228c202ec0c300f90116022805c81c713d40d840e1816605548e0915d06220384959868503f63eb41ca80e281cf050c7e7882f068502e652480b9148d038e805812081c302cc0aa831122ba2a3c16a82cf0269037e0a18070808b059c02240dd888e037a06dc56f26690276968809c81b313dc1f740d789fa119206ac14701f502d698e80b481a30a940be40c982ca3e340a5405d82960172063c3a304b20a2a05cd2f5071202e2022c171008903165118fcb14b1030e27a81a8818305940b38f8d00e10006000823a817700047e040b780023342058c0011bc502be0008d0c81270004685408d80023822044c0011a1d021e0008e0680fb00046b2407980023712038c0011b6501be0008e5c80d7000472f406980023962033c0011c0501960008e0480bb0004723404d8002) (ReplayFast.packedGroup 6 0x430c2ac817f09a9007e01580010322007a016c02b0afe0004362803b0322112c962802d0d0e13e402f86e70e4e42649588669020a3bdc15f85c51ee100b6015800107261b1401d8032802f0004362802b089600b403384ef235a1b9c3968f73002e10ec277844b235a00ec06c8481224201741f181bd1ffd00ce3968f73072e005c01091c920ad00b60398066803f014c7b9872d09f2022a000c57d00ce00ac2bf907309f200ec0c8889901b200b43348097005602340c8802b0afa15fc0168669002641cc01d88990ab6128424f849109ba1c5c859807d035a024c044803900e200741e1803f005e0ffc1f5906f0fee1ff43c587dd06aa1dac2fe85fb021a007c00682390efa02c400080630dfa00941d280ab08e60d02016c013216601f411c802b032215fc2ad84a1093e011409f8033005a0b2c02384bb097a0682023c13f0afa06442bf855b09421c5c44c803b273a0d9c000402d808a011c0c8857f0ab6128444c803b0059011e09f857d0afe1c5c08c939d07620002019c1910afe226401d90b30896526c019811905ee4e72022c57d032215fc2ad84a120e613e444c90b30076112c022949b00660bfc17b81fe808b2f2c5898bd70e6e2f5439d873f17a62eec3528d34807700ac859819105420aec16282c70d160a8c6788a770e5a012405b857f048608e45b78bcb176a2f5c08f873f0e6e2c4c5dd8bd506c20ed2019c1e905ad00b62258ef68057008c0c8857f11323f4c4468a3b004201447e68a8704c60d141a880fd2739004613d90ad0132008402791e902660692001c07d000e00c405780050016000c01680b1001e098405a400380fa001c001848500cd000e03e802b00e2037c2b48169006602340408089012601f40038467005a045481f882d1062000c00880ad0f12201c7ce87ed09ce049c9ae85fb09121b6c00e87d507ae166c3f0403380fa001c0198004806b039c038402d805a1214003807c805b00b403340338046003c018c489003900b6016807c805700ac032402d800a001c0a38467008e009400983a3083a3b5c118802b00ca045401d883480570014023841d1dae002c01982c9265221ec11f91130069009612c8012800f00b40028007004601b2003c025000e0014014802b02c602cc0198111019a0a9c03380b1002601e41d1806104b2019437e8358805700a403c80250056055c038402b8026001c058802500ea096409f802b0f3201fc032402b8f1201dc0028047000e00940198075016204fc0328169220e00c4054802b008a1e943ce8084808b04440028047008901de016801c80eb00b4002807385c601b6007801c808b454c01ec1f522364842003c025005a0014057801d0016003c303826104a205840aa8071000e10741be8067000a00a403c80650ad202342728111005a0074018800f0112024c012813f008e3b5c2ee84d709224d6440385d900ea0112003c025005a00740b0815500e20014007860704c20944a36811100660014016801d001600a403c80af008e0df46a9837b04821074826806501ca001c1dd816901ed0096016801d21b602a40128f21000a011c01982c901fe004c014800f007a019c08880cb054e01e4005807101be181c03980b104b20e8c0368221025101ce1568fd700ed01b61818073027100f60148079000a003c0148f2121b602a4171802500160194038803d0f121e6403680b1017601fe0b4808480db181c130918b01a100f60b484e90c0e441c09580bb0606247a01ac073261900b601e802d006a106c1ee83e1084a10ac20d8005005200d4036858f21fe011c03c800b0026021c12d8083011a01cc88485f50136216c0b2807f032e037c7ce807080ff0014005807e8107001403680350016011c13d90ef032a080203fc047220901ce023827704e60dea01ecfbf00cd00b67df80050052011c7a78419020e108c2ee94170832041c25084d6800f0eac0094005800a001a00dc079003601f4016876100263a8c01c402d803601f400980a7001e00f441b8239004600b412c80b1075608e43fa83c1011a002c01c80b507fe488c75180710ec61da41aa87b703d900f611c825704c202c401c83a30f663a8a01dc7b7052900b6a368a3904860bdc1d58a48804f02fc0df401b888e014c007807d03ca099400d82610162004c053807900fe02543da81650f3a492c2b4913500c9006e007801b001e079441b82730026029c89a8053088e025403c8cd5004e00f41154027816a04b4058814704b2283200dc83703ca0994223805319aa008c303807d04a6006c8998013014e01e403280dd012a15a405a81650162492c937807e801b09840ad946d0019007e234846b0ebd001600f8013004e0014046803b01060074039802c807700ec03240839f7e004c0138005011e023200fc01f00cd00ee00f803b00ce403c00e403b800a023401383c1013a00ec2fa880b013e02742998027003e020c0338071090a0324085930f02ae3e343b7810101ca1fac855931d05ea50f475c409f803e027c03380c300e1027e01385f5083e0276009801f013a019c7df807c813b009c002801f011a019c03e801d21ba00a4038807909d20ae203dc60701c5009e00f8067010e009c2bd807b004e00140468013014600b43ba87b700f209bc7b780b0804f020c04f801f00ce1c64002808d00ca02740138773107a)) (q (ReplayFast.packedGroup 5 0x16bc005800100c9002e000802b005a137c2b3871f251209940228073007a00545f28026800b00140334009800a1044029849100a216bc0008009009601ac03780690ace1c7c2fa84df0369002600080090cd2003c208805309460144086802900fa00ac016801d281a172c2e484db007e00f40659299295a08e41954009801e00c2002cf3700fe05740168003003201442c08eb1273612142dd8211053e0f4a001c013001601e40018239002e019c00892c3010e096c002808d00124144a0680b10852163c31e910900e2216c0408acc800b005c00892c3010e019c005807900060164053803b00360014048401b802e0044961808700ce002c03c800300b2029c02380330c1a0084127805d00ee059401a4017a01e0046005801d001e01e400d843f00063a8c3b088070ed220fc011808d00220194242801701b64fdc038401b8006003602c801b00cd002e1f2800b001a0074007843f02ba00042428581021a3ac47b193e30a5200bc17a93e4801b403c005c013001a00a403e8001021a020c0268023011a0074005806500ce0ffc11c860700aa095c01280630162056c03a92af00da010c2b3871f010a2c645e18bd1097e4f145e4850d17b502162f185d905a23214a41855080ab0034041804d0002008c046806700ca00a403e8239003a0ffc021871f00aa021413092af174e178c5fc40858ace00a403e80b1250241f444f40558ace04fc0ad805501610136007804c81070034309807f801e0072006c02900fa0004009806500ce08e4961808704b61224a06810d0b1e4184812885f027e1e8ca5880ca800b003400240198032001200dc01b000901de107800480eb2ab4002407396520012036c2510009018ea36800480c342e4002405f9f22001202eca0f0009015e941800480a7482c002400f801e0012028c8a10009013e89a800480934b3c0024047a15a0012022cf2b000900fe9228004807b490c002403b889a0012019c27b000900be0c58004805b111c002402b80a60012013c62904aa009c3a0873b0e8e31da013c0270e7e1d1465b402798e61cdc63a401f804e001200bc71f0ade4d72008c2e30009003613d90ad00220264010804f0c7a4cda000c005003e00b401590b300fa0004036801d002600e41ff8607001a009412b80b104a21cb427c83391d46124410e400d803e00e401680170056023400e8013216601f40368001072606441ff8239078215fc362803b08963b24994810d00e2003404084e501620e9401787f10fd21edc3fa87c9014a0a32017c23907fe00bc02b90430b1e119c01e91b70066488a01ec7f70ff61e843db803d031a0a32019c5af0922) (q (ReplayFast.packedGroup 2 0x1400e800f001210fc0168485000e029c03d801e80130024028804f000a0074007802b008201f2004c001000a003400e4005800200ac01680030032103401b806100be1704141940d00fa029c2e585c700ae28fc54090ed00b6282a000c049011a10440288009000246cc02185cd0ba2001400980530922) (ReplayFast.packedGroup 0 0x180390002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32997 : (runProg 6 (evenMask 217) (s32997,get4 s32997 0) p32997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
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
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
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
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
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
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h6 h8 h18 h38 h39 h56 h64 h70 h74 h85 h88 h104 h108 h116 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32997 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3660,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z894 18),(R Z4720 u56 56),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1825,Z5492,Z1825,Z1825⟩,⟨(R u101 Z2729 101),(R (R Z7007 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3859,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1199 u88 88),(R (R Z4864 u8 8) u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2154 108),Z5773,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4180,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1430 91),Z5068,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2325,(R (R Z6064 u6 6) u70 70),Z2325,Z2325⟩,Z3183⟩,⟨⟨Z749,Z4484,Z749,Z749⟩,⟨(R u27 Z1565 27),Z5245,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2474 108),(R Z6823 u88 88),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),(R Z4766 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1885 37),(R Z5594 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2781,Z7134,Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z3890,(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4899 u8 8) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2203 108),Z5841,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z630,Z4272,Z630,Z630⟩,⟨Z1502,(R Z5098 u56 56),Z1502,Z1502⟩,⟨Z2371,(R (R Z6084 u6 6) u70 70),Z2371,Z2371⟩,(R u64 Z3220 64)⟩,⟨⟨Z771,Z4548,Z771,Z771⟩,⟨Z1617,Z5317,Z1617,Z1617⟩,⟨(R u116 Z2570 116),(R (R Z6895 u6 6) u70 70),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3757,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1035 116),(R Z4796 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1957 u70 70) u104 104),Z5671,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2819,Z7447,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z499 74),(R Z4028 u8 8),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1381 91),Z4934,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2261 108),Z5970,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z674,Z4340,Z674,Z674⟩,⟨Z1526,Z5131,Z1526,Z1526⟩,⟨(R Z2404 u39 39),(R Z6456 u88 88),(R Z2404 u39 39),(R Z2404 u39 39)⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z801 u8 8),Z4612,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5379,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2630 116),(R (R Z6936 u6 6) u70 70),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3569⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3814,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1130 85),(R Z4827 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u121 Z2093 121),(R Z5721 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2856,(R Z7673 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z554 91),(R Z4108 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),Z5000,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2281 37),(R (R Z6032 u6 6) u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z716 74),Z4420,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1542,Z5181,Z1542,Z1542⟩,⟨Z2434,(R (R Z6721 u6 6) u70 70),Z2434,Z2434⟩,Z3351⟩,⟨⟨Z819,Z4667,Z819,Z819⟩,⟨Z1762,Z5432,Z1762,Z1762⟩,⟨(R u116 Z2691 116),(R (R Z6983 u6 6) u70 70),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z903 18),(R Z4741 u8 8),(R u18 Z903 18),(R u18 Z903 18)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5508,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u101 Z2738 101),(R (R (R Z7014 u6 6) u70 70) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3863,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1212,(R Z4869 u8 8),Z1212,Z1212⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z5783 u56 56),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z602 74),Z4212,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1470,Z5075,Z1470,Z1470⟩,⟨Z2342,(R (R Z6068 u6 6) u70 70),Z2342,Z2342⟩,Z3201⟩,⟨⟨Z754,(R Z4500 u56 56),Z754,Z754⟩,⟨(R u91 Z1584 91),Z5256,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2516 121),Z6842,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z979 91),(R Z4775 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1891 101),(R Z5604 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2794,Z7170,Z2794,Z2794⟩⟩,⟨⟨Z406,(R Z3980 u8 8),Z406,Z406⟩,⟨(R u18 Z1322 18),Z4907,(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨Z2222,Z5850,Z2222,Z2222⟩,(R u121 Z2975 121)⟩,⟨⟨Z643,Z4288,Z643,Z643⟩,⟨Z1507,Z5103,Z1507,Z1507⟩,⟨Z2377,(R (R Z6092 u6 6) u70 70),Z2377,Z2377⟩,Z3257⟩,⟨⟨Z775,Z4564,Z775,Z775⟩,⟨(R u64 Z1624 64),Z5327,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u116 Z2581 116),(R (R Z6917 u6 6) u70 70),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3776,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1073 85),(R Z4802 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1998 101),Z5690,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2829 u39 39) u56 56),Z7474,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4040 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1385 91),Z4959,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2265 108),Z5992,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4360,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨Z1530,Z5135,Z1530,Z1530⟩,⟨Z2415,Z6511,Z2415,Z2415⟩,(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨Z807,Z4628,Z807,Z807⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5389,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2675 116),(R (R Z6941 u6 6) u70 70),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3575⟩⟩,⟨⟨⟨Z172,Z3820,Z172,Z172⟩,⟨Z1155,(R Z4838 u8 8),Z1155,Z1155⟩,⟨Z2122,Z5737,Z2122,Z2122⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z7695,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z560,Z4124,Z560,Z560⟩,⟨(R u27 Z1402 27),Z5020,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2291 37),(R (R Z6042 u6 6) u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z728,Z4436,Z728,Z728⟩,⟨Z1546,(R Z5189 u56 56),Z1546,Z1546⟩,⟨Z2439,(R (R Z6726 u6 6) u70 70),Z2439,Z2439⟩,Z3357⟩,⟨⟨Z823,(R Z4680 u56 56),Z823,Z823⟩,⟨Z1775,(R Z5450 u56 56),Z1775,Z1775⟩,⟨(R u116 Z2695 116),(R (R Z6989 u6 6) u70 70),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u18 Z909 18),(R Z4756 u8 8),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5535,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7028 u6 6) u70 70),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z335,Z3874,Z335,Z335⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4879 u8 8) u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2170,Z5796,Z2170,Z2170⟩,(R u57 Z2947 57)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4232,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u85 Z1481 85),Z5083,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2351 u38 38),(R (R (R Z6072 u6 6) u70 70) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3205 u128 128)⟩,⟨⟨Z759,Z4516,Z759,Z759⟩,⟨(R u91 Z1591 91),Z5276,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u18 Z2548 18),(R Z6858 u104 104),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3456⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3745,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z989,(R (R Z4780 u8 8) u56 56),Z989,Z989⟩,⟨(R u101 Z1896 101),Z5640,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2799,Z7356,Z2799,Z2799⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3996 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1355 u82 82),Z4914,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2253 108),(R Z5869 u56 56),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z656,Z4304,Z656,Z656⟩,⟨Z1512,Z5112,Z1512,Z1512⟩,⟨Z2381,(R Z6262 u104 104),Z2381,Z2381⟩,(R Z3262 u128 128)⟩,⟨⟨Z780,Z4580,Z780,Z780⟩,⟨Z1644,Z5357,Z1644,Z1644⟩,⟨(R Z2615 u52 52),(R (R Z6923 u6 6) u70 70),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3787,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4807 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),Z5699,(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,⟨Z2837,(R Z7643 u88 88),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z511 74),Z4060,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1390 91),Z4989,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2269 108),(R Z5998 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z700,Z4384,Z700,Z700⟩,⟨Z1534,Z5151,Z1534,Z1534⟩,⟨Z2425,(R Z6570 u104 104),Z2425,Z2425⟩,Z3317⟩,⟨⟨Z811,Z4648,Z811,Z811⟩,⟨Z1726,Z5402,Z1726,Z1726⟩,⟨(R u116 Z2680 116),(R (R (R Z6972 u6 6) u70 70) u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3589⟩⟩,⟨⟨⟨Z185,Z3830,Z185,Z185⟩,⟨Z1167,(R Z4847 u8 8),Z1167,Z1167⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z5749 u56 56),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2917 57),(R Z7745 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z586 u10 10),Z4148,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1422 91),Z5048,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2307 101),(R (R (R Z6054 u6 6) u70 70) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3158⟩,⟨⟨Z733,Z4452,Z733,Z733⟩,⟨Z1551,Z5212,Z1551,Z1551⟩,⟨(R u64 Z2449 64),(R Z6771 u104 104),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3385⟩,⟨⟨Z828,(R Z4696 u56 56),Z828,Z828⟩,⟨Z1812,Z5458,Z1812,Z1812⟩,⟨(R u116 Z2699 116),(R (R Z6995 u6 6) u70 70),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z947 27),(R Z4761 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u108 Z1859 108),Z5590,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7079,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z350 u69 69),Z3881,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4887 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2195 u44 44),(R Z5819 u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u108 Z610 108),Z4252,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u85 Z1493 85),Z5087,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2359,(R (R Z6080 u6 6) u70 70),Z2359,Z2359⟩,(R Z3210 u128 128)⟩,⟨⟨Z765,Z4532,Z765,Z765⟩,⟨(R u91 Z1598 91),Z5296,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u18 Z2560 18),(R (R Z6890 u6 6) u70 70),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3469⟩⟩,⟨⟨⟨Z88,Z3750,Z88,Z88⟩,⟨(R u18 Z1001 18),(R Z4784 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5650,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2803,(R (R Z7426 u88 88) u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z450 65),(R Z4012 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1377 27),Z4918,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2257 108),(R (R Z5953 u6 6) u70 70),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z2998⟩,⟨⟨(R Z668 u69 69),Z4320,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1519,Z5122,Z1519,Z1519⟩,⟨Z2392,Z6312,Z2392,Z2392⟩,(R u64 Z3268 64)⟩,⟨⟨Z789,Z4596,Z789,Z789⟩,⟨(R (R Z1656 u88 88) u128 128),Z5366,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u116 Z2621 116),(R (R Z6929 u6 6) u70 70),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3551⟩⟩,⟨⟨⟨Z141,Z3805,Z141,Z141⟩,⟨(R u18 Z1106 18),(R Z4815 u8 8),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5708,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2850,(R (R Z7661 u88 88) u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u27 Z529 27),Z4084,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1394,Z4995,Z1394,Z1394⟩,⟨(R u108 Z2274 108),Z6022,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z707,Z4404,Z707,Z707⟩,⟨Z1538,(R Z5174 u56 56),Z1538,Z1538⟩,⟨Z2430,(R (R Z6715 u6 6) u70 70),Z2430,Z2430⟩,Z3331⟩,⟨⟨Z815,(R Z4659 u56 56),Z815,Z815⟩,⟨Z1755,Z5415,Z1755,Z1755⟩,⟨(R u116 Z2686 116),(R (R (R Z6977 u6 6) u70 70) u88 88),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3596⟩⟩,⟨⟨⟨Z191,Z3840,Z191,Z191⟩,⟨(R u85 Z1189 85),(R (R Z4855 u8 8) u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z5755,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z2928 57),(R Z7803 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4164,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1426 91),Z5060,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2316 101),(R (R Z6060 u6 6) u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u64 Z3172 64)⟩,⟨⟨Z742,Z4468,Z742,Z742⟩,⟨(R u27 Z1558 27),Z5235,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2457 u44 44),Z6784,(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3401⟩,⟨⟨(R u65 Z872 65),(R Z4712 u56 56),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1817,Z5472,Z1817,Z1817⟩,⟨(R u37 Z2708 37),(R (R (R Z7001 u6 6) u70 70) u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z896 18),Z4724,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1831,(R Z5504 u56 56),Z1831,Z1831⟩,⟨(R u101 Z2732 101),(R (R (R Z7010 u6 6) u70 70) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨Z1202,(R Z4865 u8 8),Z1202,Z1202⟩,⟨(R u108 Z2155 108),Z5777,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2935 121)⟩,⟨⟨Z596,Z4184,Z596,Z596⟩,⟨Z1447,Z5070,Z1447,Z1447⟩,⟨Z2329,(R (R Z6065 u6 6) u70 70),Z2329,Z2329⟩,Z3192⟩,⟨⟨Z751,Z4488,Z751,Z751⟩,⟨(R u27 Z1566 27),Z5251,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2485 u104 104) u128 128),Z6829,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),(R Z4770 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z5595,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨Z2784,Z7142,Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z3891,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4900 u8 8) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2205 108),(R Z5847 u56 56),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z634,Z4276,Z634,Z634⟩,⟨Z1504,Z5100,Z1504,Z1504⟩,⟨Z2372,(R (R Z6089 u6 6) u70 70),Z2372,Z2372⟩,(R u64 Z3221 64)⟩,⟨⟨Z772,Z4552,Z772,Z772⟩,⟨Z1620,Z5320,Z1620,Z1620⟩,⟨Z2573,(R (R Z6896 u6 6) u70 70),Z2573,Z2573⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1036 u82 82) u88 88),(R Z4797 u8 8),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u101 Z1995 101),Z5684,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2821,Z7450,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z501 74),(R Z4032 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1382 91),Z4935,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2262 108),(R Z5982 u88 88),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z675,Z4344,Z675,Z675⟩,⟨Z1527,Z5132,Z1527,Z1527⟩,⟨(R Z2406 u39 39),Z6493,(R Z2406 u39 39),(R Z2406 u39 39)⟩,(R u64 Z3277 64)⟩,⟨⟨(R Z803 u8 8),Z4616,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5381,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2632,(R (R Z6937 u6 6) u70 70),Z2632,Z2632⟩,Z3570⟩⟩,⟨⟨⟨Z165,Z3816,Z165,Z165⟩,⟨(R (R (R Z1147 u70 70) u82 82) u88 88),(R Z4828 u8 8),(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨(R u121 Z2106 121),(R Z5734 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2857,(R Z7675 u88 88),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z555 91),Z4112,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),Z5014,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2284 37),(R (R Z6038 u6 6) u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z721 u70 70),Z4424,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1543,Z5184,Z1543,Z1543⟩,⟨Z2435,(R (R Z6722 u6 6) u70 70),Z2435,Z2435⟩,Z3352⟩,⟨⟨Z820,Z4668,Z820,Z820⟩,⟨Z1763,(R Z5439 u56 56),Z1763,Z1763⟩,⟨(R u116 Z2692 116),(R (R (R Z6984 u6 6) u70 70) u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3670,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u18 Z904 18),(R (R Z4747 u8 8) u56 56),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u108 Z1846 108),Z5516,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2740 101),(R (R Z7022 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z331,Z3864,Z331,Z331⟩,⟨(R Z1222 u8 8),(R Z4870 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z5784 u56 56),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z603 74),Z4220,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1473 u21 21),Z5076,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2345,(R (R (R Z6069 u6 6) u70 70) u104 104),Z2345,Z2345⟩,Z3202⟩,⟨⟨Z755,Z4504,Z755,Z755⟩,⟨(R u91 Z1585 91),Z5258,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),(R Z6848 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3443⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3724,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z980 91),(R Z4776 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1892 101),Z5616,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2795,Z7343,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z417 1),(R Z3984 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1330 u10 10),Z4908,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2250 108),Z5851,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z644,Z4292,Z644,Z644⟩,⟨Z1508,Z5105,Z1508,Z1508⟩,⟨Z2378,(R (R Z6094 u6 6) u70 70),Z2378,Z2378⟩,(R Z3258 u128 128)⟩,⟨⟨Z776,Z4568,Z776,Z776⟩,⟨(R u64 Z1626 64),Z5333,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2584,(R (R (R Z6920 u6 6) u70 70) u88 88),Z2584,Z2584⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3780,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1079 85),(R Z4803 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1999 101),Z5693,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z2830 u39 39) u56 56),Z7480,(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4044 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1387 91),(R Z4962 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2266 108),Z5993,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3052⟩,⟨⟨(R Z694 u10 10),Z4364,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1531,Z5138,Z1531,Z1531⟩,⟨Z2418,Z6534,Z2418,Z2418⟩,(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨Z808,(R Z4636 u56 56),Z808,Z808⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5399 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2677 116),(R (R Z6943 u6 6) u70 70),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3577⟩⟩,⟨⟨⟨Z174,Z3822,Z174,Z174⟩,⟨Z1156,(R Z4842 u8 8),Z1156,Z1156⟩,⟨Z2134,(R Z5739 u56 56),Z2134,Z2134⟩,⟨(R u57 Z2914 57),Z7735,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z565,Z4128,Z565,Z565⟩,⟨(R u27 Z1403 27),(R Z5038 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2294 37),(R (R Z6043 u6 6) u70 70),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z729,Z4440,Z729,Z729⟩,⟨Z1548,Z5190,Z1548,Z1548⟩,⟨(R u64 Z2443 64),(R (R Z6728 u6 6) u70 70),(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3359⟩,⟨⟨Z824,Z4684,Z824,Z824⟩,⟨(R Z1787 u39 39),Z5452,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u116 Z2696 116),(R (R Z6990 u6 6) u70 70),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z936,(R Z4757 u8 8),Z936,Z936⟩,⟨(R u108 Z1853 108),Z5550,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2753,(R (R Z7029 u6 6) u70 70),Z2753,Z2753⟩⟩,⟨⟨(R Z347 u69 69),Z3875,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4882 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2181,(R Z5798 u56 56),Z2181,Z2181⟩,(R u57 Z2948 57)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4240 u56 56),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u85 Z1482 85),(R Z5084 u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2353 u38 38),(R (R Z6077 u6 6) u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3206 u128 128)⟩,⟨⟨Z760,Z4520,Z760,Z760⟩,⟨(R u91 Z1592 91),Z5285,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u18 Z2551 18),(R (R Z6885 u6 6) u70 70),(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3460⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3746,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u18 Z990 18),(R Z4781 u8 8),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u101 Z1898 101),Z5641,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2800,(R Z7372 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4000 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1364 27),Z4915,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2254 108),(R Z5870 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z660,Z4308,Z660,Z660⟩,⟨Z1513,Z5115,Z1513,Z1513⟩,⟨Z2382,Z6276,Z2382,Z2382⟩,Z3263⟩,⟨⟨Z781,Z4584,Z781,Z781⟩,⟨(R Z1653 u88 88),Z5358,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2616 u52 52),(R (R (R Z6924 u6 6) u70 70) u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3789,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4809 u8 8) u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z5700,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨Z2839,(R Z7646 u88 88),Z2839,Z2839⟩⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,⟨(R u91 Z1391 91),Z4992,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2271 108),(R Z6000 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3105⟩,⟨⟨Z701,Z4388,Z701,Z701⟩,⟨Z1535,Z5156,Z1535,Z1535⟩,⟨Z2427,(R Z6572 u104 104),Z2427,Z2427⟩,Z3319⟩,⟨⟨Z812,Z4652,Z812,Z812⟩,⟨(R Z1734 u38 38),(R Z5412 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2682 116),(R (R (R Z6973 u6 6) u70 70) u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3591⟩⟩,⟨⟨⟨Z188,Z3833,Z188,Z188⟩,⟨(R u85 Z1186 85),(R Z4849 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2143 u10 10) u44 44),Z5750,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2919 57),Z7754,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4152,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1423 91),(R Z5052 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2310 101),(R (R (R Z6055 u6 6) u70 70) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u64 Z3160 64)⟩,⟨⟨Z735,(R Z4456 u56 56),Z735,Z735⟩,⟨Z1552,(R Z5218 u56 56),Z1552,Z1552⟩,⟨Z2450,Z6774,Z2450,Z2450⟩,Z3386⟩,⟨⟨Z829,Z4700,Z829,Z829⟩,⟨Z1813,(R Z5460 u56 56),Z1813,Z1813⟩,⟨Z2700,(R (R Z6996 u6 6) u70 70),Z2700,Z2700⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z953 27),(R Z4762 u8 8),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u116 Z1860 116),Z5591,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7109 u88 88),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z352 u69 69),Z3887,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4888 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2197 108),Z5829,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u108 Z611 108),Z4256,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1496,Z5092,Z1496,Z1496⟩,⟨Z2365,(R (R Z6081 u6 6) u70 70),Z2365,Z2365⟩,Z3211⟩,⟨⟨Z766,Z4536,Z766,Z766⟩,⟨Z1606,Z5300,Z1606,Z1606⟩,⟨(R u18 Z2561 18),(R (R Z6891 u6 6) u70 70),(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3752,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z1003 18),(R Z4788 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1936 101),Z5653,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2804,(R Z7428 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R u74 Z488 74),(R Z4016 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1378 91),Z4919,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2258 108),(R (R Z5954 u6 6) u70 70),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z669 u69 69),Z4328,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1520,(R Z5123 u56 56),Z1520,Z1520⟩,⟨Z2398,(R Z6318 u104 104),Z2398,Z2398⟩,(R u64 Z3270 64)⟩,⟨⟨Z790,Z4600,Z790,Z790⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5369 u56 56),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u116 Z2623 116),(R (R Z6930 u6 6) u70 70),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3563⟩⟩,⟨⟨⟨Z161,Z3810,Z161,Z161⟩,⟨(R u18 Z1108 18),(R Z4818 u8 8),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u57 Z2067 57),Z5710,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2853,(R (R Z7662 u88 88) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u27 Z531 27),Z4088,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1395 27),Z4996,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2275 108),(R (R Z6029 u6 6) u70 70),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z709 74),(R Z4408 u56 56),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1539,Z5176,Z1539,Z1539⟩,⟨Z2431,(R (R Z6716 u6 6) u70 70),Z2431,Z2431⟩,Z3337⟩,⟨⟨Z816,(R Z4660 u56 56),Z816,Z816⟩,⟨Z1759,Z5417,Z1759,Z1759⟩,⟨(R u116 Z2687 116),(R (R (R Z6979 u6 6) u70 70) u88 88),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3598⟩⟩,⟨⟨⟨Z192,Z3841,Z192,Z192⟩,⟨(R u85 Z1190 85),(R Z4857 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2148,Z5760,Z2148,Z2148⟩,⟨(R u57 Z2929 57),Z7834,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4168,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1427 91),Z5061,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2317 101),(R (R Z6061 u6 6) u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u64 Z3173 64)⟩,⟨⟨Z744,Z4472,Z744,Z744⟩,⟨(R u27 Z1559 27),Z5240,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2462 108),Z6787,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3403⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4715 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1818,Z5474,Z1818,Z1818⟩,⟨(R u37 Z2712 37),(R (R Z7003 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u18 Z898 18),Z4728,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5505 u56 56),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u101 Z2734 101),(R (R (R Z7011 u6 6) u70 70) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3861,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1203,(R Z4866 u8 8),Z1203,Z1203⟩,⟨(R u108 (R u74 Z2156 74) 108),Z5778,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u108 Z598 108),Z4188,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1468 u21 21),Z5071,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2335,(R (R Z6066 u6 6) u70 70),Z2335,Z2335⟩,Z3193⟩,⟨⟨Z752,Z4492,Z752,Z752⟩,⟨(R u27 Z1570 27),Z5252,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2490 57),Z6830,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z973 91),(R Z4773 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1889 101),Z5596,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2790,Z7143,Z2790,Z2790⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3930,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4904,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2207,(R Z5848 u56 56),Z2207,Z2207⟩,(R u121 Z2973 121)⟩,⟨⟨Z640,Z4280,Z640,Z640⟩,⟨Z1505,Z5101,Z1505,Z1505⟩,⟨Z2374,(R (R Z6090 u6 6) u70 70),Z2374,Z2374⟩,Z3251⟩,⟨⟨Z773,Z4556,Z773,Z773⟩,⟨(R u64 Z1621 64),(R Z5323 u56 56),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u116 Z2578 116),(R (R Z6898 u6 6) u70 70),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1069 85),(R Z4798 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1996 101),Z5688,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2824,(R Z7462 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4035 u8 8) u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1383 91),Z4940,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2263 108),Z5989,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z681,Z4348,Z681,Z681⟩,⟨Z1528,Z5133,Z1528,Z1528⟩,⟨(R Z2407 u39 39),Z6494,(R Z2407 u39 39),(R Z2407 u39 39)⟩,(R u64 Z3280 64)⟩,⟨⟨Z805,Z4620,Z805,Z805⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5383,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2646,(R (R (R Z6938 u6 6) u70 70) u104 104),Z2646,Z2646⟩,Z3572⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3817,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1148,(R Z4831 u8 8),Z1148,Z1148⟩,⟨Z2112,Z5735,Z2112,Z2112⟩,⟨Z2858,Z7688,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z557 91),Z4116,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),(R Z5017 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2285 37),(R (R Z6040 u6 6) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z724,Z4428,Z724,Z724⟩,⟨Z1544,Z5185,Z1544,Z1544⟩,⟨Z2437,(R (R (R Z6723 u6 6) u70 70) u104 104),Z2437,Z2437⟩,Z3353⟩,⟨⟨Z821,Z4672,Z821,Z821⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R u116 Z2693 116),(R (R Z6986 u6 6) u70 70),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3689,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u18 Z905 18),(R Z4753 u8 8),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u116 Z1847 116),Z5518,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7024 u6 6) u70 70),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z332,Z3866,Z332,Z332⟩,⟨(R Z1223 u56 56),(R Z4874 u8 8),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2160,(R Z5785 u56 56),Z2160,Z2160⟩,(R u121 Z2945 121)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4224,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u85 Z1475 85),Z5079,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2348,(R (R (R Z6070 u6 6) u70 70) u104 104),Z2348,Z2348⟩,Z3203⟩,⟨⟨Z757,Z4508,Z757,Z757⟩,⟨(R u91 Z1586 91),Z5259,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,Z6850,Z2537,Z2537⟩,Z3445⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3742,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u91 Z982 91),(R Z4777 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1894 101),(R Z5634 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2797,Z7347,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z424 1),(R Z3988 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u74 Z1345 74),Z4909,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2251 108),Z5852,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z647,Z4296,Z647,Z647⟩,⟨Z1510,Z5108,Z1510,Z1510⟩,⟨Z2379,(R (R Z6096 u6 6) u70 70),Z2379,Z2379⟩,(R Z3259 u128 128)⟩,⟨⟨Z777,Z4572,Z777,Z777⟩,⟨Z1627,Z5340,Z1627,Z1627⟩,⟨(R Z2592 u82 82),(R (R Z6921 u6 6) u70 70),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3784,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4804 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z2000 101),Z5695,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z2831 u39 39) u56 56),Z7486,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4048 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1388 91),Z4979,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2267 108),Z5994,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4368,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨Z1532,(R Z5144 u56 56),Z1532,Z1532⟩,⟨Z2420,Z6536,Z2420,Z2420⟩,(R u64 (R Z3289 u56 56) 64)⟩,⟨⟨Z809,Z4640,Z809,Z809⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5400,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2678 116),(R (R Z6944 u6 6) u70 70),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3578⟩⟩,⟨⟨⟨Z180,Z3823,Z180,Z180⟩,⟨Z1157,(R (R Z4845 u8 8) u56 56),Z1157,Z1157⟩,⟨(R Z2138 u44 44),(R Z5747 u56 56),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2915 57),Z7738,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z570,Z4140,Z570,Z570⟩,⟨(R u27 Z1404 27),Z5039,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2296 37),(R (R Z6044 u6 6) u70 70),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z731,Z4444,Z731,Z731⟩,⟨Z1549,Z5196,Z1549,Z1549⟩,⟨Z2444,(R (R Z6729 u6 6) u70 70),Z2444,Z2444⟩,Z3382⟩,⟨⟨Z825,Z4688,Z825,Z825⟩,⟨(R Z1788 u39 39),Z5454,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u116 Z2697 116),(R (R Z6992 u6 6) u70 70),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z941 27),(R Z4758 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 Z1854 116),(R Z5568 u56 56),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2758,(R (R Z7034 u6 6) u70 70),Z2758,Z2758⟩⟩,⟨⟨(R Z348 u69 69),Z3877,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4885 u8 8) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2193 u44 44),Z5805,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z2949 57)⟩,⟨⟨Z608,Z4244,Z608,Z608⟩,⟨Z1483,Z5085,Z1483,Z1483⟩,⟨(R Z2354 u38 38),(R (R Z6078 u6 6) u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3207 u128 128)⟩,⟨⟨Z761,Z4524,Z761,Z761⟩,⟨(R u91 Z1596 91),(R Z5294 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2558,(R (R Z6886 u6 6) u70 70),Z2558,Z2558⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3747,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z992 18),(R Z4782 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1899 101),Z5644,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2801,(R Z7424 u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4004 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1365 27),Z4916,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2255 108),(R Z5871 u56 56),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z665 u69 69),Z4312,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1516,Z5120,Z1516,Z1516⟩,⟨Z2388,Z6306,Z2388,Z2388⟩,(R u64 Z3265 64)⟩,⟨⟨Z783,Z4588,Z783,Z783⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5359 u56 56),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2618 u52 52),(R (R Z6926 u6 6) u70 70),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3791,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4810 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R Z5703 u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z2840,(R Z7649 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u27 Z518 27),Z4072,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1392 91),Z4993,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2272 108),Z6010,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z703 74),Z4396,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1536,Z5159,Z1536,Z1536⟩,⟨Z2428,(R Z6608 u104 104),Z2428,Z2428⟩,Z3321⟩,⟨⟨Z813,Z4656,Z813,Z813⟩,⟨(R Z1735 u38 38),(R Z5413 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2684 116),(R (R (R (R Z6974 u6 6) u70 70) u88 88) u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3593⟩⟩,⟨⟨⟨Z189,Z3835,Z189,Z189⟩,⟨(R u85 Z1187 85),(R Z4852 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2144 108),Z5751,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2924 57),Z7756,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4156,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1424 91),(R Z5053 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2311 101),(R (R (R Z6056 u6 6) u70 70) u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u64 Z3161 64)⟩,⟨⟨Z738,Z4460,Z738,Z738⟩,⟨Z1553,Z5225,Z1553,Z1553⟩,⟨(R u64 Z2451 64),(R Z6781 u88 88),(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3388⟩,⟨⟨Z830,Z4704,Z830,Z830⟩,⟨Z1814,Z5462,Z1814,Z1814⟩,⟨(R u37 Z2703 37),(R (R Z6998 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),(R (R Z4764 u8 8) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5592,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7118,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z384,Z3888,Z384,Z384⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4892 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2198 108),(R Z5833 u56 56),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z618,Z4264,Z618,Z618⟩,⟨Z1500,Z5093,Z1500,Z1500⟩,⟨Z2367,(R (R Z6082 u6 6) u70 70),Z2367,Z2367⟩,(R u64 Z3215 64)⟩,⟨⟨Z768,(R Z4540 u56 56),Z768,Z768⟩,⟨(R u64 Z1615 64),(R Z5309 u56 56),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2562 u52 52),(R (R Z6892 u6 6) u70 70),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3754,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1014 u52 52),(R Z4789 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1937 101),(R Z5659 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2805,(R Z7429 u88 88),Z2805,Z2805⟩⟩,⟨⟨(R u74 Z497 74),(R Z4020 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1379 91),Z4925,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2259 108),(R (R Z5955 u6 6) u70 70),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z670 u69 69),Z4332,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1521,Z5124,Z1521,Z1521⟩,⟨Z2401,Z6328,Z2401,Z2401⟩,(R u64 Z3271 64)⟩,⟨⟨Z796,Z4604,Z796,Z796⟩,⟨(R (R Z1658 u88 88) u128 128),Z5372,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u116 Z2626 116),(R (R (R Z6934 u6 6) u70 70) u88 88),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3564⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3811,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1110,(R Z4819 u8 8),Z1110,Z1110⟩,⟨(R u57 Z2076 57),(R Z5713 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2854,(R (R Z7664 u88 88) u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u91 Z544 91),Z4096,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),Z4997,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,(R (R Z6030 u6 6) u70 70),Z2276,Z2276⟩,(R u57 Z3123 57)⟩,⟨⟨(R u74 Z710 74),Z4412,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1540,Z5178,Z1540,Z1540⟩,⟨Z2432,(R (R (R Z6719 u6 6) u70 70) u88 88),Z2432,Z2432⟩,Z3339⟩,⟨⟨Z817,Z4664,Z817,Z817⟩,⟨Z1760,Z5424,Z1760,Z1760⟩,⟨(R u116 Z2688 116),(R (R (R Z6980 u6 6) u70 70) u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3599⟩⟩,⟨⟨⟨Z193,Z3854,Z193,Z193⟩,⟨Z1193,(R Z4861 u8 8),Z1193,Z1193⟩,⟨(R u74 Z2150 74),Z5767,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u74 Z592 74),Z4172,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1428 91),Z5063,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2320 101),(R (R Z6062 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u64 Z3174 64)⟩,⟨⟨Z745,Z4476,Z745,Z745⟩,⟨(R u27 Z1560 27),Z5242,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2465,(R Z6819 u88 88),Z2465,Z2465⟩,Z3432⟩,⟨⟨(R u18 Z887 18),(R Z4716 u56 56),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1819,Z5479,Z1819,Z1819⟩,⟨(R u37 Z2714 37),(R (R Z7004 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3666,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z901 18),Z4732,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5507,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z7013 u6 6) u70 70) u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3862,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1206,(R Z4867 u8 8),Z1206,Z1206⟩,⟨(R u108 Z2157 108),Z5782,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u108 Z600 108),Z4192,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1469 u21 21),Z5074,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2341,(R (R Z6067 u6 6) u70 70),Z2341,Z2341⟩,Z3194⟩,⟨⟨Z753,Z4496,Z753,Z753⟩,⟨(R u91 Z1580 91),Z5255,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2499 57),Z6839,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z977 91),(R Z4774 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1890 101),Z5598,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2792,Z7161,Z2792,Z2792⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R Z3976 u8 8),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1307,Z4905,Z1307,Z1307⟩,⟨Z2209,(R Z5849 u56 56),Z2209,Z2209⟩,(R u121 Z2974 121)⟩,⟨⟨Z642,Z4284,Z642,Z642⟩,⟨Z1506,Z5102,Z1506,Z1506⟩,⟨Z2376,(R (R Z6091 u6 6) u70 70),Z2376,Z2376⟩,Z3253⟩,⟨⟨Z774,Z4560,Z774,Z774⟩,⟨(R u64 Z1622 64),Z5326,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u116 Z2579 116),(R (R Z6899 u6 6) u70 70),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3775,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1070 85),(R Z4799 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1997 101),(R Z5689 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R Z2827 u39 39) u56 56),(R Z7463 u104 104),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4036 u8 8) u56 56),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1384 91),Z4956,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2264 108),Z5990,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z687,(R Z4356 u56 56),Z687,Z687⟩,⟨Z1529,(R Z5134 u56 56),Z1529,Z1529⟩,⟨Z2414,Z6509,Z2414,Z2414⟩,(R u64 Z3283 64)⟩,⟨⟨Z806,Z4624,Z806,Z806⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5388,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2674 116),(R (R Z6940 u6 6) u70 70),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3574⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3818,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1154,(R (R Z4834 u8 8) u56 56),Z1154,Z1154⟩,⟨Z2117,Z5736,Z2117,Z2117⟩,⟨(R u116 Z2886 116),Z7691,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u91 Z558 91),Z4120,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),Z5019,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2290 37),(R (R Z6041 u6 6) u70 70),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3142 121)⟩,⟨⟨Z726,Z4432,Z726,Z726⟩,⟨Z1545,(R Z5188 u56 56),Z1545,Z1545⟩,⟨(R u64 Z2438 64),(R (R Z6725 u6 6) u70 70),(R u64 Z2438 64),(R u64 Z2438 64)⟩,Z3355⟩,⟨⟨Z822,Z4676,Z822,Z822⟩,⟨Z1773,Z5443,Z1773,Z1773⟩,⟨(R u116 Z2694 116),(R (R Z6987 u6 6) u70 70),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u18 Z906 18),(R Z4755 u8 8),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1848,Z5529,Z1848,Z1848⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7025 u6 6) u70 70),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4876 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u74 Z2161 74),Z5788,(R u74 Z2161 74),(R u74 Z2161 74)⟩,Z2946⟩,⟨⟨(R u74 Z605 74),Z4228,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1476,Z5081,Z1476,Z1476⟩,⟨(R Z2350 u38 38),(R (R (R Z6071 u6 6) u70 70) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3204⟩,⟨⟨Z758,Z4512,Z758,Z758⟩,⟨(R u91 Z1590 91),Z5262,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,Z6851,Z2541,Z2541⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3743,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,(R Z4778 u8 8),Z985,Z985⟩,⟨(R u101 Z1895 101),Z5636,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2798,Z7351,Z2798,Z2798⟩⟩,⟨⟨(R Z429 u10 10),(R Z3992 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u74 Z1352 74),Z4911,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2252 108),Z5860,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z648,(R Z4300 u56 56),Z648,Z648⟩,⟨Z1511,Z5109,Z1511,Z1511⟩,⟨Z2380,Z6136,Z2380,Z2380⟩,(R Z3260 u128 128)⟩,⟨⟨Z778,(R Z4576 u56 56),Z778,Z778⟩,⟨Z1635,Z5347,Z1635,Z1635⟩,⟨Z2594,(R (R Z6922 u6 6) u70 70),Z2594,Z2594⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3786,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4806 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z2009 u104 104),Z5696,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2834,(R Z7633 u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u74 Z510 74),Z4052,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1389 91),Z4986,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2268 108),Z5996,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u74 Z698 74),Z4380,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1533,Z5150,Z1533,Z1533⟩,⟨Z2424,(R Z6538 u104 104),Z2424,Z2424⟩,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z810,Z4644,Z810,Z810⟩,⟨Z1712,Z5401,Z1712,Z1712⟩,⟨(R u116 Z2679 116),(R (R (R Z6971 u6 6) u70 70) u88 88),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3579⟩⟩,⟨⟨⟨Z184,Z3824,Z184,Z184⟩,⟨Z1158,(R Z4846 u8 8),Z1158,Z1158⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z5748 u56 56),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2916 57),(R Z7742 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z582,Z4144,Z582,Z582⟩,⟨(R u91 Z1421 91),Z5040,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2304 101),(R (R (R Z6053 u6 6) u70 70) u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3155⟩,⟨⟨Z732,Z4448,Z732,Z732⟩,⟨Z1550,(R Z5204 u56 56),Z1550,Z1550⟩,⟨(R u64 Z2445 64),Z6769,(R u64 Z2445 64),(R u64 Z2445 64)⟩,Z3384⟩,⟨⟨Z826,Z4692,Z826,Z826⟩,⟨(R Z1791 u39 39),Z5457,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u116 Z2698 116),(R (R (R Z6993 u6 6) u70 70) u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),(R Z4759 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5588,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2771,Z7057,Z2771,Z2771⟩⟩,⟨⟨(R Z349 u69 69),Z3879,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4886 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2194 u44 44),(R Z5813 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u108 Z609 108),Z4248,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u85 Z1487 85),Z5086,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2355 u38 38),(R (R Z6079 u6 6) u70 70),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3208 u128 128)⟩,⟨⟨Z764,Z4528,Z764,Z764⟩,⟨(R u91 Z1597 91),Z5295,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u18 Z2559 18),(R (R (R Z6889 u6 6) u70 70) u88 88),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3465⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3749,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u18 Z1000 18),(R Z4783 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1901 101),(R Z5648 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2802,(R Z7425 u88 88),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z443 65),(R Z4008 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1374 27),(R Z4917 u56 56),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2256 108),Z5872,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z666 u69 69),Z4316,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1517,Z5121,Z1517,Z1517⟩,⟨Z2389,Z6310,Z2389,Z2389⟩,(R u64 Z3267 64)⟩,⟨⟨Z784,Z4592,Z784,Z784⟩,⟨(R Z1655 u128 128),Z5360,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2619 u52 52),(R (R Z6927 u6 6) u70 70),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3792,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R Z4811 u8 8),Z1095,Z1095⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z5705,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z2841,(R (R Z7652 u88 88) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u27 Z522 27),Z4080,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1393 91),Z4994,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2273 108),Z6018,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u74 Z704 74),Z4400,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1537,Z5172,Z1537,Z1537⟩,⟨Z2429,(R (R Z6713 u6 6) u70 70),Z2429,Z2429⟩,Z3327⟩,⟨⟨Z814,(R Z4657 u56 56),Z814,Z814⟩,⟨(R Z1737 u38 38),(R Z5414 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2685 116),(R (R (R Z6976 u6 6) u70 70) u88 88),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3595⟩⟩,⟨⟨⟨Z190,Z3837,Z190,Z190⟩,⟨(R u85 Z1188 85),(R Z4853 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2145 108),Z5752,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2926 57),(R Z7771 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4160,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1425 91),Z5054,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2313 101),(R (R Z6058 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3168⟩,⟨⟨Z739,Z4464,Z739,Z739⟩,⟨(R u27 Z1554 27),Z5228,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u64 Z2455 64),Z6783,(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3390⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4708,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1815,(R Z5469 u56 56),Z1815,Z1815⟩,⟨(R u37 Z2706 37),(R (R Z6999 u6 6) u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),(R Z4765 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1883 37),Z5593,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7119,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3889,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4898 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2201 108),(R Z5834 u56 56),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z621,Z4268,Z621,Z621⟩,⟨Z1501,Z5095,Z1501,Z1501⟩,⟨Z2368,(R (R Z6083 u6 6) u70 70),Z2368,Z2368⟩,(R u64 Z3219 64)⟩,⟨⟨Z770,Z4544,Z770,Z770⟩,⟨(R u64 Z1616 64),Z5310,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u116 Z2568 116),(R (R (R Z6893 u6 6) u70 70) u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1025 116),(R (R Z4795 u8 8) u56 56),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1939 101),Z5666,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,Z7434,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z498 74),(R Z4024 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1380 91),Z4930,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2260 108),(R (R Z5956 u6 6) u70 70),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z671,Z4336,Z671,Z671⟩,⟨Z1524,Z5125,Z1524,Z1524⟩,⟨(R Z2403 u39 39),(R Z6454 u88 88),(R Z2403 u39 39),(R Z2403 u39 39)⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z799 u8 8),(R Z4608 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1659,(R Z5378 u56 56),Z1659,Z1659⟩,⟨(R u116 Z2627 116),(R (R Z6935 u6 6) u70 70),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3566⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3813,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u18 Z1113 18),(R (R Z4822 u8 8) u56 56),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u57 Z2080 57),Z5716,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2855,(R (R Z7665 u88 88) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z550 91),Z4100,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),Z4999,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2278 37),(R (R Z6031 u6 6) u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z713,Z4416,Z713,Z713⟩,⟨Z1541,Z5180,Z1541,Z1541⟩,⟨Z2433,(R (R Z6720 u6 6) u70 70),Z2433,Z2433⟩,Z3341⟩,⟨⟨Z818,Z4665,Z818,Z818⟩,⟨Z1761,Z5431,Z1761,Z1761⟩,⟨(R u116 Z2690 116),(R (R Z6982 u6 6) u70 70),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3604⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3858,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1194,(R Z4862 u8 8),Z1194,Z1194⟩,⟨(R u74 Z2152 74),(R Z5770 u56 56),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u74 Z593 74),(R Z4176 u56 56),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1429 91),Z5066,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2322 101),(R (R Z6063 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3178⟩,⟨⟨Z747,Z4480,Z747,Z747⟩,⟨(R u27 Z1564 27),Z5244,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2468 108),(R Z6820 u88 88),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3433⟩,⟨⟨(R u18 Z892 18),(R Z4717 u56 56),(R u18 Z892 18),(R u18 Z892 18)⟩,⟨Z1822,(R Z5490 u56 56),Z1822,Z1822⟩,⟨(R Z2722 u21 21),(R (R Z7006 u6 6) u70 70),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32997 ok32997)
