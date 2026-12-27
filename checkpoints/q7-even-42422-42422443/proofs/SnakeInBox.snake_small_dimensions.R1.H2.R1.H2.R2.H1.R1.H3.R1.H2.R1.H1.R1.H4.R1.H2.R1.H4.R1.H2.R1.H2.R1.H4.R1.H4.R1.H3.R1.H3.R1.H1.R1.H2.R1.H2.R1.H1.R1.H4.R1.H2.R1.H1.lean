import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s31684 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3424599) (lf 8560118009296671146032) (lf 155659)) (node (lf 1400971) (lf 136351522422836) (lf 1400971) (lf 1400971)) (node (lf 44535523106831) (lf 1135009369000935482) (lf 44535523106831) (lf 44535523106831)) (node (lf 109412288176133264657432618) (lf 1022425980218163268) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 3441023) (lf 114362497499206) (lf 9597722763)) (node (lf 3691421747) (lf 138553498501216) (lf 3691421747) (lf 3691421747)) (node (lf 51132995510293) (lf 9298185947122674466894) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367650955440) (lf 7969687072256372719630) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 83418980840614172431630340) (lf 1144013270325116980) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550600218) (lf 9298167915131978907694) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321741) (lf 9372081021903331885156) (lf 6510321741) (lf 6510321741)) (node (lf 13872496542763149099064) (lf 936830091722719252) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6509830161) (lf 1026938369496236039) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 9371981916323250487348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003056068993060733092) (lf 1022438072027676698) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244321) (lf 7674638256163890004000) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3391845) (lf 855785088431390776) (lf 1335443)) (node (lf 129754184630412) (lf 113262180548666) (lf 129754184630412) (lf 129754184630412)) (node (lf 53331750412365) (lf 9372026955618059157562) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389501029) (lf 14764761180) (lf 8389501029) (lf 8389501029))) (node (node (lf 43433863553039) (lf 13825531982) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661720085) (lf 139654889193596) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384979) (lf 1035953265466703956) (lf 14564384979) (lf 14564384979)) (node (lf 2023635) (lf 1044913185855340558) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 139647037456438) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705591) (lf 1035926877187260468) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603727) (lf 124803965485068) (lf 17114603727) (lf 17114603727)) (node (lf 2072701) (lf 120956211920916) (lf 2072701) (lf 2072701))) (node (node (lf 10773348921001831055364) (lf 1080989263820882020) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399367) (lf 1008919572671742006) (lf 14027399367) (lf 14027399367)) (node (lf 9076843046387410583718) (lf 15235022880) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375413) (lf 118757993938976) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1171591) (lf 3285391) (lf 12751192124) (lf 1171591)) (node (lf 131403519221927) (lf 131955086458956) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353743) (lf 9298122895628379537484) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211023) (lf 8117261023746805940236) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473613) (lf 16912539772) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296204436) (lf 837765193840148526) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526963769431) (lf 8486511197877514797142) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852433461) (lf 5903651739295679725588) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877013) (lf 1035940073541779532) (lf 14563877013) (lf 14563877013)) (node (lf 104465954111648) (lf 8265069185507607035956) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101305049) (lf 1022399588717477908) (lf 15101305049) (lf 15101305049)) (node (lf 14093884496544902529086) (lf 10066821142) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 96218610196643) (lf 1144040758115811430) (lf 96218610196643) (lf 96218610196643)) (node (lf 13893198019) (lf 1035951066443415606) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642281) (lf 1022431475763118118) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522875) (lf 8117423166527531106340) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3449251) (lf 108864402407486) (lf 1384583)) (node (lf 1369155862660448272) (lf 15435874388) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1728595) (lf 9371981929517390020684) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 8117423153333391573004) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 1116988374160179246) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289750364184) (lf 8486430111093989425198) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1117012018962432152) (lf 9298185957018279116896) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7986798679) (lf 90169885884436) (lf 7986798679) (lf 7986798679))) (node (node (lf 6241345557) (lf 117656804573268) (lf 6241345557) (lf 6241345557)) (node (lf 125907840344261) (lf 9150548929844295155764) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892579) (lf 1022408384944848918) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 8117360110635189665818) (lf 3195149) (lf 3195149))) (node (node (lf 7046897705) (lf 125356003328046) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 7896125300132025040954) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803241) (lf 1022435875017654328) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457357) (lf 101166210285606) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 11811651632) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 13690830902) (lf 12550758563) (lf 12550758563)) (node (lf 14027448523) (lf 8855401027962940342330) (lf 14027448523) (lf 14027448523)) (node (lf 1941675) (lf 1022438074980466758) (lf 1941675) (lf 1941675))) (node (node (lf 10403045515) (lf 9060139013) (lf 127556637229126) (lf 10403045515)) (node (lf 12550840499) (lf 136354743648356) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726246480931749908) (lf 9371981930616901648462) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958547) (lf 87970459942926) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 112159246352438) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104466155454634) (lf 9150611976940543574062) (lf 104466155454634) (lf 104466155454634)) (node (lf 8389369941) (lf 9372063008604333998182) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238713) (lf 9932603412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 123156108083344) (lf 1080981567373705302) (lf 123156108083344) (lf 123156108083344)) (node (lf 1646665) (lf 9372062981116543303732) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 1022408385615937568) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309861) (lf 8117396142730743578656) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3539301) (lf 7674701319752812838968) (lf 106501)) (node (lf 26941189349415) (lf 125356808634426) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192781) (lf 9150512914241415659596) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980517101) (lf 5682263784414951669772) (lf 16980517101) (lf 16980517101))) (node (node (lf 113811198697611) (lf 14362402902) (lf 113811198697611) (lf 113811198697611)) (node (lf 101716973740197) (lf 810743596075876398) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134471) (lf 1144039658134208596) (lf 14430134471) (lf 14430134471)) (node (lf 1728691) (lf 107761669537806) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 963872583764852794) (lf 2214797333) (lf 2214797333)) (node (lf 17114325179) (lf 7600896326860307644468) (lf 17114325179) (lf 17114325179)) (node (lf 17114521807) (lf 1022435872064864268) (lf 17114521807) (lf 17114521807)) (node (lf 14020088513050138345532) (lf 90170020102166) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15369314469) (lf 1117018060974129252) (lf 15369314469) (lf 15369314469)) (node (lf 14564270277) (lf 123151745450038) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755045) (lf 1022424878559035428) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522869) (lf 6789194542823244169252) (lf 3522869) (lf 3522869)))) (node (node (node (lf 139271) (lf 3457393) (lf 1044942872669356092) (lf 139271)) (node (lf 105015105872015) (lf 13825114190) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579145) (lf 8855446073854818779212) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449927727) (lf 7674566187574735667212) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 810743599364210734) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 9150422825756193669166) (lf 31339772698647) (lf 31339772698647)) (node (lf 103971162662587912732344344) (lf 8486529212276024311894) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549861) (lf 8559982885914686996500) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576596) (lf 1135019265209892940) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5570601027) (lf 9298086853637220974644) (lf 5570601027) (lf 5570601027)) (node (lf 15101272225) (lf 1022408384810631188) (lf 15101272225) (lf 15101272225)) (node (lf 140204243271870) (lf 107762206408726) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1035923583082487942) (lf 1144046255204073479) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663115) (lf 1144037459110920246) (lf 1663115) (lf 1663115)) (node (lf 136904835916005) (lf 15235072038) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178821) (lf 118758262374436) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1384581) (lf 3187075) (lf 118760007204926) (lf 1384581)) (node (lf 11879702697) (lf 17046683732) (lf 11879702697) (lf 11879702697)) (node (lf 1761491) (lf 9298276018015710412876) (lf 1761491) (lf 1761491)) (node (lf 62129454063665) (lf 114358605185036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 1144009971924451374) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 1026916379263664174) (lf 12416622761) (lf 12416622761)) (node (lf 1810635) (lf 9298194964217533874272) (lf 1810635) (lf 1810635)) (node (lf 16712130791) (lf 8117315071340380995604) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214764557) (lf 125351037140999) (lf 2214764557) (lf 2214764557)) (node (lf 1026932878448541828) (lf 8486511179185817124916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 1022425977131155478) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178773) (lf 990876586591354906) (lf 3178773) (lf 3178773))) (node (node (lf 15637749927) (lf 138550143057966) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 9371864826031473524794) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150634525732254580904) (lf 124807857881148) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457359) (lf 7674701309857208188966) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 108863462883376) (lf 1597573)) (node (lf 11476967565) (lf 15033172022) (lf 11476967565) (lf 11476967565)) (node (lf 114912858267791) (lf 8486511182484352008250) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859787) (lf 1022438075651555408) (lf 1859787) (lf 1859787))) (node (node (lf 13624369291) (lf 12080701492) (lf 127557308317776) (lf 13624369291)) (node (lf 12550824083) (lf 136354877866086) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587159) (lf 1026938369496236116) (lf 48934106587159) (lf 48934106587159)) (node (lf 974899) (lf 8117315068041846112270) (lf 974899) (lf 974899))) (node (node (lf 10256632912558071889926) (lf 125353251864630) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855786745484361882) (lf 9371981913024715604014) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980353229) (lf 1022395190134030348) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933496) (lf 8560172037099036901396) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11208532131) (lf 1144031962157006934) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 1026922976333217846) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777063) (lf 1022421579755667488) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309863) (lf 990879885126238240) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3457383) (lf 8117504242315940200504) (lf 1155205)) (node (lf 34637904994319) (lf 138550948364346) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192721) (lf 1026932871938080844) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676941) (lf 7674512144379207122956) (lf 15906676941) (lf 15906676941))) (node (node (lf 927837190414786694) (lf 15435874311) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 134702591025317) (lf 9371756733043346669614) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430036119) (lf 1144040757645852756) (lf 14430036119) (lf 14430036119)) (node (lf 8121131109) (lf 8117540248023215046670) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972959257) (lf 1135009369605242938) (lf 5972959257) (lf 5972959257)) (node (lf 12819308721) (lf 7600977391653600460852) (lf 12819308721) (lf 12819308721)) (node (lf 53332555800609) (lf 1022398488803180558) (lf 53332555800609) (lf 53332555800609)) (node (lf 16980541660) (lf 91269531746326) (lf 16980541660) (lf 16980541660))) (node (node (lf 1368103) (lf 1144039658134208519) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 1008923970718318646) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243913) (lf 1044959919126413348) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522871) (lf 7010591500505180471332) (lf 3522871) (lf 3522871)))) (node (node (node (lf 139269) (lf 3424627) (lf 990906273405468732) (lf 139269)) (node (lf 8781505959783715651750) (lf 126457662455886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353737) (lf 8486529206778466173004) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 7674584201973245181964) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940559) (lf 918829990421299246) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 918829987132964910) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930391) (lf 9298194958719975735382) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 8117288049742616723476) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 1026933973664432206) (lf 12550627467) (lf 12550627467)) (node (lf 8338874188302428700867) (lf 1080962874132299828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890896033) (lf 1022424877485293588) (lf 123709890896033) (lf 123709890896033)) (node (lf 3514795) (lf 8117540252421261557782) (lf 3514795) (lf 3514795))) (node (node (lf 3288670247) (lf 98967723868206) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140365) (lf 1144039658134208566) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835915977) (lf 1022425978875985968) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342661) (lf 8117360117232259432486) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646737) (lf 3416479) (lf 8117459212916736180292) (lf 1646737)) (node (lf 132503030849681) (lf 131955757547606) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728659) (lf 1026933971449708622) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 127552744914956) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 1008905281503756340) (lf 12013723795) (lf 12013723795)) (node (lf 16711622825) (lf 1144009971320127534) (lf 16711622825) (lf 16711622825)) (node (lf 1728667) (lf 9372063005305799114848) (lf 1728667) (lf 1728667)) (node (lf 16577781975) (lf 7969786154746709934100) (lf 16577781975) (lf 16577781975))) (node (node (lf 6241394701) (lf 131950321729620) (lf 6241394701) (lf 6241394701)) (node (lf 56630687948871) (lf 8486529193584326639668) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132933) (lf 15234940950) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326229) (lf 114359544709146) (lf 3326229) (lf 3326229))) (node (node (lf 12416589993) (lf 112162266251316) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629901) (lf 8855364999165921312826) (lf 130306960629901) (lf 130306960629901)) (node (lf 893027) (lf 120952923586620) (lf 893027) (lf 893027)) (node (lf 3342673) (lf 8117504232420335550502) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 8117540266714912718896) (lf 1597575)) (node (lf 15906152589) (lf 16643981366) (lf 15906152589) (lf 15906152589)) (node (lf 16040714439) (lf 8486529196882861523002) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 1044959922616074328) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 1105974) (lf 13758472331) (lf 13758472331)) (node (lf 31339638579221) (lf 138554572243056) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713788998) (lf 1035951066443415636) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007267) (lf 96766553096206) (lf 2007267) (lf 2007267))) (node (node (lf 963853893275631750) (lf 136348368306230) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107765) (lf 9372080992216517935150) (lf 8389107765) (lf 8389107765)) (node (lf 1843407) (lf 1022405085738827788) (lf 1843407) (lf 1843407)) (node (lf 1121530463204868280) (lf 8117504222524730900500) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013854883) (lf 1117015861816655968) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 1144016568389681206) (lf 5973352521) (lf 5973352521)) (node (lf 135805189808295) (lf 1022435873407041568) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211569) (lf 108862389141536) (lf 3211569) (lf 3211569)))) (node (node (node (lf 122887) (lf 3342697) (lf 120958627840056) (lf 122887)) (node (lf 97318524510375) (lf 117661435084876) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858317001) (lf 1135019264605585484) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941709) (lf 5903651734897633214476) (lf 1941709) (lf 1941709))) (node (node (lf 2214731791) (lf 16644104312) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296319140) (lf 1080959575597170734) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 1135043453861691476) (lf 1777753) (lf 1777753)) (node (lf 8389566549) (lf 6124994653782087483412) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393367) (lf 963882479503720524) (lf 12416393367) (lf 12416393367)) (node (lf 104465954111648) (lf 8855355988668131672116) (lf 104465954111648) (lf 104465954111648)) (node (lf 1585320401323098144) (lf 936826794463068174) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 1720444884832141422) (lf 8117396137233185439766) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 56628540203047) (lf 1117019160351539302) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893214411) (lf 1117010363385823286) (lf 13893214411) (lf 13893214411)) (node (lf 62129454227529) (lf 1022421580158320678) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359035) (lf 855774093315112996) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598057) (lf 3252619) (lf 14496235580) (lf 598057)) (node (lf 8781505959233624260750) (lf 139651802185806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855378520966094717072) (lf 9371972922318135263308) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718439) (lf 96766418878476) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 1026916381478387758) (lf 11879587985) (lf 11879587985)) (node (lf 66524279136309) (lf 9371864819434403758126) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930329) (lf 9372062999808240975958) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121147447) (lf 7231862348601457147924) (lf 8121147447) (lf 8121147447))) (node (node (lf 4093911067) (lf 1080977169192976462) (lf 4093911067) (lf 4093911067)) (node (lf 97926090784102505085681668) (lf 8265105214304626065460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843875) (lf 1022438071625023508) (lf 843875) (lf 843875)) (node (lf 3227913) (lf 7674566195271317061658) (lf 3227913) (lf 3227913))) (node (node (lf 3825541157) (lf 113261375242286) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939107644646129676) (lf 1144046255204073526) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388457) (lf 15235153968) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293511) (lf 7674674288259443916838) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7379454317793767374980) (lf 3539325) (lf 118760409858116) (lf 7379454317793767374980)) (node (lf 1974449) (lf 125359358771296) (lf 1974449) (lf 1974449)) (node (lf 46734814781461) (lf 9298122896727891165262) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587536) (lf 81373390077966) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7748434236364146507923) (lf 1116991672560844852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399027) (lf 9371909855430677545006) (lf 34638710399027) (lf 34638710399027)) (node (lf 53332555767885) (lf 9298240002412830916708) (lf 53332555767885) (lf 53332555767885)) (node (lf 13872496543863466164312) (lf 7674674278363839266836) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6241624085) (lf 138547391594580) (lf 6241624085) (lf 6241624085)) (node (lf 127008023060679) (lf 9371972909123995729972) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705543946405) (lf 124804905009178) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277079) (lf 120956614574106) (lf 3277079) (lf 3277079))) (node (node (lf 3959808043) (lf 123157382692916) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 1008908577555513402) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909355) (lf 1022431477373730878) (lf 909355) (lf 909355)) (node (lf 3473749) (lf 120957419880486) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286731) (lf 3473751) (lf 101166881374256) (lf 286731)) (node (lf 11745452195) (lf 138550545711156) (lf 11745452195) (lf 11745452195)) (node (lf 12322920481182758551622) (lf 1144016568389894202) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958125) (lf 15235317828) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 3473791) (lf 8117540278809540624454) (lf 10403029131)) (node (lf 3959857203) (lf 139653010145376) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400632900) (lf 9371972923417646891086) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085497268139327664) (lf 6493974567954688507918) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 99516071190675) (lf 1144013269854748679) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178115550791936065562) (lf 9371954891426951331886) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389402717) (lf 9298240003512342544486) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456473) (lf 972858889278554132) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1297089471455625232) (lf 1026938371845161046) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486466154191170060422) (lf 9150666023434607001652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 1044959918455324698) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277089) (lf 7969786161343779700768) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3424613) (lf 936849882932019256) (lf 1597587)) (node (lf 129753781928076) (lf 12482936890) (lf 129753781928076) (lf 129753781928076)) (node (lf 62127843434573) (lf 9298276008120105762874) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315693645) (lf 15235514460) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961448974183116652550) (lf 1106004) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 810743594062610478) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384967) (lf 1080989262411497556) (lf 14564384967) (lf 14564384967)) (node (lf 2023603) (lf 9529950222) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 918836587491065914) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705583) (lf 1080962874132054068) (lf 69823216705583) (lf 69823216705583)) (node (lf 1761487) (lf 1022421578413490188) (lf 1761487) (lf 1761487)) (node (lf 14020088513050675347548) (lf 127553281785876) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12148056227) (lf 1080989263955099748) (lf 12148056227) (lf 12148056227)) (node (lf 14564270279) (lf 1026933971449659446) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 1022408385884373028) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391797) (lf 120957017227296) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3375473) (lf 936856480001851452) (lf 1237127)) (node (lf 105015240155279) (lf 136353133035596) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085573265) (lf 9371909871923351961676) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584210991) (lf 8559982881516640485388) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 17046741118) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796951) (lf 8264979110216524578862) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769429) (lf 8855446079352376918102) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980582645) (lf 693635710502256660) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416458905) (lf 1080976069681348684) (lf 12416458905) (lf 12416458905)) (node (lf 12349472928) (lf 8412643138097551884340) (lf 12349472928) (lf 12349472928)) (node (lf 15101305041) (lf 1022401787740766228) (lf 15101305041) (lf 15101305041)) (node (lf 17114783983) (lf 7674701301061115166742) (lf 17114783983) (lf 17114783983))) (node (node (lf 783718705347707014) (lf 1144040758250029158) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1695947) (lf 1080987063388209206) (lf 1695947) (lf 1695947)) (node (lf 108807456308923179341512744) (lf 1022435873809694758) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195197) (lf 104464611000356) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1646727) (lf 3473785) (lf 114361960628286) (lf 1646727)) (node (lf 1450159) (lf 16107044948) (lf 1450159) (lf 1450159)) (node (lf 5839167571) (lf 9150666036628746534988) (lf 5839167571) (lf 5839167571)) (node (lf 16040714415) (lf 104463000387596) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812127763) (lf 1135002771930857477) (lf 1812127763) (lf 1812127763)) (node (lf 94300641405253634983526424) (lf 9298086850338686091310) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9150593986187843141784) (lf 9371972933313251541088) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7986798647) (lf 6789149498030877360148) (lf 7986798647) (lf 7986798647))) (node (node (lf 4093861901) (lf 123154228576340) (lf 4093861901) (lf 4093861901)) (node (lf 918844288368394372) (lf 9298122882434240004148) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 1022413882503069718) (lf 1859779) (lf 1859779)) (node (lf 3162383) (lf 96767358402586) (lf 3162383) (lf 3162383))) (node (node (lf 11342766245) (lf 126455514972206) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 8265060181606887161914) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063176) (lf 12348842040) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490125) (lf 855775192826740774) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 8117423173124600873008) (lf 1138821)) (node (lf 12550758539) (lf 13825065014) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300559) (lf 9298122885732774887482) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958115) (lf 1044959921408114758) (lf 1958115) (lf 1958115))) (node (node (lf 11476787339) (lf 11678031918) (lf 8117540284307098763344) (lf 11476787339)) (node (lf 12148170915) (lf 138553766936676) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726248130400518164) (lf 9372026966613175435342) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958515) (lf 8560027918612425900046) (lf 958515) (lf 958515))) (node (node (lf 98966046916740) (lf 113258757996598) (lf 98966046916740) (lf 98966046916740)) (node (lf 104466155454618) (lf 9298185929530488422446) (lf 104466155454618) (lf 104466155454618)) (node (lf 8389369933) (lf 9372081023002843512934) (lf 8389369933) (lf 8389369933)) (node (lf 136905641107641) (lf 8117423157731438084116) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1335331) (lf 1135024762163740677) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 9372080995515052818484) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 1022413883174158368) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 101165807632416) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3359079) (lf 8117423177522647384120) (lf 172037)) (node (lf 26941189349391) (lf 126456320278586) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750395921) (lf 9371873843126332932172) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177933) (lf 5903624713299868942348) (lf 16175177933) (lf 16175177933))) (node (node (lf 783705509597364358) (lf 15033491552) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740181) (lf 8264952088618760306734) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134423) (lf 1080990361923141716) (lf 14430134423) (lf 14430134423)) (node (lf 1108019663920054450) (lf 108861181181966) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3825410069) (lf 1026922978548154426) (lf 3825410069) (lf 3825410069)) (node (lf 17114325167) (lf 8264979113515059462196) (lf 17114325167) (lf 17114325167)) (node (lf 139653010866382) (lf 1022438071088152588) (lf 139653010866382) (lf 139653010866382)) (node (lf 114852565098911132447113276) (lf 747680005542428694) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229469349) (lf 1135032459349426276) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012101) (lf 131948912214070) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498697) (lf 1022425978070679588) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408183) (lf 792723698397610020) (lf 3408183) (lf 3408183)))) (node (node (node (lf 204807) (lf 3482023) (lf 13153894460) (lf 204807)) (node (lf 131404458746023) (lf 117661569302606) (lf 131404458746023) (lf 131404458746023)) (node (lf 132506252353741) (lf 9150593979034708475980) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735119) (lf 8117288045344570212364) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956877) (lf 95666437537838) (lf 9731956877) (lf 9731956877)) (node (lf 34638307680295) (lf 9297996778346138517550) (lf 34638307680295) (lf 34638307680295)) (node (lf 103972048106303450790821912) (lf 9150611998930776129622) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980549813) (lf 84672327663636) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 1135019265344110668) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 963869282075836468) (lf 13356277955) (lf 13356277955)) (node (lf 15101206689) (lf 1022413882368851988) (lf 15101206689) (lf 15101206689)) (node (lf 3162371) (lf 8117459187627968741398) (lf 3162371) (lf 3162371))) (node (node (lf 1035923583015338118) (lf 1135043454465704056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1035953265466703926) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 1022418282294476848) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195205) (lf 120957285662756) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646725) (lf 3219847) (lf 8560280146579838173246) (lf 1646725)) (node (lf 132503030849705) (lf 123159664394326) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134467) (lf 9372081008709192351820) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992464) (lf 8560262104693537964044) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 98964972421172) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 1035923578652622894) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 9371981940512506298464) (lf 1810587) (lf 1810587)) (node (lf 16712130775) (lf 91269397528596) (lf 16712130775) (lf 16712130775))) (node (node (lf 4093911061) (lf 125353386082388) (lf 4093911061) (lf 4093911061)) (node (lf 1026932878649892996) (lf 8855446060660679245876) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280644) (lf 1022431474689376278) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195157) (lf 10335256602) (lf 3195157) (lf 3195157))) (node (node (lf 11879653541) (lf 139649654702126) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 927843783457488954) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579047833768) (lf 124808529051708) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490127) (lf 8117423167627042734118) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 7969930285327948841008) (lf 1138823)) (node (lf 11879620749) (lf 15301640246) (lf 11879620749) (lf 11879620749)) (node (lf 16040730831) (lf 8855446063959214129210) (lf 16040730831) (lf 16040730831)) (node (lf 1859755) (lf 1044959922079203408) (lf 1859755) (lf 1859755))) (node (node (lf 7453250302387237781643) (lf 442373) (lf 120960775323736) (lf 7453250302387237781643)) (node (lf 837768498751226002) (lf 138553901154406) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 1035945568885194836) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 91268994875406) (lf 811059) (lf 811059))) (node (node (lf 10256777027746147745798) (lf 126452763508790) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094124085) (lf 9298239972726016966702) (lf 4094124085) (lf 4094124085)) (node (lf 139103322218701) (lf 1022398488668962828) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531563521802424) (lf 107762072190996) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11476967587) (lf 1026943869269082208) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 1080966172666970166) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288167) (lf 1022424878290599968) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440943) (lf 10737909792) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1220741) (lf 3539303) (lf 114361557975096) (lf 1220741)) (node (lf 34637770711055) (lf 139650460008506) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553310987325458780586000) (lf 1035940071327039564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941733) (lf 8117234002149041668108) (lf 1941733) (lf 1941733))) (node (node (lf 927837190347636870) (lf 15436144742) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 134702591025301) (lf 95663149203502) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577650839) (lf 1117024657037197396) (lf 16577650839) (lf 16577650839)) (node (lf 8121131093) (lf 118756785979406) (lf 8121131093) (lf 8121131093))) (node (node (lf 5973155865) (lf 1144016568860000314) (lf 5973155865) (lf 5973155865)) (node (lf 12819308705) (lf 7896125296833490157620) (lf 12819308705) (lf 12819308705)) (node (lf 53332555735073) (lf 1022405085873045518) (lf 53332555735073) (lf 53332555735073)) (node (lf 16980476124) (lf 96767089967126) (lf 16980476124) (lf 16980476124))) (node (node (lf 56628540153895) (lf 1144039658738401380) (lf 56628540153895) (lf 56628540153895)) (node (lf 8560262142083443769540) (lf 1026938369496236086) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500755017) (lf 1022413883576811558) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277113) (lf 7674674287159932289060) (lf 3277113) (lf 3277113)))) (node (node (node (lf 204817) (lf 3473779) (lf 13959299132) (lf 204817)) (node (lf 8781442908838841073806) (lf 131955220676686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353681) (lf 8855464088253328293964) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114734831) (lf 7010510422517748121612) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805715085) (lf 927837189676056622) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730988573316399126) (lf 8265060175009817395246) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762043081) (lf 9371981935014948159574) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523817079) (lf 87970862596116) (lf 8523817079) (lf 8523817079))) (node (node (lf 102264984453258) (lf 1026933971449659399) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 1116991671688134708) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 1022425976996937748) (lf 123709622460577) (lf 123709622460577)) (node (lf 3383707) (lf 118757322850326) (lf 3383707) (lf 3383707))) (node (node (lf 3825541159) (lf 11677384750) (lf 3825541159) (lf 3825541159)) (node (lf 51132458639373) (lf 1117019159478976566) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835915945) (lf 1022431476434206768) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162439) (lf 8560081975002093977638) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384601) (lf 3441021) (lf 8117504248913009967172) (lf 1384601)) (node (lf 1450153) (lf 136353804124246) (lf 1450153) (lf 1450153)) (node (lf 48933972369477) (lf 1080977167783460942) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057856721) (lf 7969660050658608447502) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 1026919680013271092) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 8265105211006091182126) (lf 16711622809) (lf 16711622809)) (node (lf 1663131) (lf 9372081019704308629600) (lf 1663131) (lf 1663131)) (node (lf 1144050661371723990) (lf 8117360107336654782484) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 6241624097) (lf 136348368306260) (lf 6241624097) (lf 6241624097)) (node (lf 98530627489893313900199942) (lf 8855464075059188760628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132901) (lf 1022405086678351898) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162391) (lf 8560262112390119358490) (lf 3162391) (lf 3162391))) (node (node (lf 15637815465) (lf 113261777895476) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132676) (lf 9298086856935755857978) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 124809334456380) (lf 893003) (lf 893003)) (node (lf 3375445) (lf 114360350015526) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 118759067680816) (lf 1204363)) (node (lf 96768433094796) (lf 16912449590) (lf 96768433094796) (lf 96768433094796)) (node (lf 13893165199) (lf 8855464078357723643962) (lf 13893165199) (lf 13893165199)) (node (lf 7584194661) (lf 14496325720) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758505101) (lf 12483338298) (lf 13758505101) (lf 13758505101)) (node (lf 33538930286629) (lf 139654083887216) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419557713788950) (lf 1080987063388209236) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007251) (lf 8117396132835138928654) (lf 2007251) (lf 2007251))) (node (node (lf 117657945956486) (lf 138547391594550) (lf 117657945956486) (lf 117657945956486)) (node (lf 1423205656064114740) (lf 837768490630168628) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 2089185) (lf 1022407284762116108) (lf 2089185) (lf 2089185)) (node (lf 1024123) (lf 114359142055956) (lf 1024123) (lf 1024123))) (node (node (lf 8338730055520019054755) (lf 1144037459580928096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 1008918473160097846) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 1022438072430329888) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244337) (lf 8117504229121800667168) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3359083) (lf 972881979022753852) (lf 188423)) (node (lf 97318524510351) (lf 123158993305676) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178595533) (lf 1144026463994544204) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 693631312455745548) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 16912449541) (lf 3288473615) (lf 3288473615)) (node (lf 1098979476296319124) (lf 1116988373153005614) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348821) (lf 1144050653250650196) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566517) (lf 6789077440436839301140) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 1026932874152804428) (lf 14563877015) (lf 14563877015)) (node (lf 12752191664) (lf 9298077846437966217268) (lf 12752191664) (lf 12752191664)) (node (lf 1585320401323032608) (lf 1022431474152505358) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 14093884496544902529086) (lf 101165136543766) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88858040197222780681601030) (lf 1117019160485757030) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980291) (lf 1135024762163740726) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738633) (lf 1022424878693253158) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391803) (lf 936838887815741476) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869320014184452) (lf 3375481) (lf 14764703804) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 14362001492) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966672) (lf 8855473095452583051340) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040911055) (lf 101164465455116) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 1035923580733145134) (lf 14027071633) (lf 14027071633)) (node (lf 66524279136297) (lf 927837186387722286) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117015867454570696) (lf 9372081014206750490710) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523800679) (lf 7674584206371291693076) (lf 8523800679) (lf 8523800679))) (node (node (lf 6241394715) (lf 1135020364721520718) (lf 6241394715) (lf 6241394715)) (node (lf 97926681115941660810297348) (lf 8412679166894570913844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811075) (lf 1044959918052671508) (lf 811075) (lf 811075)) (node (lf 3260681) (lf 8117288053041151606810) (lf 3260681) (lf 3260681))) (node (node (lf 7046766629) (lf 11677630510) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114897932) (lf 1144050653250650166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835899593) (lf 124806918275128) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342663) (lf 7969822193439333613606) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006739467) (lf 3359103) (lf 120959433146436) (lf 1006739467)) (node (lf 16174686377) (lf 126458870415456) (lf 16174686377) (lf 16174686377)) (node (lf 51133264076869) (lf 9371909873022863589454) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367919587504) (lf 6124994650483552600078) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1220629) (lf 1116991671687872519) (lf 1220629) (lf 1220629)) (node (lf 34638710399003) (lf 8412724199592309817390) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725987057749) (lf 9372026978707803340900) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872496543863466164280) (lf 101165002326036) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6241624077) (lf 139646903238740) (lf 6241624077) (lf 6241624077)) (node (lf 127008023044291) (lf 8855473082258443518004) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229124) (lf 1022425977399590938) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293463) (lf 127553684439066) (lf 3293463) (lf 3293463))) (node (node (lf 1433771) (lf 125356405981236) (lf 1433771) (lf 1433771)) (node (lf 8707854107422429315212) (lf 1026922976333430842) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811083) (lf 972881979761164350) (lf 811083) (lf 811083)) (node (lf 3490133) (lf 127554489745446) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548875) (lf 3490135) (lf 972874282441343024) (lf 548875)) (node (lf 12550791339) (lf 139650057355316) (lf 12550791339) (lf 12550791339)) (node (lf 100949364581849158054887438) (lf 8265105217603160948794) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941731) (lf 1022431477910601798) (lf 1941731) (lf 1941731))) (node (node (lf 11476770955) (lf 3506559) (lf 118760544075846) (lf 11476770955)) (node (lf 3959873587) (lf 126459138850916) (lf 3959873587) (lf 3959873587)) (node (lf 102762089264516544363790356) (lf 9150621001731984375886) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974965) (lf 7674566188674247294990) (lf 974965) (lf 974965))) (node (node (lf 810731505810817156) (lf 102263507337270) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124557991190806554) (lf 8486529190285791756334) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718556749) (lf 9372026979807314968678) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905775456441) (lf 990873288056471572) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15100813465) (lf 1035945570965700694) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489772093574) (lf 9298239976024551850036) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 15234973722) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 8117360113933724549152) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597603) (lf 3457381) (lf 990893079265771576) (lf 1597603)) (node (lf 129754184581260) (lf 117660227125306) (lf 129754184581260) (lf 129754184581260)) (node (lf 62128917192783) (lf 9372062984415078187066) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389501005) (lf 15571116136) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593089371192508422) (lf 14362001413) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93091568025198314593337364) (lf 6862999539014284247086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577667287) (lf 1117018059967332436) (lf 16577667287) (lf 16577667287)) (node (lf 1859795) (lf 8117423154432903200782) (lf 1859795) (lf 1859795))) (node (node (lf 3825410071) (lf 927843786745823290) (lf 3825410071) (lf 3825410071)) (node (lf 69823216672815) (lf 1116991671687888948) (lf 69823216672815) (lf 69823216672815)) (node (lf 2089175) (lf 1022425976460066828) (lf 2089175) (lf 2089175)) (node (lf 14020088513050675347516) (lf 8117288050842128351254) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15369281699) (lf 1117018060839911524) (lf 15369281699) (lf 15369281699)) (node (lf 15638012103) (lf 1080977167783411766) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 1022418281489170468) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 127554087092256) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3408241) (lf 972885277557686332) (lf 1368199)) (node (lf 131403519221903) (lf 138552156323916) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595473) (lf 8412724216084984234060) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523735143) (lf 84671790792716) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 17046683655) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 8412553062806469427246) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426865737) (lf 9298167937122211463254) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114405) (lf 7674539170375017906196) (lf 16712114405) (lf 16712114405))) (node (node (lf 14563942553) (lf 1117004866834595916) (lf 14563942553) (lf 14563942553)) (node (lf 1597507) (lf 8486430114392524308532) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 1022405086275698708) (lf 15101304993) (lf 15101304993)) (node (lf 17114783935) (lf 8117423158830949711894) (lf 17114783935) (lf 17114783935))) (node (node (lf 8486285992611741450374) (lf 1135039056419192944) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 1117015860944044086) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 1022438072832983078) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 7674728330355460833316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187973) (lf 3506553) (lf 8117540274411494113342) (lf 1187973)) (node (lf 11879702673) (lf 16643981396) (lf 11879702673) (lf 11879702673)) (node (lf 5704933443) (lf 9298239989218691383372) (lf 5704933443) (lf 5704933443)) (node (lf 9372026984762097385646) (lf 8560172032700990390284) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5570224147) (lf 1135002772535476270) (lf 5570224147) (lf 5570224147)) (node (lf 11511308765289750265880) (lf 9371873826633658515502) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1117015867454455960) (lf 8855473106447699329120) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7986667575) (lf 747678906030800916) (lf 7986667575) (lf 7986667575))) (node (node (lf 6241345549) (lf 123154362794068) (lf 6241345549) (lf 6241345549)) (node (lf 8412634141899923931268) (lf 9371909858729212428340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 1022418280549646358) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 101165404979226) (lf 3244303) (lf 3244303))) (node (node (lf 11879653543) (lf 131953073193006) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 8855355991966666555450) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063144) (lf 15235219512) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359055) (lf 990883183661121574) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 104465416306736) (lf 1204357)) (node (lf 11879669925) (lf 688182) (lf 11879669925) (lf 11879669925)) (node (lf 14027448519) (lf 9371909862027747311674) (lf 14027448519) (lf 14027448519)) (node (lf 1958091) (lf 15235334214) (lf 1958091) (lf 1958091))) (node (node (lf 13624270987) (lf 11678048302) (lf 118761215164496) (lf 13624270987)) (node (lf 12148170899) (lf 139653278580836) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 9372062995410194464846) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 90169483231246) (lf 974947) (lf 974947))) (node (node (lf 98966248267908) (lf 8926167094) (lf 98966248267908) (lf 98966248267908)) (node (lf 104466155389082) (lf 9371972905825460846638) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101305037) (lf 9298276037806919712880) (lf 15101305037) (lf 15101305037)) (node (lf 136904835801273) (lf 104463537258516) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2617548835) (lf 1144031962022789206) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 102260219002934) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 1022418281220735008) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 936836688792485920) (lf 3227943) (lf 3227943)))) (node (node (node (lf 303109) (lf 3408231) (lf 104465953177656) (lf 303109)) (node (lf 34637904994343) (lf 131953878499386) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418129) (lf 963882476215369804) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974509) (lf 6051198665889813790732) (lf 1974509) (lf 1974509))) (node (node (lf 927820697673220230) (lf 15301640197) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 99517816152213) (lf 8855247898978539700270) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1117019159478976596) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 8117504219226196017166) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 1080966174076698682) (lf 5972893717) (lf 5972893717)) (node (lf 140200551866543) (lf 8855274923874838855732) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843297) (lf 1044959917515800588) (lf 1843297) (lf 1843297)) (node (lf 139104597410012) (lf 7674593214670058078230) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 15369412773) (lf 1135032459483644004) (lf 15369412773) (lf 15369412773)) (node (lf 14564335817) (lf 138546787287094) (lf 14564335817) (lf 14564335817)) (node (lf 57731273498665) (lf 1022431475628900388) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424567) (lf 8117360116132747804708) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335879) (lf 3359091) (lf 13288128572) (lf 335879)) (node (lf 131404458745999) (lf 123159127523406) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085556881) (lf 9298167931624653324364) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735087) (lf 87970325725196) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715087) (lf 95666571755566) (lf 10805715087) (lf 10805715087)) (node (lf 34638307581975) (lf 9371783754641110941742) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297584074776) (lf 9298185951520720978006) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16443547829) (lf 720657308266528788) (lf 16443547829) (lf 16443547829))) (node (node (lf 3959644171) (lf 1144026464464650316) (lf 3959644171) (lf 3959644171)) (node (lf 13624713411) (lf 1008905279020630068) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 1022418280415428628) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195139) (lf 8117504223624242528278) (lf 3195139) (lf 3195139))) (node (node (lf 1384489) (lf 1144050653720461432) (lf 1384489) (lf 1384489)) (node (lf 51132727140421) (lf 1080989262411497526) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404873) (lf 124806381404208) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227973) (lf 127554355527716) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253521) (lf 3375485) (lf 120959030493246) (lf 1253521)) (node (lf 11879702673) (lf 125358687682646) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 963883575726997582) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 118756651761676) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 837768495663366196) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 1080959575597416494) (lf 16711622837) (lf 16711622837)) (node (lf 14832787611) (lf 9298240000213807661152) (lf 14832787611) (lf 14832787611)) (node (lf 17114783975) (lf 6789194534027151147028) (lf 17114783975) (lf 17114783975))) (node (node (lf 6241394709) (lf 126452763508820) (lf 6241394709) (lf 6241394709)) (node (lf 1630279) (lf 9298167918430513791028) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 1022438071759241238) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227925) (lf 104463939911706) (lf 3227925) (lf 3227925))) (node (node (lf 12416524453) (lf 12080037940) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 8265069188806141919290) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052578913616040) (lf 118753900298300) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178833) (lf 104464745218086) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 8117504237917893689392) (lf 1204359)) (node (lf 15906250917) (lf 15435874358) (lf 15906250917) (lf 15906250917)) (node (lf 14027448463) (lf 9298167921729048674362) (lf 14027448463) (lf 14027448463)) (node (lf 1663147) (lf 15235416144) (lf 1663147) (lf 1663147))) (node (node (lf 5167521805) (lf 1089590) (lf 127558113624156) (lf 5167521805)) (node (lf 1482805) (lf 139653412798566) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 1117010363385823316) (lf 65426915254295) (lf 65426915254295)) (node (lf 111830139851395718072385586) (lf 7674638246268285353998) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517546404981246148614) (lf 131950321729590) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860085) (lf 9372026949020989390894) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553499295948) (lf 1022399588180606988) (lf 138553499295948) (lf 138553499295948)) (node (lf 9187586568371679461560) (lf 8117459186528457113620) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013838499) (lf 1026943869403299936) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 1116994970222805046) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 1022425977802244128) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 104464342564896) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1351813) (lf 3178857) (lf 8117540271112959230008) (lf 1351813)) (node (lf 91277957943850287122169894) (lf 113263388508236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901283135817486237712) (lf 1080976068271833164) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980484301) (lf 8559955859918876213260) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 16107217008) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 1008901980485500974) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 1135039055815114836) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131061) (lf 120955809267726) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 927853682484691020) (lf 10268893333) (lf 10268893333)) (node (lf 12819243169) (lf 8265060178308352278580) (lf 12819243169) (lf 12819243169)) (node (lf 53332287299617) (lf 1022413881966198798) (lf 53332287299617) (lf 53332287299617)) (node (lf 139104597410012) (lf 828744798835245078) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 30239724199971) (lf 1080990363332509798) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 1035945568885194806) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 1022418281623388198) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309881) (lf 8117396144929766834212) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335889) (lf 3506547) (lf 990910671452045372) (lf 335889)) (node (lf 8781505959783715651726) (lf 136353267253326) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855446076609906966728) (lf 9150611993433217990732) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194319) (lf 7969741114352389636108) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879456909) (lf 95666437783598) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 8412634127599762243630) (lf 1515577) (lf 1515577)) (node (lf 136903762043033) (lf 9298239994716249522262) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147495) (lf 6493992585651732906004) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214813717) (lf 1026933973798649934) (lf 2214813717) (lf 2214813717)) (node (lf 55531042054213) (lf 1135006070466052148) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013430876934635680) (lf 1022431474555158548) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178761) (lf 120956346138646) (lf 3178761) (lf 3178761))) (node (node (lf 7046766631) (lf 102266258800686) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947140) (lf 1144040757645852726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803301) (lf 1022435874480783408) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211591) (lf 96768163708966) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646745) (lf 3473789) (lf 114362363281476) (lf 1646745)) (node (lf 16174686377) (lf 138552827412566) (lf 16174686377) (lf 16174686377)) (node (lf 48933972369429) (lf 1135020364117213262) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057660081) (lf 8117234003248553295886) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013756563) (lf 1026919677798285319) (lf 12013756563) (lf 12013756563)) (node (lf 1116994424494424216) (lf 8412679163596036030510) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 120960373571738) (lf 9298194966416557129828) (lf 120960373571738) (lf 120960373571738)) (node (lf 2039929) (lf 96766955749396) (lf 2039929) (lf 2039929))) (node (node (lf 4093812749) (lf 136347495596039) (lf 4093812749) (lf 4093812749)) (node (lf 98531217821732469624815622) (lf 9150611980239078457396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644005) (lf 1022413882771505178) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211543) (lf 118757591285786) (lf 3211543) (lf 3211543))) (node (node (lf 15637881001) (lf 12080283700) (lf 15637881001) (lf 15637881001)) (node (lf 8117504253868195217548) (lf 9371873833230728282170) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 127558583386172) (lf 892971) (lf 892971)) (node (lf 3391829) (lf 8117540261217354580006) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 120958090969136) (lf 1335435)) (node (lf 129754184630436) (lf 17046683702) (lf 129754184630436) (lf 129754184630436)) (node (lf 8781587041621250719886) (lf 9371972912422530613306) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389533805) (lf 15235481688) (lf 8389533805) (lf 8389533805))) (node (node (lf 918813498284261508) (lf 12483354682) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286613) (lf 138555109113976) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511405016791359471638) (lf 1135030259721961556) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007219) (lf 101164599672846) (lf 2007219) (lf 2007219))) (node (node (lf 117657878806662) (lf 139646903238710) (lf 117657878806662) (lf 117657878806662)) (node (lf 1564735) (lf 98961684086836) (lf 1564735) (lf 1564735)) (node (lf 15101255887) (lf 1022408384273760268) (lf 15101255887) (lf 15101255887)) (node (lf 1040507) (lf 118757188632596) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 1035953267547095140) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 1135019264605519926) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 1044959918857977888) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260721) (lf 114359947362336) (lf 3260721) (lf 3260721)))) (node (node (node (lf 319495) (lf 3391851) (lf 990896377800671292) (lf 319495)) (node (lf 105015240155303) (lf 125358016593996) (lf 105015240155303) (lf 105015240155303)) (node (lf 123709085573321) (lf 8265105227498765598796) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211047) (lf 7674539165976971395084) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957263) (lf 16912523388) (lf 5435957263) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 1135002771930923054) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882133) (lf 1144052852273938516) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564565) (lf 7010438369321756573716) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 1026932874287022156) (lf 10805780629) (lf 10805780629)) (node (lf 12752191648) (lf 9371864822732938641460) (lf 12752191648) (lf 12752191648)) (node (lf 1585320401054597152) (lf 1044959917650018318) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1720444884832141374) (lf 855766396733718550) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 88859811084653856798556166) (lf 1135033558861054054) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679563) (lf 1144031961552699446) (lf 1679563) (lf 1679563)) (node (lf 66527500738601) (lf 1022425978204897318) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440955) (lf 990882084149493796) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187975) (lf 3408249) (lf 15570108476) (lf 1187975)) (node (lf 62125695688721) (lf 15033172052) (lf 62125695688721) (lf 62125695688721)) (node (lf 8855446076609906933904) (lf 9150621000632472748108) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040911023) (lf 990868890009960460) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 1080959577006932014) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136281) (lf 8265069182209072152622) (lf 66524279136281) (lf 66524279136281)) (node (lf 1008925627905540248) (lf 8486529217773582450784) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800663) (lf 8117306064141126238228) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111373) (lf 1144027563976278094) (lf 1812111373) (lf 1812111373)) (node (lf 97926681115943860034904068) (lf 8486466143189543338036) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 811043) (lf 15234924564) (lf 811043) (lf 811043)) (node (lf 3293449) (lf 87971265249306) (lf 3293449) (lf 3293449))) (node (node (lf 3825606697) (lf 117659421818926) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 1144052852273938486) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899561) (lf 1022421581366280248) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375437) (lf 8117396146029278461990) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1812045835) (lf 3383707) (lf 127556503011396) (lf 1812045835)) (node (lf 16174686353) (lf 131956428636256) (lf 16174686353) (lf 16174686353)) (node (lf 51133264076821) (lf 9150593980134220103758) (lf 51133264076821) (lf 51133264076821)) (node (lf 8892402629997261095088) (lf 7305586271203111387150) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5704425491) (lf 1135006071070359604) (lf 5704425491) (lf 5704425491)) (node (lf 94905178124558541550665770) (lf 8855446057362144362542) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321749) (lf 9298276031209849946212) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466033208) (lf 855765297222090772) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1318945) (lf 1008923970718318597) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 9150620987438333214772) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229092) (lf 1022431474957811738) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326231) (lf 8117315077937450762272) (lf 3326231) (lf 3326231))) (node (node (lf 1400995) (lf 126455917625396) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898083468) (lf 1080966172667183162) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811051) (lf 12751495230) (lf 811051) (lf 811051)) (node (lf 3359063) (lf 828759092486406192) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286739) (lf 3178841) (lf 990888681219260464) (lf 286739)) (node (lf 11745452171) (lf 12482723894) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300615) (lf 8412679170193105797178) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941707) (lf 1022435875957178438) (lf 1941707) (lf 1941707))) (node (node (lf 13624254603) (lf 3539327) (lf 120959567364166) (lf 13624254603)) (node (lf 3691405347) (lf 131956697071716) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726248130400632852) (lf 9298194954321929224270) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958563) (lf 8117288046444081840142) (lf 958563) (lf 958563))) (node (node (lf 83572884127876) (lf 112159112134710) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911211163) (lf 8855464071760653877294) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 9298276032309361573990) (lf 6241820749) (lf 6241820749)) (node (lf 136905775325369) (lf 1044916484390223892) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15100813457) (lf 1035945571099918422) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 9372026952319524274228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 1022407286104293408) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 96767761055776) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 12348522552) (lf 7158066364012550996100)) (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (node (lf 53331750412305) (lf 9372080998813587701818) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177957) (lf 7969633027961332547596) (lf 16175177957) (lf 16175177957))) (node (node (lf 113811198713999) (lf 14362001415) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568007182266614972436) (lf 7600869301964008489006) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441649815) (lf 1135032458745249876) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 104463134605326) (lf 1859763) (lf 1859763))) (node (node (lf 5972893719) (lf 102263507550266) (lf 5972893719) (lf 5972893719)) (node (lf 12819325103) (lf 1144013269854765108) (lf 12819325103) (lf 12819325103)) (node (lf 2089167) (lf 1022431474018287628) (lf 2089167) (lf 2089167)) (node (lf 14020088513050675216444) (lf 87970996813846) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12148088997) (lf 1117018059967332359) (lf 12148088997) (lf 12148088997)) (node (lf 14027399365) (lf 1144027563506122806) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243941) (lf 124805576097828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473717) (lf 7674593222366639472676) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3441009) (lf 990899676335603772) (lf 1630343)) (node (lf 105015105904807) (lf 139651667968076) (lf 105015105904807) (lf 105015105904807)) (node (lf 123709085556937) (lf 8486511192379956658252) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927759) (lf 720652910220017676) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436088337) (lf 17046757502) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930775) (lf 8855274920576303972398) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426865689) (lf 9371954913417183887446) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712114357) (lf 8117261028144852451348) (lf 16712114357) (lf 16712114357))) (node (node (lf 14564139161) (lf 1135019264605519877) (lf 14564139161) (lf 14564139161)) (node (lf 4765294659) (lf 8855364995867386429492) (lf 4765294659) (lf 4765294659)) (node (lf 15101272273) (lf 1022407285298987028) (lf 15101272273) (lf 15101272273)) (node (lf 17114718399) (lf 104463671476246) (lf 17114718399) (lf 17114718399))) (node (node (lf 1035920284480454790) (lf 1144046255673950320) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 1135030259721961526) (lf 1663171) (lf 1663171)) (node (lf 132506789404901) (lf 1044959919260631078) (lf 132506789404901) (lf 132506789404901)) (node (lf 3547567) (lf 8560172045895129923620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3539321) (lf 8560262132181328658494) (lf 1253509)) (node (lf 16174686383) (lf 16912449620) (lf 16174686383) (lf 16174686383)) (node (lf 5704933395) (lf 9372026965513663807564) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 108861046964236) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 1144009971790233646) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289616048152) (lf 1008901980485746734) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810643) (lf 9150621011627589025888) (lf 1810643) (lf 1810643)) (node (lf 17114800375) (lf 7010510426915794632724) (lf 17114800375) (lf 17114800375))) (node (node (lf 6241624091) (lf 125353251864660) (lf 6241624091) (lf 6241624091)) (node (lf 1026930679425286276) (lf 8412724202890844700724) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 124804636573718) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 855768595756974106) (lf 3260687) (lf 3260687))) (node (node (lf 12416524455) (lf 136351119769646) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 9298077849736501100602) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 124807320944700) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440975) (lf 11140562982) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 107763951239216) (lf 1335429)) (node (lf 11879669901) (lf 14362001462) (lf 11879669901) (lf 11879669901)) (node (lf 131405666967751) (lf 8412724206189379584058) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958059) (lf 1022435876628267088) (lf 1958059) (lf 1958059))) (node (node (lf 11476885643) (lf 12080685108) (lf 120960238452816) (lf 11476885643)) (node (lf 12550824099) (lf 131956831289446) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 9372081009808703979598) (lf 48934106587207) (lf 48934106587207)) (node (lf 974931) (lf 7674593210272011567118) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 123154362794038) (lf 1237015) (lf 1237015)) (node (lf 102816283967642) (lf 9298194936729743179822) (lf 102816283967642) (lf 102816283967642)) (node (lf 16980386013) (lf 9372081028500401651824) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933528) (lf 7674728321559367811092) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3422855203) (lf 1144031961552699399) (lf 3422855203) (lf 3422855203)) (node (lf 5973286983) (lf 1008908577555300406) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777095) (lf 124805307662368) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260711) (lf 972865486348320800) (lf 3260711) (lf 3260711)))) (node (node (node (lf 565253) (lf 3424615) (lf 107764488110136) (lf 565253)) (node (lf 26941189316623) (lf 136351925076026) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 1008918473160163404) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980484325) (lf 666609714691473420) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 15301927012) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973625493) (lf 9297969756748374245422) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650887) (lf 1135033558256894036) (lf 16577650887) (lf 16577650887)) (node (lf 8389599349) (lf 114358739402766) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825475609) (lf 1116994971095728186) (lf 3825475609) (lf 3825475609)) (node (lf 139650796044462) (lf 9371783757939645825076) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332555800657) (lf 15234859020) (lf 53332555800657) (lf 53332555800657)) (node (lf 16980541676) (lf 8117315072439892623382) (lf 16980541676) (lf 16980541676))) (node (node (lf 8412526037914533249156) (lf 1144039658604183652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 139646433132598) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642343) (lf 1022435873675477028) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473719) (lf 96768029491236) (lf 3473719) (lf 3473719)))) (node (node (node (lf 598023) (lf 3391859) (lf 972891874627551292) (lf 598023)) (node (lf 7010555477762724118670) (lf 125358150811726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579089) (lf 9371954907919625748556) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449731119) (lf 738667308729532428) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 837765197128482862) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 7600977388355065577518) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297449857048) (lf 9371972927815693402198) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1135043461982748852) (lf 7674566191972782178324) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12550627475) (lf 1008919575154917454) (lf 12550627475) (lf 12550627475)) (node (lf 13624729795) (lf 1026919677798547508) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 124804502355988) (lf 123709890961569) (lf 123709890961569)) (node (lf 3416479) (lf 114359276273686) (lf 3416479) (lf 3416479))) (node (node (lf 2751782949) (lf 1144052852743716988) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 1117018059967332406) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 1022424879364341808) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260741) (lf 6789194543922755797030) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384593) (lf 3391869) (lf 127556100358206) (lf 1384593)) (node (lf 16174686383) (lf 126458199326806) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 1008919572671791182) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 120955675049996) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 98964972666932) (lf 10403111059) (lf 10403111059)) (node (lf 136901614280857) (lf 1135002771931168814) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832722075) (lf 9372026976508780085344) (lf 14832722075) (lf 14832722075)) (node (lf 17114783959) (lf 792714902304587796) (lf 17114783959) (lf 17114783959))) (node (node (lf 4093911053) (lf 126452897726548) (lf 4093911053) (lf 4093911053)) (node (lf 56630151028807) (lf 9371954894725486215220) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076771388835266596) (lf 1044959918186889238) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 8117504225823265783834) (lf 3277077) (lf 3277077))) (node (node (lf 15637749925) (lf 102266661453876) (lf 15637749925) (lf 15637749925)) (node (lf 130305886822541) (lf 8412643141396086767674) (lf 130305886822541) (lf 130305886822541)) (node (lf 909421) (lf 124809065988156) (lf 909421) (lf 909421)) (node (lf 3244369) (lf 108862791794726) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 114361021104176) (lf 1335431)) (node (lf 15906250893) (lf 16107044918) (lf 15906250893) (lf 15906250893)) (node (lf 13893198023) (lf 9371954898024021098554) (lf 13893198023) (lf 13893198023)) (node (lf 1071986468854513834) (lf 1022438076188426328) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 9887797105876965343236) (lf 442375) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638579237) (lf 136355548954736) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 1026943867054456916) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023669) (lf 8117360104038119899150) (lf 2023669) (lf 2023669))) (node (node (lf 83573018345606) (lf 131950455947318) (lf 83573018345606) (lf 83573018345606)) (node (lf 8389107771) (lf 9372062977818008420398) (lf 8389107771) (lf 8389107771)) (node (lf 1843415) (lf 1022401787203895308) (lf 1843415) (lf 1843415)) (node (lf 1121531562716496056) (lf 108861583835156) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11476983971) (lf 1035951068658057312) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 1135009369000722486) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 1022431475360464928) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178801) (lf 107762877497376) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1613957) (lf 3228009) (lf 118759604551736) (lf 1613957)) (node (lf 91277957943849737030778894) (lf 13690896460) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901350691461164236816) (lf 1117004865827668044) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2072813) (lf 81373255860236) (lf 2072813) (lf 2072813))) (node (node (lf 1140973581) (lf 16107233392) (lf 1140973581) (lf 1140973581)) (node (lf 828761849185206420) (lf 1026916379263418414) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076770979996205891734) (lf 1144046255204073556) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 127552879132686) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 112159112200268) (lf 10805780631) (lf 10805780631)) (node (lf 12416589985) (lf 8486421107193269551156) (lf 12416589985) (lf 12416589985)) (node (lf 1585320401323098192) (lf 124804099702798) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2089087) (lf 7674674279463350894614) (lf 2089087) (lf 2089087))) (node (node (lf 56628540137507) (lf 1080990363466727526) (lf 56628540137507) (lf 56628540137507)) (node (lf 5302231115) (lf 1080981565829988406) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642341) (lf 124805710315558) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326265) (lf 101166076067876) (lf 3326265) (lf 3326265)))) (node (node (node (lf 598033) (lf 3539315) (lf 1044953867785797692) (lf 598033)) (node (lf 8781505959783715618958) (lf 138552290541646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8265082710607389065360) (lf 9298185946023162839116) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194287) (lf 7969786150348663422988) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940557) (lf 95666572001326) (lf 14026940557) (lf 14026940557)) (node (lf 31339772813353) (lf 9298077843139431333934) (lf 31339772813353) (lf 31339772813353)) (node (lf 136904298930377) (lf 9372026971011221946454) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121147479) (lf 7010501419716539875348) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214813709) (lf 1035941172919189582) (lf 2214813709) (lf 2214813709)) (node (lf 55531042086981) (lf 1144013269855010868) (lf 55531042086981) (lf 55531042086981)) (node (lf 827491) (lf 1022435872601735188) (lf 827491) (lf 827491)) (node (lf 3211529) (lf 720660606801412122) (lf 3211529) (lf 3211529))) (node (node (lf 3288670245) (lf 112161863598126) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947084) (lf 1135039055815114806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388489) (lf 1044959919931719728) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260743) (lf 828753594928267302) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646761) (lf 3506557) (lf 8117540277710028996676) (lf 1646761)) (node (lf 1450129) (lf 139652339056726) (lf 1450129) (lf 1450129)) (node (lf 51132995625029) (lf 8265105228598277226574) (lf 51132995625029) (lf 51132995625029)) (node (lf 132506789224625) (lf 8559955861018387841038) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161240211) (lf 1080962875541815348) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 9298122879135705120814) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 9371981942711529554020) (lf 1810525) (lf 1810525)) (node (lf 66527500640313) (lf 7010591491709087449108) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6241296397) (lf 136348502523988) (lf 6241296397) (lf 6241296397)) (node (lf 127007486189767) (lf 9298185932829023305780) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108474179749) (lf 1022418280818081818) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227927) (lf 8560280126788628873242) (lf 3227927) (lf 3227927))) (node (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 963872580610719802) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909411) (lf 1859644) (lf 909411) (lf 909411)) (node (lf 3424597) (lf 118758396592166) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597579) (lf 3375461) (lf 127555160834096) (lf 1597579)) (node (lf 1062946280492531852) (lf 112162668904506) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1712209) (lf 9298239979323086733370) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 1044959922884509788) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 13691314252) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 139654620758136) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419007622332438) (lf 1144037459110920276) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023651) (lf 990869989521588238) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 139646432886791) (lf 1253401) (lf 1253401)) (node (lf 34638576148527) (lf 1008905279020384308) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114603735) (lf 1022418279878557708) (lf 17114603735) (lf 17114603735)) (node (lf 1007675) (lf 8560280123490093989908) (lf 1007675) (lf 1007675))) (node (node (lf 10773132748219717271556) (lf 1035953267681312868) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490512069) (lf 1144026463994478646) (lf 13490512069) (lf 13490512069)) (node (lf 8781695141208057757862) (lf 10738229280) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309873) (lf 8560262115688654241824) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3457387) (lf 1044939574134423612) (lf 581639)) (node (lf 97318524477583) (lf 126457528238156) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595529) (lf 8486466156383682871372) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523751535) (lf 7969687071156861091852) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731789) (lf 16912449543) (lf 2214731789) (lf 2214731789)) (node (lf 1098977826827436180) (lf 1144009971319881774) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348809) (lf 8412724221582542372950) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852564533) (lf 82473304375316) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 1035940073407561804) (lf 12416393365) (lf 12416393365)) (node (lf 12752126112) (lf 927840484922605620) (lf 12752126112) (lf 12752126112)) (node (lf 12986944727638820388896) (lf 15234875406) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1720444884832075838) (lf 990874387568099350) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 88859811120682653817520134) (lf 1135033558995271782) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 1026943867054456886) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 936839988602601510) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473723) (lf 11006345252) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253511) (lf 3424633) (lf 7969876249829001691198) (lf 1253511)) (node (lf 11216124826914795094032) (lf 15301640276) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855446076609772716176) (lf 9298194953222417596492) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718415) (lf 9395732492) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 1116988374025961518) (lf 1204243) (lf 1204243)) (node (lf 11511025036863824265240) (lf 8412643134799017001006) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1117015867454570648) (lf 8855464099248444571744) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8523800631) (lf 8560027921910960783380) (lf 8523800631) (lf 8523800631))) (node (node (lf 4093861909) (lf 1144027564110495822) (lf 4093861909) (lf 4093861909)) (node (lf 125907840311491) (lf 8855401024664405458996) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 1022405086409916438) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 7969786158045244817434) (lf 3326217) (lf 3326217))) (node (node (lf 7046832169) (lf 123156980039726) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 7600977394952135344186) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 1022431476971077688) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440973) (lf 8560118003799113007142) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1812062219) (lf 3408255) (lf 8117504250012521594950) (lf 1812062219)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 9371954909019137376334) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919390896) (lf 82472901722126) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5704687637) (lf 1144013269854748677) (lf 5704687637) (lf 5704687637)) (node (lf 94905178124558541550665754) (lf 9150593962542034059310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057741) (lf 9372063007504822370404) (lf 68725987057741) (lf 68725987057741)) (node (lf 113643491687329514818043960) (lf 882786895388966932) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6509830169) (lf 1008923970718318599) (lf 6509830169) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 9298194940028278063156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8707908163813707907236) (lf 1022435873004388378) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178785) (lf 91270202834976) (lf 3178785) (lf 3178785))) (node (node (lf 1532075) (lf 131953475846196) (lf 1532075) (lf 1532075)) (node (lf 1695823) (lf 1116994970223018042) (lf 1695823) (lf 1695823)) (node (lf 614443) (lf 15235268670) (lf 614443) (lf 614443)) (node (lf 3408215) (lf 8117396151526836600880) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p31684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5a472051fb8caa10ec33f51f986460c7c48e518f8ab2192437191f890df463c43751f98372162a8fbc52708ad44be38d912ea24f04ac89349239246141449351f5a27608d28f9c6b70c421c9638d8724a3d715848f551f18dce472a8f7cfbf1e120a7c81351ed82ba35ca393c71b0e4d42ae0fc90aaa3d7172c37491c6a3d306c48f3c25b0469479632a84410cfd478e2e591e18ca219ea897c7250d2344bc34847e990961fa27abd1df1c8e05747ab51df82aa05a471d51dd85261aaa8edc71f03f20c7c17e51d991fa475e17682b6a3ab00c401a91d384f208928e8c60f0cfd473e3ca87bea1bb437434a51cd839e371a8e5c6530e91472613c867aa38f19442ce482f8cae09bc33d47e7905e21843f3482590962092052c03901491d6642c875900b5468e8d1805aa34f016c8d3819ea38b208c4308872a36f060c8db84cca38746cc8d88712a383201c3b9c8690ee546fe26c8078a363050c8d8484f90e2213c34a476b90d61daa8dec0e1022546ee22980788f5b21843d651b98d7e214643088510d291e8e43887a290172164405476390d21d8a8dbc80b10b21e023a0c6db0c8a12dc1b6874122ae16228dac7b90f7d200e3708499100616223b0c86b0ec146ce0a291b181b201e28d7c32106462af28d6c0db00f125561b88954a3571fcc24351a980b606848d3c7870ead133e267875b80b61d6c40651a3a3461d628d2c80b234721643f749b3935e26cc03c51a1828e01e28cfc27d04f601e28cec2670cae09528cdd18709ea185c238846f040207f401351998dda19643a451978e3e0c8440d517ba2f61d22400c861100146560a381f101ba01e23e0c7c70f8144ce131825090f7098c12a48318f5e1ee642588308e771c7c19091328d2321ec3dc871d0e761a4417e5193a1a621b28c8d1550c2d463e4388814a31b0dc470647e590fa1f9289ac5592269462e36d86450e71462606780aca30f184435284f4a30b0dc42c450cda19a0c228c1c6290e5d460621d841ca2ff0eac03c515b883e169433c5099a1320c3c84d828f22b5431e39887330d3a431a8bec75b00b5426630a8209041642623dac8110f6945ee3518308a2f318fc39c483f8cae19fa300c83f0c0145de31691678786459a3a7c74f10dd45d61028327061945ce10286168e7f1c7439f517180e201d40c4516f8c961cfa8b6c6552225206e36f873c8ea31d4440d512580b64494173516b81de047226fc63f0dbe1ce226dc4db00ea137a8b4c64d0e3a1b7c192873aa2cf195430b43c1878a0f0401351658e3a1c8c8b1d13d22c31c7436d86450e7516362ac858ca2bf07a40f1857c907715842b281c48ea71d4c41d8600a147157c34e90a321e607a42be515b85220f248ad515d8122053c8adc3c7004d0efe1df83bb004d456631b821ca2af44e444051558ac6159401351538dba1ce28a8c8750fc3212c3f0514f8a2618d4399514d8cda452e43788711089452684f8842a28f18e488951458c7e450e38e873aa283081412a513f8abe18cc889513da25e21ea89dc79322732184417513783f208d241ec83d0c0144d61b8858c900720c44258802a25b1d048968234a2670a1417e513183f20a1418247398e3a1ce2897c87d10d91e564258794a25b1e544258882a257070c32e81c6a25301140e1865d21e5449e172805b224b1ecc3adc8410eb5448e022859104820712160c03503c606440d742b7856e1a74160423d808a079411e81c2a24303b407586aaa23f0a241845005866a40140bc90188943128425286aaa23b00cc09f8078a20716541d29102a237011c1a783b906fd44660f281e30439445e318862b0bcd105e20b834f06fd445684b9115070a0e0c206834b07e544561cf83a107e5425e20b9096a22707fc30b51118cb6443e1dc8616a1ff07ec87f5103808a440a082c0e9020944360a9830709e6185a885c0e9027e0412884c09d220f07ec31c9105877a185a881c1c7004a0e0a254c4af09521aaa880c3a1081a117287fc65d04a543f602383a500f143ee7d286691f3943e601890f781d20abc08250f5813a18e410e478790d61e1a879c1e3008a06440e350f1847a43be02281e503911f4e43487d2a1db1b9c87450eb888e01e2874c66106561d22873c1ff04460874187808301aa0272872c62f0d921cba871c2f105e601e2870c3af00f1437e86f872b10da1d4c3dc884d05fa17f434a50df8be217d434a82fd21bb214443087bca1b7039c08550d980da137286bc4630976126286ac3c70701434e43e87b8a1a31c7414286df060a42c439d445ba16614da22ac45500e2116a867c421076e0f5a866c69d0e5d432e0ff830ca19318dc11050c78c120c22862c289057d430e25d8536a183157c2bd50bf8c121cd285ec77710b21d9285dc3bd09e942e631a83bd0e6a1a6c27a50b785da0aea85ac3a90e1d42ce84f8812a15b1b0c3ddc6370e5d0c0638e90ad0ea621b418087bb0e9e21fc39e873f0d0a17bc392430185fe1a2c18050b190fe42be43887baa15b1c743dc887b05fe1a4439e50ab85060bf2180c3010bea1c92854c3ab0bd5429e10e833105711fb63b188690fd920f6438883ca14b0a1418150a3851e071a850c34b073e1b141b3509f90fa21ea84ec7511109426e27a86a9061d426627a846f08e2009a84bc34f070d17961db83710805178e2f180770bc9) (ReplayFast.packedGroup 6 0x156437188508417082c18652ad8b4a1672955c205223d4aa618c92a78d761c9a952c8230df94a8e2f88722a54304748b580f106154a7e3ae886ca53b01dc03984e4a53706e47f652998d5e483a94bc281165942de36390b6a52b18541105293850a0bfa948c13b02354a3e9478b850626307a947c319062e2cb2946c1e703914a2e037807303114a262d2857ca50f180c304917aa50b1a5c34e87490c1e0c22941c143031201bc17a519182a2053c1839190a50317dc39c527f80da117a93ec289057549ee20f853aa4f304dc08b523f88c648fa93bc1ad24eb18cc2c1527386524982938c463090549be36e84bb0e7a42cc29c526d83fe0c22935c2890d55468e3fb882310a2121c14c86fc886b0e6c0f091a3086949a643f92678e9e1c8a932c6210d6e1c8a931c08b016549860ff911ea4bf068c10e515f8dd2457a92ec6b90dba12ec92dc8130a7148861939220902b0bb43884813902a204c3a7909f24b31c8c2f787388ffb0db424c47f986ae188c35e846309061fe43f988250ffa15ac24c92578b4a0db42cd524b89ce1aaa8afc5c90b361684301865d22be492c0e15255a27a1c92929c65d0b35494607f831909121cac927c7fb10ed493637485c90e1e1c4425c82f109320db42cd85a10c0644ac925c1910af949261a5837ea42b13fc9078421237b46f443b45138a264852923c6590dda0e8c1d8859aa48b07a40e1524386321caa920c3590f8a016a91fc4bd093148f631786c90e5948ee1d183a50e1d48e643586f9246f207442d52359f423e642498f268af7176c2bd523385aa0ae290bc62f242d48c604480aaa45f1d3c42e522d81de48ae09c8116a45307d42f352278d6216a437d522584aa095c10181c6a44704fc0845221840a0c2290fc31310ad1e7e3ab879f04bd48762d491158c46445290dcf47092641a290cc7730e99485e36490c0a42b18d43965213811202b2134c26d04d201e2908c4830ff6209a907c4ff23ff189439145e5884217928fec0d10161477e31a872ea3a7036c0c451bd8ea214da861c4fb218546c60f985e6a30b09dc1398078a2631acc26186f8a25b1d5c3cf8260a22b0d5c2b5510989821be287bc1f9060943d606780b0a1bf0d2c1c1483d907a20b286ac4bd0df11d0638e8740a1a31c7489650ab8e36437a852c26521a9428e2af91fe90071564401487d80624422438c03121e915ee2af857a90d71b848c24869808e4452430c32121a1179632385e490bf05b48fe485982d6477a42bc71f2155215601d91bc90a718b48e9484b83e246c2424c0452145210618f913090371c7440d4837827e43da2b5c5570ad516262ac8588834300b40d0419f805a067a1acc02f06b10d6e017835a812f00a404b411580760452089c03b0225044601d8110820300ac08040a38072028a0dec03d037906fe01e81be837700f40dd435d805e0d72415c71f21490dd601f837486e700fc1b9473d8e3a1cf22c5c5590b151fd643887f4904321c4410475d90fa1d7240ec87d10551ff643e87fc8f9f21043e7478f90821e3a3cec8410f391d9e42087668faf21043eb47cd90b220da3e3c8590f991e3642c878c8eef21643bb476d90b21db23d8c7c70f611ea63e387a8900b207440247fb903a1fea3f1c81d0fc5180642586009073212c424482390c2217a3d2c8610f491fde43087f68fa3218441147c58f8a1f42408c7c51071203e3e2880e8fe31f143f847db8f8a1f6a3cfc8110f3d1e4640887908f1320443c4400990d600223e5c86b0f951f0e43587c28e9721a43a5478b90d21e2a34ac8570d29213642a86948ebf214c34a475d909a1a5202dc75f00b51d5e3ae805a8eab1d5c02d474d8eaa016a004c74d001145be38e916e85fb1c7c17e43058e3e0c1217fc71f05fd0c0e38f83028e471c6c391472b8e361caa394c71b0e5115b62ab856c8adf155c2b74407808e101a902c041240946260209188a38f15848e351fb8c5647ea906c1fb2339448e0f29122a253078c894512b808a44aa8afc55f22bd45660ff9158a2d7010c8b551538c96454a84bc047212d105e0238416a21700cc885510383d2440a082c033020943e609f90f8838701140e141c5808a07120e3c045038d072e02281ca8707011c1c14387808e0e1a1c0c04707010dfe023837e870b011c1c241c9808a072285cc51121710276018809c833715940cd43518ac60d42085c0330215041e0198106815f010405740b3808202ca2d1c5610b45436e01990da8233010c08c411d8086047208dc043023502c602080b08157010405540ad808202b2084c0330211045e0218116821b00cc086457d8abe15f22c0c55f0b0116862b085a08b3f15842cf459d8ac216722cdc5610b3506be01a81ae86cb00dc1b24363806e0d8a1b4c03706d10d9e01b836686d700dc1b5457f8abe15fa2c1c55f0b05102e020840a9077011441d50a1806e4282905c3c30c2d1d2e3a58008a13b1aac07c909c88db184c10582090d5611ae235846d004d48267c990530a6a416284ec6130c22024c8aa47eba13a1faa205c0d10816481286ac1fb01a2035c12990f3043d101e20390d4a40f1a6434f870ea40b023405652038082011412952018d8a175438751ff8aca184c0d7821ea16b155c2ac8cf48e333a9c1178fec8af71b1485a857a8e2f1c5c34b8718a37f135c8df51fd82aa)) (q (ReplayFast.packedGroup 6 0xfc75590df1d52509c87991031d1a160475b856912d2260425e89a6a84f440ca1381390e2d509e08c910300421c5ca12c1e7038d4d662ca85990e1d19d601e8e93007e3aac69f852d0a6a3abc1d0840d26b212c420b8385004600942ca8597023201cc03681c32202115c315867b047219d2a11c1af058207bc2ce4209851e082418454218b4649142cd541f8b0607bc8604acf88521094567541d8c620d7c2c1541b8c72088aa0cc1510415505e0a08104a7671ac49d954158dce4fb2a09c0db01ba0cfaa08c62b089e034c1fc50b389861b4c8598538a81f033491846758cea19c430b540d8d020cdc38b540ba1c601e42f08716a8131b7c8a15407804206ba8dec4fb237a20ca973c681033a4b9aa02c6210b5248caa01c65327d9500692a87388d07467c340c6830c061a029ffc62b089619e2435c55910d54a969528816a7fb1c8c91786f8a7f70a04372875c8b63076c2d852398c8215642d79238a7f321d441c866aa7ef068c85353f589e242629f9c3b708054fc62d2866aa7df16dc37c51118ac244429f6c3290e914fae44088230df14fa63e0888722854f9e3b08798a7cb4ec437c53e38df248dc2c453e18f4621729efc50f27bb18dc39953dba28617e417e53d98f4a208c42882a508eb11d437e53d78df64f564118846a7a71bc42cd53d18b8e4f3e328867885330a643ae53cd87560daa9e5c7ad021e0b429e4c42108aa423a9e3c37110054f1631a92e2a787169412d866ca73f18fc36985b7273e450a9e0c21d044609dc04e53bf878e0d92584c61d16121adc9e08722a467220c4408825104615b437d819d24652c2630e8b09277e4f0628489daa77f1ca439183170d722b029dec6a305714eae9d588829613187458484f70a124ef439286ad0d762aa457488d711aa42640a781ad214f0a2485353bd8a1213dc18c8aa915d20a2436688d711aa06b484c93bb829e429e86282b9027e041a584c61d0e464aa435686af0d722aa45848289214d4ee60d686330439429e85381ad15d1429e17682b896130a2458481ff0c66429a9dbc82110894d069a08880a76b16dc2b693b10df54ece2db856aa763208442e52f1904a4bc29d7c2250442068c1008026a75b140c18b8728a75720e433653a98d760c5439250b3a1661ce29d3d1490e714e960a084dca74711a435552b58c664ad29d0cac115670c84559539fa29219aa419c4fb0d721c8a3d8d18f037220cc3d882d2a73b17848ea8078a737036c2a98188a73304649cbc0f301e21aaa9cac081019602749a880ab27270ee43319374a72311fc9c7c0e102014b1e301860d07ed0ff62f392c70bd90fd61fe860707e94e361f883e10c2d4e2e1478209061d4e2609e8106a70f18cc2be53858272079c17a45718ee604421f2c57107ca0d929c1c2af0211445e31385e8a21f1b342c147db874a165488b910f07011e2e3ed877c8b7311fc1a383588b6300f4016818d0b6206f43c587850e9a16e40d044e380e6138a9c0c0dd08bd4dfe1f4845ea6fb035c22e537b8222001c0dd5379874a0e129bbc6030c1a0fe29bac63925b94dce3e28770a353051427145b1805a16c42d391a8a6e34c7c08384e50d8e44828a6c61d22994dbe303861504394db631b936b8d961cd21f5c3dd07d6185a9b4c1d9005a00ec092917ca6cf104405753658f721d7a9b1c57706cd4d8607a86aaa6bf06540d742b583de008489082b50aea06ba0f1c1e303854d762bb85eca6b703a40835359881a12c41bf5357810602729aac34b21be17241b353538dde1d229a8c081019602b2346c68d0d264d3e8a1934da1620bf29a5c0852693035c04e534783d606ba8a6d14d0e454d1635c84fb0e4d45fe01b917ea68715dc1b5534190461bea99fc5ef2285437686e8856a67b1d7442d533b850a42aa99cd1c50ad54cde05d80b91f014cd603f80a49d07031c05e8e82a66700ac017802d1db14cc61cc8e12a65f381c6e185871c314cb67c290190a6a4052995d22f0e4d494635d9250a1bf0e7c86f5329904622020cfc18d033d4c9e1b383f2a64b00dc01883f6a6471cfc990d0b30a754c7e0a0810ca63b051426e807103114c6e3dd81ff0d3a0c3a98cd13d0e514c5e148830ea62b12ec07f931388c6121a988c13702354c3e06680b0a61b196c30b530b86a2009a984c64d22854c1e3d282a4a60b1b2c144872f0c120c3a981c0ff05494c0614092aea5ff076c8be52fd8d5e1c9a97dc30b061a1a8c3078748a5f3188c96d52f7a2fa203426552f581de04625f8c28105a12f965f8842117c94bce0ce83530b05434632690d0a5e306742b6437d8cb61bc41be859aa5df0ec42f652ed85022142975c31510ad4ba635c8726a5cf16942b6528786524a14943872ea5cb03640c452e38d961cba970c1fb04414b7e0fd8254a5bb07ec30b52db86ae15ba96cc1ad057d4b5e59c8421168d11b6144846d223d0f061e08616a5ab1aec90752d38e4644f439e52d184460fb42c152cf8fea21fa966c4d125814b2e37886aaa2bf1b148af52c98102009a963c6e90b454936362924ca58b1ba495c52ab864e4aaa961c32704c60cfa960c6eb2571490e35d9242a14f06b48538308a57f1b9c95c52bd897a126a94bc285252d4aee25e8482a5731b1c1768712a56f183c88f52b5835a15f2959d157231d4ac637181b9231e20c641882cea55f) (ReplayFast.packedGroup 6 0x2a02a75c289216d53a631c83f2a9cf06940cd54e189fa5382a72c5630abe01d41b354e3819a484a079c0f325ea13d2a70c50314cd537e09e810726b603b427a54dd803e008c237815309e9536e31581f30cee45fc1f954d98d5e5002a6bc50b0a1230ba430c1f910c15356328859aa9a71a8434d870e90070dc42d48802901b45f440684cca9a3189c2be5361a94e044207bc0f726c1533e1088616a99b0fac04e54cb805e0e4c8be54c9874601e2a63c7070e164482a62c41b26a151661f3809c8ce7035ca2c4225875e18cc33985ec8437086c3048224a9870454a60c78b06e952fe14a8100a97b15dc2f454bb80961322a5cc595038d52de1d58366809f013c0d754b587da0272a59c1470e1a0ec427054b181a60272a57c34b073e0d8aa56c3e708ad52ae0fa8078a95304940f0811105ca529e3da877aa94b1754313867aa9470204065809ca943231c4618078a93f020c438547f81d251faa4ec00d002a01e2a4dc00b002601e2158d121020d0aa615882a90d555266036807109c9525e1d680db08ad10262a584090f015256427882d0b19524e1f68362a92300fc1a39240a91f0aa40d74087810a021c30b548d8aee0d929b1c3ab26c5522e11780a2a91301ec1e78096a90f00c406980788fab0e2c1a3837306b21f2c3ea42458d5e1c9211dc23b048a185aa42c4930225520e036807508ba18ac22b535d87564d7297fc54503111d5e3ab87b505bd06fe3c881be895701d40844119805a049c01d839d25fd03ce25580f3023152061c2838700e2007c057547f8282041a86cc07121b151f620d92128b8b03142e2547b88ba115c31583faa1c303748705479847e071400e80aea8ef00bc1ca917ca8eb01fc0514e298566269a42cc8591c52056471754738d961b240d754458c6e5112a33d46702de056468b5471892635baa37c56d28db2084416546b81124552a2bcd7f0a6a35f2652c613194936966a78da51bb60a846a651cd817234ea652c22328c20882096cd45025a3662650c5af1941318e09080e10221316e2b08c5b194a0d5c6318c5d8b4e317262dc5b70b52316c1ab8caa96eb157c2b08b7116ea16bc5b94db1a8ae47346d8419f8542067a094c1310252355aa20c6130ac21594a2054698196020405554679af2055c69054659bb605bc68f5463806a00c4111545b8c261a9c2af85650d32088410e859728b50b9e8be86f70f660b9aa30c55f0aca4d1aa2fc14109c9517606480bb1a75516e15d81ae970704d4073810696fb2e0c5be4d4fa8b6353c14d8d46a8b70a7414f8da6a8b30fa404e545783b607546d14da9805e00b46d45455831a469aa29d45302d605646a154539a9e05546bc5451817e031c693544f87da0da2a26cc9119293546015802f1aa1512e009805d0139512610e9447855e19d2a22c6990e5d510ea178106a88344640e34dd7a7aa19b26e3d4411bae07446e3544183be07546d9543f9aae14d46aa543d87461392a1dc677245135066a984931a814e7e30d939e995b04f40864ca58abe15846598c33994a169c6564c31986e30cc2d48c30a873044c8e084c8a86f03a40854b838b4e2e0aa1ac0b722f950ce3b180a28ceb157c2b28674a86316a42d78cdea85f006c04e4d938ad2364a091c123022535a601f803b1ad150b6062912c9927027400d81089923157c2b08c930b523242a15c69f0d4a15842b184b7081a0e02a14ce251c3a1bdc6f25427a84e14d42998e16a84f38442988e0ea847157c2b281ef035d4e16701847f1c394dfe20a9350a56b157c2b18366a477019403780d701ba428a8dbce1d1c2a14d46d04ea987c63a361d3836484eb09d40fa867a9a570b246af45978066165a4d3c13f021925d602d87c506b925a61178af091f7157c2b0806300c2179a47ac8f51a5605a46ac48f582da05c468945999c3e056c2cc47cf81ae4dfa2e2c7590b891f3616082508f03035c22b475b8d3e1a6491d467583da06ba2cccd831c3e05b40b88d5b1a5a165e074808322a915e62af8561096b01d403985e689630ebc33b80dd08b912b631f86d32285129e36692b4809300ec0248e7e85571d6c264413b821239e2027c633218101361a58366809300fc75584b10091012e3e7880c8093012403a811a8093012c759803f1d5600f474991031d6e0474024803f1d56008c01080e7070639e4026804f0d9a0d9c754847f12ea25a437b85691d3a0ac4746404f809200f474993851d3a1bdc4ba88fb08fe0a7c7548e8d0af20d9a026c03f1d5600f474985970d2e1b1c85086c528463aa4746847f0ad225a2025c03f1d5600f474991031d6e012409d83a30232138407386c721421c2c3628e791d523a741608e8d053e15a447a4049807a3a4c01f8eab1a7e012409d84a70746046401193970b320e0a024c03f1d5612c402493111d11012601e8e93007e3aac69f804d095a12d43559397033201240e38073022d012601f8eab1a7e12d425686ab091a3acc33a803d1d2616549ac8eb700921bdc74e938505563a8c0b58e7880930124025804f236d0136759803d1d2600fc75589a70b0a16542cc9359009a3ada2e2c7810305013669f93970cea00f4749803f1d560124025804f009a509c74e86f712ea046403a81351cf2060c23f87811d521f341a585c50ace0d9aa13c139270a046414680f30d55269e759803d1d26))) (q (q (ReplayFast.packedGroup 6 0x4ecaae4c155090d571e02280470b45087e30a821e8f1f570446c41bb83761e3c3bc55958c7a5652ae2c5af21a94cee36c933aa7b31b6414093d8ab8718f42d786d50b155706319857e87b700bc01483da891300ac0178488ab7f16bc36a86faab5f1564ad755bd80da50baaddd12102154776011802523b9080e1038203004d56e621183d4ab6f218c3dc886aab6b1944a83557f890621363fd884ca76315643238600a1ab1acc86a52bb8d6655fa433c46325751e9e35987a7054a11f424093b10e011e9e35987a70f52209443393b308f61c02905c663241556ce1ab93b2a1ab1b5c86a55b180ea01cc2f653b78c8216dc30d835708464ecc9db866aaad740944d38f04a78306b4ad0801f278146260fd956b231244a410e55af8dc2214289dc2352276162a6ebc61b0b6e375caa252ad8f2a20e411a866d03624ab2ad6c5af19e956ae32c86ed0b3956a625e8486a7b31acc9ec53758c0e1854111434d83f60d3431c81fb0abe49dc0d69374869b157c3199277069a5682ad3c0350062086a9d8d3b1276556960d8859cab47007c0118152a57b1b5c95e4447888e0d9aad0d277094e0eac1b1559f8c3e186c62b52d98d9a4b62882c62b22094bb636c92ecab3b3c1472e81691f21566e0ba81771f21566609f935aab2f07fc144830eaad306e4ab455958b5e19b2686cd0d1a0733e42d48d029a0f16dc68355939526286c0dc89e887df0f7c1f78616a76b186c9da5591810e0272ac7d3c10106088aac6d3b70cd9562e3ae881e869b0d3430b55898c0618341f95587869a0da2ac2c3a906cd560e374859cab031b142e4915f0afa16041cf834b0c620d8aabfc6d7097a1bf2abec14102110dee023837b004d55ee0f381c4aaf301dc27055778b4e342aabac41f07e955ce40e8842aae309441278663242555be2d78cf6aadb190424f556b8442528c12751898442528c96f425984a2462412c541fa83e17ac86055698daa18f42d7858b246e1bea402c57d2152160a24fc6e50ab20dc4a4a884d059a201424f52f18b6e1ac430d93ab095a096c44192f10439559e13c95658c5a19faab1c1f9050a06e43d7c2cf046a1e543d751e98ca219f48f491c6a77b1a5c9de525f83fa497aa99d3ab2a66554aab0c3211419557e1de862b2321557631086b70ad9556e1de9146a1d715844b79154889b113487555598c3616dc412883927660f3433555578c5a55560ff821caaa716dcaa8d341095947d60dc91f52a6d553e0fa85eca75718fc30d84ad0b6e4eaaaa6c6e70e9120c60dc88312a9716a48c7554983f618b430b5547874a0dfaaa2c6bf0b6e54c28b6c62d078645b29a3c63928364d1c11055438e661cc4aa0c6030d2e1d229ebd3d70cd954fe00e81fd2781433631b81ff219954f62db953aa8df186c2d3946f2a6d54ee1929531265212b292ad255228546ee22891baaa734ea48c992eaaa6f169c8c7553584c609e4576553384b60b5419d4ca18b6e3282a98c2d90db21beaa4ac55929294e762ef939c8fb707a43ed47418ab21d02934c61d24d1548e30e9522a5a318c4968552f8d3a49b2a5dc395297552461c59490a8b71814a2d54418c0a510291cc6e124714fa636f93e8aa5b01b49ad404b871e012a172c13305c949c635c9270a9b31b4ca6c548b80fe522a3d8c6e30f614fd627393f48d1b17dc34650a38c0a428aa92c6592a49502631f9408a35b010c8d6476383e21d8aa42c1272909522605e9488aa57140ca6b54dd878e5372204c3dd0811067e0e7819ea8f3033ca3c42758c5a09d29cdc13d273516e61c785b8a723049c9c8535587564d52913c6d5244d54261d484e0a97b07bca5e54b9882a47f2a4bc1ef2a110f961d783e4881f0e94207548f83da523a9aec1ef26b952361d5948ca92707a4a5c54338752524a9e8c553292d48ee302923aa767186c9d94ca58c0a32929c1c13f270521ae323886aa66f189c9e84e83817a4cda42ac0c91d0521060908854906f1c7c4204797806620da12fc0bb04be50cc3cb55138196544aa94c13d26b5012601c8048809b0e7c026552787524ad293bc6cd24ed49261cf9248880f0e842035129832244a29f4c32127d21ceaa92c6ed284149a69349408aa030a34a805523a4aa50229bad37507be087a970c26725c121e63e088790e4d54860ff917b865245eaa8fc5110e6554762f785f5269d546e8c78c9897af2f5c60f831f162546860f891a0aa330ebc33b81f30bd9012e093834709260d6c02584ca8f57213c3d582ce9c5304fc7145517873203243a65515874210341c254bd875652f2714ce290561544e04093510cc602aa172c6f705c9544637885a0aa1f00ec0938758aa1b1b142be550b81a21054909534387564d0aa84c577035d541e316867c8fdb1fb4219550581ae0fa49ab50e180320d9a3cec6030c1e08723c1c79d0f0502460f990e0811f02440478616aa07036c22f440f8b1e103c1c0545981ae5162a80c28b004d078e0c881e2a9ff19541dc94fd8c56185a8d6c137235952eea5d8358a4e3141493843d5876e0f52a7dd14b0cdd53e63618512a9ef490c140929ea9eb1a6c3508712a9e70e841c0476383da086a12bc7630ee602940008110849f095c307824ea9e31cc436186cb140142fe88f86cb217d5386a7094eda9da2972949c87f215e4a4aa77c4f508d214aaa76d4e10a12) (ReplayFast.packedGroup 6 0x1b4c38f96130d1a4f6266fd51713f206dc3648ced0dea477c66f8ce5a4ee568425381ad2152007c03781f32c5d337e0db86c923be18bc93b95a1035a46249e094af0046009430794210d464ef496c82eb020d312666f8c49243a3392a8bca2719da4f361908285257b29f4256965b14f146261319188a1630c8414284f5029642c439e529bacb612b2676c6f524ce06da5b4c6f509b62d645b48b6719da12f42d493cd20cd499e31492e304f20cfc19d814305ea09d60f6879d04e9458e2d2882e9bf71bd426d85571bf612f465f505f9102450a676c6f509b62d6459a8b67097a0d5c82f4cc18042054a608c6510ac2441a5e3c66325b906de0db8a2714222f1c6088a80905757244154c1194d6118c60888731002208c95d82c725793046359963a893f191c24f4c0f8c4e171c4174bc78a4a28441908a8292ff42949b7497d8ac219748834465a3fe44f48a941b78dea303c232852509b6593c29291992ce24a6c0db4465981e1194b3c966f0dea136c35990692bfe12f46088cc71986119e284967a88cb303c3598465178e2f2428483170e4e458c4369267213e12b45e14465981e2a0414286d90d660c5cb1d886d213e434c9ed8a82836f1c7c14281b719da3314b248ce8836f0a1436c86b30a120c5cb1d90ab267621d4439886d12fe25f46618cc108ce11943dc88391046434c30e85af0c7a570c336866b2b7e1be417f81b3036e0b740a6874b2a2d59262d795f8abff57fc14286d90d66142418b90ab2a3a45946605163978e2f245e091632c75591e18b96492c7530469338c112bff331c2848c77862e42aa608c6d90dea499c26d85610d6657fc28a962320ca304425e864d0c962bccb3a8c76abff0a1436c92670ac21acc2848c112c2a17dc326966508c62bca933c6b324ce2f24b1d86d310da427c8a1864b27d3148c5d052678d661b64541828527d2588c60885ef0e4621b418b96469823450c608887f0bea499a9f4c6510ac244140fb8509182217bc9694c11862e4fa2607c6b3182a2e3c28495ff1822303c60b85252cd9303e60a967b22c245948368c1310fe188428a874f181e4aa45959277035a0fb442955ff971e305428486b32332305cb3d8c132bfe59f6436909f103557fe60a8509255257fcaef8b2aacab189cb2a536f875e115a94dc27906761bd426d8dff20d24dbc25e8af3251a4a6c66056798dea59e2b3dc63f24d159e626d964eacef1c7c63f8b0303f21d4ab3ac3c32a914dbe32b954903f64dbc8798250ace707ec9dc564fac9e2ec2b38c6f509b615646fd84bd198159be37a8cc509b6593ab36c6f509b6593c60255cb8d6616dcae553e58b6e4f949d9566ba23e1824971521d8d664872858d0b1060959a60f481c8accf06e4ae156658e36213c428887f10e64cfab31c6d322f1598613c91faabf31acc23195f8acbf15842f18e24abcb118caf2565d810652c2ae8c8230fee1acc24595d10df1578e3ae87f310b6578a41fc26f107d4d3e191864d03f24d3a8d5c6b308c612f43ae91aa852f16dc30d86d30d66220c440965b104a208c2b682970df5571665f95c519b9596e2db85570da61c7435988831102209441195cb10a14b6e31192db222a06742d2879d0cf559663148732acaf434c40f56558b8e19ea3a9c64f076e1d4ab29c26f049d59463078220ac771424b1d564b8a12592a99fd33f0e45593e25e9068ac9b0dec1af8350ac97289c4fc831725520a0cb24c86d2c8f427c86993daac8b18b411056438c8a1632b20c323261158fe92b8872ac7b16dc66e563b862e1c9a92bc6d7097a118c40088230932495c86a4879862a21e2b1cc283253e4ea2adfc6b3257656fc660547983ca51e2b1bc0cd0159589eb138b34ac6b3c8407f89f8ac6707ec90556318a0a47fab17c09d043558b682c905d0dee409ab15c6232c3d58a630a83c70792518c013562796d6108c5a056258c521cb2b11d4d70a0e3132b10c03500660afab0fc2d506ae1acc3e887f725b644540ce86f7056e03ec245561da7b221cab0dcf21212611fc83d56198c7618fc32286170ac22a3a34ac71d0d291a4e38f90af0d25080e8c3820309e9585e436909f095957260ad95c8ac2b195c88356138f7a584a34ac68d0d2a21443e0961391024f6a346c5fd0d1921e643c8856a2e7195c8b95611a0b2412c23f8f08ac1f01ec05b8096aa93195caa4560d840e0deab05c151029e4552b04d039134e3c82b03cb6d25da2f1a349c693109d58162e3867c840711bc23882030c2d4c96035803700620194a3d9324ac071bb48e35601874e0daa622c72324ca189462255ff982a499460750138a66404a90cd219022557be25e95ee9c7305d471c55fd86f650829bad37507f557ee32c859aabf31b5cafbd33d21a94b7631b944525b957d61d4836aabe713e426186b32b6616dc90888250d1e218c37c55f1806e00d42c152118d660d5c90895b2a92b0dc4a4a55a988c656a2af7c371093157b623192bcabd714341de83f8abd31be423d856aabcf06c48e355e5897a578e86a95e1aba2120aaefc5c7094d577610982b6888f0fe422383faa1570a1435c90aaabb7540435555d98d721c6caebc4632b5d1a4e2fe869305f942ae23190aaabab129c60e55d386ae0f52480c0ff120157462d283532181573e374859aab9b04ac24350ab8dca42aaae5c6f908e6)) (q (ReplayFast.packedGroup 6 0x17dc87293cc96b319749e94b4185b24aea2fbc5f10c521cdc0db832f105e1694971871d0db20c745e08c11228617dc5a08b592bf20a145134b5996b21a346024b41836e0c7436c91430c96289c291868d168130462f8862925c61acc4418881104a208ca988b35222a43945b34bc18cae0ef496e45f18be22a040db831d0d661424b3d8a7c932b565c0d686cd15f517c60db8995064e17c4b1186b3178230445404c458ca21bc42e3859a98233114b188727063207fc13c93b91669265654085f1036e0c7435996232cfa58c4393831717c517c65408cdd182217c496149938ac21944aad45f1836e17c4aad855f0d4e184c4c989952abe0c3a2f8c6d90f4e21fc3a788810d66183c28487230be229e46748279277227e2961cc11036e0c9c4ef4cdd836e30441938cdca5431584328910499bb2a042848bc124c930466088737065e06da608d2a104de2a0436c81b7063a1acc5138c110cae0a14b25834d19ba142418b951d22c94af616c91ab81fe0c4c152483783f20a1436c86b308c621443de883705fa059c0af91aaa54306dc36c831d0d66289c5408285062e142431092550bf242a294fd54b28da487212cc01504b145ce316867aa1530bf48c9872aa0cf1944b2a5057836e0c7495e4f9f9c364a7a7b9c6b306ae4f92735c8811c362142661c61d0e361acc391884910ea21cc41288232b9532fe282967a989318fca914bc38cb21bb4ad24ba183fa525a5b4c6cd188d06de0db8a1090f71accad447f98cc221ea14bc61d0e45096602f8108836f06dc14b9287150206dc14b926d0d4e1a8c8e590cb0a4a13cc2848259254213ac93082090d662e84aad913f188a21d443988250f72208c3fc8b6918911fe63fc925719852e8632c8ba084b349b429394190d4e49840ff866104c6096489f92df05824e5410d4bb185b227e25d0c1cb17412da65b495c48ff3208c36c92570ff2551465f4ba1a0da3d541668ff8852f0a5c5414afb85124eea14bcafb036e0a5c10486d90d661bd4933863703fe49b4865952f04fe1aa4148873517622f0c8ef958f09de06745d09619228622043d289f905b203fc1534bc38c6e1cd4a3194452152098c96890c9035202649c683ed07c2013c32e941f00c60e949854bb18c6e06dca97926d219607fc10491df2b1e523c0d781eb25160ce257dc1b72cd60a5a555c2eb05d2467c03c844f0cfd21262ab929f24c911d616c828106324c0a14bcbc31762212414b96230a2a41b4710832516022aac674887325510a5e14b8631077a21245e18bb10e3a1b640db86b315f6042c73581ff2c322e848a18dfd1f3e3c3444082d9104611d49764e6b8c6206dc0ff8279044239ac19f4afb8522053c1854849978606dc42496230a2a432ca1b9634909306dc14b855f077a081431886170cba45d4910884904c64b0c12780cd2ae10a5e5e18bb10e3a3dcc14b96230a2a2bec192906c852f2f0c5d88f73036e1acc14b90cb286e2e846768f9e97430c944ef4297852e2e827cfcb6d08ce2daa7b9c1b722ea50dc7b996230a2a58d27b9c1b7041208141319347258639ae19d809b1bf7050c0c44ced81fe3c325e0c6d910da427c3d389de97631acc6798b6f0a120b6414092a901fe0c64983887297432f0c5d88ba12c452ec638e86d90d662bec19287a71bf6220443f874f17823314231960697430ef436c81b717421e9c44187b917621584328914699d31c6c16c831927b10a5e1de862b0e3a1b640db86b3041250645e18cdf052e2bec19287a71106220443f87b90f5a208c3a78bc119c22db4aa582d9050254c467482cf0b4a1bc4af34bc1a55249945b34afb96022bec5558bc10aae0b6418c961c852f0ef431586d909ee2e8429194ef0f4e4c940a788830f722ec4328829699bf48843539172978749840db4bc19602499457d4bb197421424670954b19d12e862848b008ff32d645b38b35097a1fe23d3c32526110a5e37895fc836f06dc87287a7052e2f242928bb1097a118c37a84db19da2f0c8cc8bc10b5e1b542ac8a270e3e1acc2f1906719be213c416886b0a4e2e8266fc2f920ad311e25e86b32bc530f613196728f4f06dc87287a6977f0b64ab44b698dea178c26d86d90d6631242db95b3187a311c25e95c320ce0b1437f47a7836e337c28884f70dea1e9c26d8a27050a1b6414b8ced0e3e2da46718cbf233212f42f18cdd0ab250c48d5905702d605d40af8f9f1cd659747b94b69836e337c28884f70f4e2efc5138285052e1c7c35985b7198e46645b4852714d6293453d84632ad92da637a8ced0bc6289c0db903f06262da490fc63725c5331e6638c4f2423118c25e921099bf1e9c5df8a27050a1b6414b871f036e1accaa18ce3198e155c2db84632bed1e9e5df8a27052e06dc2928ce30aae186c3d38511189e56cc40f8cdf215318dc8c44cdf8a4659da3d3cbbf144e0a1414b81b72a86148c6718c7f0b6e4edc62791df0d962dbc16c831301fe1e9cab54bbf99da29f258fd58b2b650a5e0db8cdf052e2efc31786c919da2f0c51391df163e0c8c8c48ab4973711a49654b1f977e12b443f90af23122ad45cd921f163d2e6e25688811046220c41c8b9b0c3e18fc25385a50cd6435421193e917610a5e66f8ced178606dcb3185b70c361b4c359965b052e09fc58f86cb2465337e5138cdf0d1b0c4c16c8321050a) (q (ReplayFast.packedGroup 6 0x14da59fc823167d0f0632a83c09893049ca1c42d3807a00ec1694b51894e4f0c9dc478986421e2434682f7198e2d44357831718912d463468a66969f087411081a3004e58a404184f490fb195c417883f075e035c2f4856110f91e9e2ab862316a11e2663a868d06421b6417b8cc70f1232749e993250c4e0c545a682790f4e129cb3988830b4a171c57387b92a351e263c4868d06421b6465390b10c76194432b914311061ee461a8c39195e2bbc13c844b22b2463a3c4c3cb0d1a1b641428ca7186a189c2af93470f1255240d68aef169e2d5263acc750d1a0bdc6638c71194e43248588dfca1930c8436c863b0ca2195c8a188830f7230d4657954b15dd42c63468c351872112cab34c758d1a0bdc6638c748f4f450c8b087a70c9632645738c6f0ac258ca1dac3b5216139ae13c862d23c931d63468c7118ea37f661a8c9c994f30d465a4c758d621a3419086d9186a188c2ab83cb196a09e4316878923ca067463a864b076e450c441882516a215b48b18aee98e3329c61ac31726492d4638f864d03f2180259fc4c32c3e1bf2152c6b52a61063644088230f5a1e9419086d9050a0b6435a8313167e0a9416782d1269e06341514349864212b4441882511021b64142871f0aae1ac49d59553273e4ecc42880c905ba0b6c217834924812d3e189934e96871ac49f74b3f86421b6414282d90d6a0c4c37e88232c252ce630f8429166214fc2ff8dfc966310a429f816f07ad1a562148b308d1b2bcc9ef868d16a22cfc1e1921f21ca0c8439b86d905ee298c3dd86ad178e0cbc820953306262d3a346d3df16a2487c58084c316861acc57990e506421b64142868d0d2a2ce4256929b1102208c37e82d90a462d6a59cc31313fd1a3626186b321ca0c8436c868d0c6e45bc3998881110a13dc41187510dfa14dc16c842508422ce234ad0592bea1a525a8c7370dea0bdc8c1869915e6499c9a48b47aa920cba34ac69520b2412c98f84791e112cfe90f845521ca0c845a384ad1102208c59f9545192e31c4189842520a52cfe5a68b3f169e10949cf4b4788aa326c61a8b5118e61084189905296872c0426186b30db21bd4142871f091a118c26d8e6b232d1a3619082850d1a2d1c94d8b4284eb18a4971918304f21e241a1827520ae51cc00e81fd013a43229a4c62d04f2185430683c904424d24ab3541f8d62188c2b653e985d646ea9a3c62d04f2185430683c9268e08829ecc62d0f114f4e0db8c9a8f1309e410d879d0f114d2e0fd821c8f1308749a59566837b10843c4418d898206343bd8840831b06340de53cd898214da3c4c5010f12433a9ddc1fb0cae099c12852dd88964b729a3d56708a60272992c6d90d5e17e23c8c5af10d51e260ab853a837b1e443c481bd244e0682985c429273d21f6043887ca60f18b441752bd884a14da674c64b22851cee3598285257917e614283212a3a1c942fc873a998f1b6435982850642591c674929f198d4bb60fd8252998f0c8414286d90d66331c23186950626280a965c313155d42d6a518252a0af01bc03682f499d32c0494f8ce920ad37f60ac830499d333a439b832f25960c84142871d0db21acc2568dfd110221442318a74a0af2c0439b8ce922260ba417582d506421c74197833f030e415c54c8a75117a23044f491bb00f220dc34085cd0bae42d282bc321050a1c7436c86b3253612b4aa88dfd1102169442884a708c63332674c26320ae33a296ec62b107d4b6610682150c2d4b460b18e4ca59709e454c52c3865e0cfa94fc517160133a694f82eb19d14a7e1a1818519d32a640fd95a70c5a195c41f882f043a480c67451598b4a1a02889c32f0675415e1908285253659cc5454ce983de46ea11ec343047a0cf2670c44b0d01167e328859e99bb09e41a14cc78d1a2d8a662c55706ae55fa608c63f0c96294a430c64d10c12fc64ec837d13c52f061b684028abb28841be8a2a850f1574143875c96d711ac1df964d004d2cd631886cd163f1accaf24b01836e2842579c6352a3d206e16c8bf08f531acc2ab8b1e8e77547492a45f990da17e4869873a8bef0c5c99d41b78f5243940db45f181f60ada0dbc5f1036e2cd42fb44758d6611d22fbc1b70bee0cac18e86f50a4a136c40d8a270e3e29ac25e8e1b106d206e5798b008f531ea431b881a905307e485447a98be21b640db831d0d66206c5b58329064e266c5818ce317822dbc16c828101fe20c46758c1119de1ccc39785110d3a313cad990e7105206743d482a69823158432884ef2cb12f062f881b7064e0ca458186cb0512477c39a9183189e13dc677929f198e23c46754b6b836e2dac5e04c058a4a29aa5e0c32f0a4a2f042ab8a78978306dc18e89df144e1c7c41b8a6a96d717c40db832b15052bce2848ac318ee2bca5b3c6212151206e2f881b710362cd61948a82903706dc2fb832b0a4a206c38d81b7063a289c4ef8a7914d6155c41b481b836e0c746708c15160233142ab871f106d17de54185f18be218dc2f890e51036415c40d85f7036e0c741408b3516d62d9c0ff92f0966b4b8c2f848f18ac22e6a40dc5f12cb24b8c2888bc1103513be98d84ef2225206e0db831d103617c42fb91830d3a4b8c35988810f4a23c416c80ff054e067413c915891e3220c41290e50d6623c45b38b3525f206748734bc1850227e22fbc5f1144e) (ReplayFast.packedGroup 6 0x208c3d288491186333c39d82a316c91ea659a88c301ca1b64142871f0f5212f46388c819c42150470d4c718e3e0a1436c80e511862cd43d484bd0d66213cafc885d06924aec16c8c650a1e30e2632cd0105462e2a61cd23d26da2de23d4ccdb19ae310c28787a9247a333a59ac6b30db20a1438f850d166a30e4b1d4c5f9186039453b4b358a1a388462f84bd0d66039436c82850e3e213c3ae885d0fe64aec16c8c651a1e2e2c17f8b351a01319628693c5247a0c1262fc50d11861acc07286d9050a1c7c66d93c51c422d943ae87a10e75127601f803b093930e64398c359c4221425cdc7f710462c7a59fd2e316c9230e29288c290fb21f4932497d8c5e57c2461c97d11861acc07286d90c5a2cfc18b963b10e621b43d2882321a61cec3468ab1105e145c2d28b9a92fb2cfc18b86b32c7621b4869868d10e6208c43a882511860394316827916b237dc4be93492a922b6496d8b0c92fb1a3407286d90a2e25f45cdd131036d2cfe59f80e5154125f62d284a713d62a344be85a915292d6613c9277035a4ee43ce885304025164ab343d586ae0f5259fc0e51186145c0db84c3167218a49718a04928f01b422b48c398be251c35980e50db2145c0db84c3167230e459f855f1536319418b963b10e621b441190d322621a342d285af1186291c50289eb152a0ef431886cd0cba30d45cd8b590c2e0a34b064c6581ca251c5504b3f81ca251c59f8c5698730f2c28a852318724f24645487d8b5221f259fca8d01ca1b641428cc31541251e62f8c5701ca145c0db84c316722cfc63289471409319636c84c31ee603945464b3f8d66315c0728517036e130c52380e50a220ef431a852326d648f459f4c5f89fa4a7a62bc0e515350f5621083d49873148c22a908f084a10a46154c358d9a0a2c5cd4b7f90722bba5bbc61b0b6e2d0c9ea8aee967f1b6459f8c8316f2109416c8b55a54a14da59fd3e516860d4c4328ca707e50a8e31986b305452cf68c9868c96731acc36c82d90e764f8437e4aef8c8210943354ad78c7a19aa557c31f1561251e31792e291c7130c439887710461d44898915b0a6d21f6917913090c348dc89843db8c5e1b2426186b30fee208c1ed47a78db20b6418a932b0df91e2637e82d917151a3614291da8a771c8c8ff861d18cd11863ae885d0fe60f6eaf09130876b2de46628b3c86931acc2db8cc518cd0c165c38b7905ff155c99e8b4285a707e417e42a38dea06b4253927727823394a9f85a5295e183c0fd86fb28420b549de423d83fa070a0dec65508390636212866e830310a430f866e82ff18fc33540e5a32e30d43c4868d0db2220441191630e3e0a1444081810d621b642ab885108c205fc31c88850ea221fc857818d186a1e2434683210b4a16a42de85bb0b6e4c9413c81bd029642ec27b80e50c9a4d3c0ac853b2166107c864867c81cb238c587865101c906f6190828510c20c1458781f7254105fe44088231106063461a87890a5a1a3436c82850e3e14540c085570d622144230817f076a44c457787a7187106061518c350d1a2a2a0bfc71f050a220436c868d0f1230d4151818d1516155c3588851047a09e419085a90b7a16ec0bf8ad7128e317c9a788610ca2059c072417f8db21a343c48c350546063454585bb0b7a16a42d2871f050a22042ab86b110a208f413c88830fc20c842808623037a1954a83841f07b603962d29507083e1b6444087ad05a622143a883490a7614dc168817f030213040729218837b0a141908623037a1404442875115c6321c9a788610ca2056493d9506837b140444187e1219e1084442875110fe42bc0de853b02de0bfa11ec88310720a8c61a87890d1a08f462b8cf910fa10a431f959f27e108f634682850db20c8444087ad05a630d411e8a9890fb1a343c488850ea221fc85788830f721f840c682a3186a0c8436c828518ae33e458585010852567cb33934f1672320467a84c106fa29b21a4c5a50dee31d4a83423d986a1e243468321050a4c2c94d8947069106368cb826303f60a8c61a87890d1a0c8436c86f511020634411823d0c7225f410e8aaf034e2cfc8988c7125e221f465a4b3f83f618e44be86f5198e340a557cb7716aa2dfc2d49130847b22044118883107206341518c350f121a3436c9159047a18643168aaf0c7e499c3359131085230e2557ccb509fa319467c86b3167d08f60c682a322b2220441187ad1106209413181fb186a1e2434683210db20a1410e925f033a08f48988c71283e30e211ec26303f60884a51821d0db216945578d030ac2197487f80870362027416780d305aa08f2681cd0325e256b2933c68d054630d499285b715153206280852d1902115493353258d1a30d454c5267a19e414c0b7853a955f528c32b867d04a6035c879809d0ac2021a151c2a3232e22044118c350f121a3436c818d155e129c2d29163a262299a557cc350f121a3436c8285155e2d54326934f10c2059c0ac90b2831b1ad416c878906421b6414288810f5a208c167953103aa0632151cc3d186a1a34501863303f6098c10e819d06421b6414282d90d6a458c3d283130545458e18996128bff13e4b1543b58bfe0ed28accc350d1a280a858c42127e537f63289604998f09e431c81fb043a069c43ec63904f221f41104caf90ba216c3a7909f267d329e3a88c75883e))))) (q (q (q (ReplayFast.packedGroup 6 0x319636e917898bf1754623c2790d013106212861d0a6e21bc3914c398da61ce2607c26703c52dce0f281970472070a5b8c1cf28a91e363bb878d26f52da6361872c96c704f40824b5f85220c425aec76f02012d6e1dc843b07e520f641e918e967f130490a4b3b8b4a2ce6aae91c524c92cce85a822084eb18ac13a4b318abe597a4d8c6b92c75240e0b4959a85cb078417248c38176522a41bc6271bf920d636e8ce890571af497c47ff8db6590a3fec6b92c611ea635e91148f4f18a49714195832a523a3d0c6b728091e2635892328e971ad48d1473b8d7653da2fec263269517ee03785ec8bef18ac33d455ba17a028a244c5a919f5118685589dc87b7188c1ea434d8cae099c1a643bb868619fc17493e8876b0cac137833a86930eb422b43058dda57ea181c44b07f20fd49bb83bb296e4ffa13ac44b0cfd06de315867929b619fa07ec6d9050a1c7c46180fd029a09d4182830305b20d249ef81b68693141c2848b3a860712f423186b30dea0c0a182c0fd036e146c62f427581fa09d40db4303a57621744278de31c36051cabc82f484eb146c07e81b718be12f407e83030a1209d2181cc5f097a2ce407e84f7247a317c25e8463029a1acc07286d9050a1c7c61c83050aae4b742ad8ab084eb05340728b391715053607e80e5029a09d427e82878a362c0213ac4f70a12141c9b68c6a829b053428480fc829b03f40a681b789fa06da0a6c51b01ca4f1455040fd84ea1c8407e88c30d661b6437a814d0ca612240db84db0986424c28a862b11c658ea0a6c275029a118c07e88c30d6612240db84c30a4e58ec43b87510a6e29c42128a4a84eb053423188c3091206dc261830306921bd4461848909b606dc261909301fa1444143865304ea559c8b880db23ed0a1e37a88c30912136c0db84c32126053418180fd0a22118c59c8b33050e2d7a1a4cb3916c50c0e0a684631186487c53a4287885242342938454829b230c36c86f5050a053424481b709b6130c70d828685ff112c151c6532acd0a1e359871f10a22cc20a6c14d11861bd424481b709b6130c70d414d81fa230c35986d90dea0a1438f884f0eba21743f98489036e136c26191310dfa120c16c82ff029a0ed4359884f10ba44c42d284c30ffe1ea418182870ca618a48e4428785460a1a0a6c3530b4a1b64142871f0692485c5ad814d0b5215a45ae84611f910bfe36c80fd0e3e0a14359884f0ffe1bd4461848909b606dc261885d0dfa44c42d2875d0fe6121c07d82ff05aa0adc18190f31fee0b2424d42ff8d661c7c3ae87f30986120c427885d2262169437a84db243e0bfc66a865307b638748498ccd0a2a15a4882862b1f92083433d42ff8e3e130c17f455b863e20da29dc1eb0685122628d80fc88c30b04b0143db8c4e0f6a1dac6b30db21bf416c8a0286931b64142871f16c60b6437e885d1c36213a17fc6b305fe3334366885108c2205c3188b3518810c0e37687fd2bf50a8e2d785a916e50a1e5b882ff16f505365af82ff16b503f646180e50a760a8c33386b301ca1b64142871f0bf60d2442487a72c7621cc43687f71046214495790d3050e122424384830dfa1be42fe855b06a60e5c16d85a50b8620d40a6862721821b3448180fc829b26c407ec31701fa0c0c0a6874a869317ec1a482a30d66039436c82850e3e1e241da8c6b0bee2ce4662855917163404aef8d0a876b17ec46186f5076a386c710850f09b50ed6151862925c617ec1a486b301ca1b64142871f0eba1e8439d90e507691e2646180e519b62ce43148b3e8bf70a8c46186b301ca1b64142871f097a17ec66d88492c760c5c667887326764abc18f8cd3181e2be22fdc2a309862c0407288c3097a18a49718b6505b203fc28796088bef0a8c07286b30db21c7c25e8285069231ac6628d010c4e213c623885d0d9a1e221a4c8c30d661b6437a82850e3e0d242fb882b09b617ea415c6b30bee1b6438f82852c7621cc428850d1c4117de41585f706920a8c46180e50db21bd41428b39171631940db84db1c3618ac359871f10a257e440b85a518ea4f3c68585a916d23402632c0e505461c7c96e8b19063e1434710883690570d2446186f5229e136c28890928bef0d24151862b11861acc07286d90dea0a1438f8b3916ca17dc26d92e3105517de31580e525ba4b8c57c8cdb063e17da1a4c4bd18bd0a8e151846318bd0a8e35986d9050a1c7c151885106922cc6439963a85470a8c0db84c30dea230c26d8e1a86930a8c0db84c30d66039436c82850e3e213c42e86fd05b20d246878b8b05fe3404632863107b71b342304349854606dc26186b30db21c7c1428851102e0f6cafc80e516620d2463886c90c5e1182638cc5919f62cd6214853696630a14359871f0db21d743f9884f10ba0f6c15181b70c6a2cc43648b1e9663130c35986d910ba1bf416c80e5050a1c7c9e2830487b70a8c0db84c30dea230c26d86b301ca1b64142871f19ae2ce45b283db1057336c2fdcf9f2c750f6e38f86b309860bfc66786cd0c5e0f6c9b587df102e1444621861f08c217ec5988dec88c3130c359884f08c11ea6364862f188d0a8e46180e5054614ee2318a7685471acc07286d9050a1c7c59a87a90a7621cc43687f710a2434c2fe82a3097a388470d854f1b3e0c5c41542a38e3e0a1435986d901ca2cd43d4853b10e6) (ReplayFast.packedGroup 6 0x112c36382792ace1a0456a860d0ca252f428694e895931b1c3ee881117661a64b0a8ac895ff401c74f822f1fc92b2657f91691789204640881a312a61b1c5648875179649925e6c54509e90aa636686c70d361a6434b862d04f2569c1a182a905d20bac56a879d2376114433d95c70bd12b265e688250fba068c3568c0695772aec1908ac8980f18b413c92da979b1b1c5214bcb8a12142c61b4bc184f24b9c56a4bb390fe1d3c0d1895324ca14244084b918a361b1c53f86c714ca1f7434b91cb063a14945c889530d8e13ec5398c7714312e463ee869728062c1e3638a2e877718b413c83ba95bf1a5ca014ad78bd21a02562c46315892b56316879d0cfd2b1625d84828ebf118c3af47dd8fba20463638a64885b169c548425d84ba10b433747dd92a6068c4d887dd102218fc436909f0e721b7c55bc6c714311f7e30d850506ae1f7c3fe49b18a12499239fc63f0e7d1f763ee87b70d8e149c52a47dd92a61f743db86c7152e1b1c28d8a7f0346188453284fb24ca21d441c8aef0b4e2a4432c886d21a61a644d889e72ab628bc18b868d143126c6195935310de29ca4c0d273145d21be212883310de430a3eec7dd12a71b2c3638a9c8fbb1b1c3ee8a648fcb037422c47dfa2a256e23eec8110f6e068c36686c70fba13ec93288750fc2209429686210a4e1154521835708521ea41ea90750b4a169c026830519091f7640881a30c421edc36389531896149c282835718fa56e43208423076e1f7c3ee87d10fca1ea42d285a719ce2f0418249538a361eda408c6c7152d1ede3638a9e8d2314143d491c50e5518662d38ad68bf3169c57741a38d9a068c3638a888a7f1b7c2fc41a38d9a068c52f44418cae441211bc32b2395068e6598ccf0da6068c58082370c3a20cc436909f22f108de11b8cb3156e1b3434c84410ca214fc3fe861915aa556c66146199966333c0d18b010a7e20cc2f78619156e1b3411b84410ca21b4c26184fb0d5a1ce440985371102107c41191310b4a33522e1c1e1098613ec29b839b0ead14fe3568ccf0da632cc0d18b01098621cc41186fd2262078427d87f7183221dc3a8886d213e2adc3668237088219442c28697194e1ce429b9257025e192c063839b0b86204402d89530a462602220cb0725562f3211bccb3199e068c580864d0da611048a1887f0e9e20cc30e86190bea4d1427d86ad110a1d4444087f711061e542618caf0dfa44c455b86ad196613ec60c81e10b4a1b3434b8a8723d2471c20f81b10a7e08d411b812f018a00e4896839702d6122a220cccf0c9a068c58084c3196613ec3698ab70b0a0a543568325194e1ce4409888110fe14dc411874f22621bf441981e1073604bc30e85c305be20443db41a38d9a333c5d981a310da427c369869108820c744d89261158911063699143095a18ec3258b072ace110456f49b18d9a2ecc672469199661b34326869122d2450c18e92611721068e65987fd156e1b3435689b124c2565c5e5893d1276142439186190c3a068c3288c5297971b3465989b1156e1ab434c955b0ca21424391861d150d26c63668cb3156e333c28b851913621ab434b8bef180e33f4284865119452ece9558ab70cba333c36986cd0d2e367c439886d24ae427c39c864b176614745e54d9f999e2adc32e86cd0d2e367c28b8519180e33f45f74d9f936232ca67ed15324ae2202667ccfd19662adc66786cd1452196434b852514da495c43989b09a0718744194bb3980e03f45d94cfda4e6333a0d1c3072322563c0d1915c998f151484c46918c9a07e419183170d2226c2651c7230c3a306a60cc02b005e122a55bc6cd1426331c55b864d0da6328c18e914311061ee43668a850372599c5438cc719460c7460c8cb3156e1934369914310fe1d3c3fe85090c9a1b4c659914310fe1d3c44187b90f2a1b3435687230bea08d412d862d150a28f48c781ff2aae169411090f30d020fa47fc4cc7998e333e3668a8c9947498460cccc7156e32cc3668ca319ee3064369864d0646333c8a14ca399461b345144ca38d9a33f46638ca299fb2adc659832322c2333e43f874f1361331e66382868eaf14e429b812f018e1d5a663ccc701fa1b345094cc7898632cc27d86cd0d5a2a146638a290d9a1a5c19491cb150d2bd691787fc956f1b3457a8ccf161a1b3455b80fd158a33a61949284999f33a457a86cd199e1a5c67cc6610e9133a63668af525560cac6514b058a1a42ea57acaf525561b345824bcb97de03f45d14b05945203f45094af597962c043668b050d9a2bd2672c0fd156d2bd6369918b1102200428b851915ea2b7c23195ee97972f2c36689e0998726c45624bcb99862f2c3568cb309f6130c66386d50d9a333c3228739102614dc440887f083e208c3a791310e46169430c92ab179a195c66ac26f0cf9333e9558ca297971b345e54cc38d9a330c5828bcb979603f49558a2a99871ab465984fb0986331c36686971985331e36a861d0b5e4ff2661d0e919852f3660d80fd1799330e55b8b0701fa472c1948ac499671b2c3668a8a99571b4c9a0966299472f4407e8c1c95cb19043218ae49943328c65985a9195530ce6508c32996b16bc2d38cfc98eb1b1432986e718e9329e27d86b909861b4c92d4c878dd61c52641c2792c8931d631385d5294a48042bd8679232a1c42638c3af2955)) (q (ReplayFast.packedGroup 6 0x263a43ed4cb0f662e7242dc66b019200b48d343d9900621cc41183d910b5200e3db887310461ab415986f90b8643541b582a910050f663db80fd0d5a0acc37c85c321aa0aa4321887d0a3a0f649558af890fb190457292ab17e9216e1b582b30d5a1edc43988230df2170c86a82a9102219045d3851d177920461548bd89007145c66b436b8566068c1b583d503460dac310880305660aa43db86ad1876318436a881d1602204440f885b10da2c1a40ec6d509f621f2408c81d0552200c61d8c610566204428b8c42902321ac28c8c2a90070aa43658aa10f6e200c1a9881103460acc35685f090070acc3db81a30d5a200c580836b0c424ce4419480390061854307862b089614341fc820f04e9200e34c94ff05660aa43db81a30d961ab4882863b0ca2195c4018b010be2342c5898b188be3170c5808621106613ec43a8873104a1fdc411955d22621c040ce868f05aa17c4243480385660aa43db81a30d961ab428b881106a6200c310856b0fa221cc4d84803991e342c4018cda96270aa436587b70daa0acc0d1913110c61ee4aa58bdc902318ac22585ef877a20421eacb130f510ace3db81a30b6e0aa45e2836b0bde319c2d48d05196e141431085a50ffa30dc43a8cd70fc20df464583d505662c025e2c5ef03460dac31087b70b520aa463e8c61196214146428ceb0b8620cc5e2887519a61f841ea8523191132160d187b70b520aa463e8c851cd63222642c36b03461edc2d482a90bde31f463082b3196131f632885a518ef18b48e44c538f2a44da2f7c7b703460aa42d485ef1529312e5ec80fd184117be2f787b7034616dc1548a9a981b1b5c91f45ef8b4a17bc1b582a9083e112c53481a30c421edc58085c323790f6660680fd17790dae15486cb15410ace28283b703460d5c31087b724ca4edc61b887510e620943f087f70f5248741ec95d30b4a312c0d187b70f520d5c1e586cd0d5a1a6c1b58c5320f21bdc81782b3209605d47894c538972153c24581691f2d312e15486cd009a1a5c28b8cd729aa334a1b5c3ff20f60134ac3836b210e13d4038840124263ad2122d22f048930ee51b8c3b0f6e282407e8a1e98771b2c61d8697055231ac32c93ed18d530ee62582a91876146ca954c3b8a1230ea625cc4b0552291a625c329146e1edc0d186970cb24d4c51c963f24c930de25e8bc4980f283c8b489dc97e316945684bc586ae1ff49279270978316a49f14b9d8bfe0b7a589d1c50ff92bde192967a956f427c8b4489797f203945d445ff8b7a0764aae45ef8c561a6434b8651238e44145b9867c8b87130c580455d81ca2e72154cab7112e1edc2ae85ef1602068c36582a90b862bdc95585fe95ef1b2c3db8ab70552598c54c45c3983e170c25e851718150aa655b88970d9628c43db855d0bde2c04363959703fe18b41548279030e555c1108083013a112c13a86810c1a1944a5e854507e5200e25e8463100517fe55b87b70aba17bc58081a30d962bdc4418ab70f6e068c36586ad0c9a20e44128a990c3616dc655866d0ada0b5412d819d056e086cacb81ff0bfd2bde4408823162616dc86a851715ed2ade3db85ef03461ab455b8b918c421b4c2d4918b1106220443f882510461d3c583d5e924c92b4632893fe956f17bc3db86d3112e15745808ab711021ce4325864d0a322b4255bc5ef03462adc43f874f13612ade2f787b70da6225c2ae8b010d2e1ce431d864b0c9a2adc92b8ad10a3a289495589dc95a3288495589d8956f28ac95589e2912f1edc07286cb1436225c3db80e50aba17bc58081a30d2e18848f994d910e618ec3228a1524ae145c507495381d2054a44bc3170d961edc449c0e5143517be0d187b70da6224c2f78317112d17be2f78a22912f47cc436909f2ac21cf2449c6cb0f6e17bc60080e5175917be2f787dd8d96299a2ffd52d293d17be3db86d3034617bc932886d213e1ce432689528bdf1edc0d186210aba1b4c35692ab24c207fc18e873d110620942f78ae711ae17fc57695350c5a555c11082a91782069c0c28451290d17fe31f92f12ab218e456845ef8f6e1b4c930831d0e7a220c3dc85ef0a1628da2f7d261063a07fc3db81a30d3218e4aad92f1141a552c531865114c1170e369966326522d0a2aec7b70da615742e181a30d96220443f88850e9e1d4444b8bb31125170e2ae87dd0f6e1b4c36587390bde193450688bf0b8620ca2aec7dd0f6e1b4c36586ad0bfe462c39c873d22d217bc32588bf0aba288c4a9d2ab13b51576261883310e6200441191310dfa169416395ed12a64aac2ae8a2492a72fc44ee48bf94624aac4f445ff8fba1edc36981a30d961ab434c888110fe208c3a78897098644c45a186fd0b522ecc5188a99152619442ff955b1489225e533850324c91f763db86d301ca1f74440887f110a1d3c3a881a3112618849d6489390461edc0d186cb052a1ab453388bb117e130c89886fd0b7616f427e87568fbb1edc07286cb14361edc36980e50e7217bc9d685c38f6e0a5435688770ea221cc41186d3141a224c44b84c32262170c37e47b78346254c3ee87b70a064994436909f156e254c3ee87b70346140c932886d213e1b1c58392ab17212ade8cb8ab69723279c8b48a188f6f2e443db4bb38c4220ca564c4bb2625204628683f28fbb1b1c3ee8b91153d1f764088ac90fba) (ReplayFast.packedGroup 6 0x6e44c88dc31ac2124c6de49c1a00e0bb482385df205e182c302867f08a615842b281f5038e4474871891d1382239c4bd81b912023522823d02f0c161814803867f08a6184c90182f3273940be823860b205e184c2b0856503ea071c89950458abe15841d7943aa05f401c38685610aca07d40e3855f208e0bb41799079208a0ebc91490a7205e42f46ff502f91ce40ba85ec55f0ac20ebc9148677216b08b46ec50a78ac215940fa81c71b9141e6353856119d62c0c5e481b91b720c7c9368c16a08f401c309860505da0cc4a11821c9e0707d434f855f0ac21a6491491c31e05411680382ed28461c343098605236e0cdc10e502f91d248eca0550078ac2157c2f181f5199e182cab34e619cc23f260b481571a853ef60fa8cce9f3f07cc43e46758cea08727cbc6130c0a09e410e4f7380e2112404e4f038c16181433f46918c421a426aed3851ab9091612286fa9cd707a40e24e61a3da3512729c3b110f9388634f86990e2536ee0ee80c504c1368e1f383649b27368c2b48dba9b0f364c6c34dfdaaee3402395c55f0ac21caa6f7c6e10b1537b6321863d16211cae5bc85a71701123e6f58def0e3614b42aa8d8f09ee031c098872b101a21cc24795ae9b9f352c23f8dce9bc7157c2b0807100de179a1b5c5610ac60daa6cfc5611b3e16dc2d38d089b3f157c2b0956f19fd33f63348dd899e318442af86050ac60e9c674c3f906d1339e2d48b3099cb15842af85e30d3e1a641a18cdb8e260ec48d84cd981de51aa66bc3b10bcd335614e829f1f79334e1d6845c9987330c53f4ccf875e21f2236c14d2c4211b2661cb01193d32ce6598f5d02ca3932659c15b02e23912647cc8f1da605c471b4c8f82da323a655c4b706da1ffa653c3ad237613923ffd18b22ae1ffa651cb0114fd323e0bb8e4c99133e8c8498535211d32166978d5d02d236824b1cb0112c531f62998531211931ee2e186fc8bc3177c2f0807898db0dc48434c618dd61392621c05f00c6137261dc655008e01041dc9180987339a47b8815d1e35302e3258c3896ff18848c585a716fe220a2fcc61b0bf12fe62d38a2a97ef196437695c697eb172cae74beb863220725f0c87f0e9e49944ca8a86978b0d5c9284bc1a31e28aa5ded155029a1aac23793f7004d2eee04e862d010d2ede02394c8974f286419289e6973b0a241854b778c6e1cd2589d03d1cc205d47854b0783ba50b21edc4f907b513fe21084ff211d2be68238f0508fe41523eec6490fb91a16326868495cb0c848554301862e0c02105c0ab2462082a56fc3a10705263e12d824e8d971b84365491f829a18441e495da91c721b4394487d8ac2157c2f4468b956e21b2342d12f0d0a1a2c9a64685a2861a1489748618642502240ec61d0e49200e36f93da8b3b168c2ce834f2a8d1f7618f868d0372473c11a47b783ea0bd23abc14d214d1c060dc8e528d97191c89a45ff821650dc98b449b8ca645ea154c083004d0a1e2e18cf10976336211bc14d006a00cc15e41a3944a03f4507418f829a0ae471482be829b05343db82370552063c0d186ad052a146c5808355031e149c3658a56829b068c3db82370552053414a86ad06aa17fc580414d8f6e08dc3658287093628c40a68a1a893b3c0c240904489372b7c0c742878f6e08dc0c7828703461edc11b82a9097a1b5c3658b7715310d5623186d7097a1c6c3108bb309f6212443a887310ee20943fb880110461d441aa8c19093a126c86a92bb0b7a0b0c3ab46cd81fa286a363c6d90b522184aa542a98fba0aa22f8d11903910aa62f88697031e500c15445f18552068c3808237031e1edc36686c70a36283c07e86d90ca62c042e184db1766207427d88731456208c89885a5060a238c026862b20f20d5c5f042a9846e1edc15485f110062eda2f8c701046e1edc0d186ad0b6e17fc2f847018d961edc11b82a90e01200e07e8c088fbb14940c74701977603f460545bb807a2dc21aac3550b7615aa11bca0d0552288c3808a63046e276c35681a3031e1f74401869723960c74142862103f2216e18b8503215108de380818f0d2e08dc53148118b5221aa401c5ff14b91d6631c93748e031f743db81a30b6e17fc31087010eb2200c43a883915de2972401c7dd03460c5c8f947598bfe200c3ac8c6e9007149c0c747598e021edc0d185b70fba18840c786ad0a4e149463683d910ba1d3c9d647018fba1edc0d185b70bfe1884154818f0d5a2fe43808aef0a4e2faa380c5b7108e208c1ec852517ed17fe28d818e898f1b5c1b8864717810aa6674818f8552063c53443d98dae44221b5c3a507010ace31692e0831f1b2c1548aa1034626c41b587b7031e1b6440887b7031e1b641598873104643541ec85ff0a46131a2ffc64105522e9a263c2a917790f663db887510720acc0d1862107b22bbc580818f0db221cc41190d50552145c5de43d98f6e063c36c868f056621cc41190d50fee21d441c88250552068c14a86ad0bfe131c48f86210cda19ac064955d03ae15ac1aa802d07aa1d643f7843309860f6438044c7898e573438045ff85521edc27d8b010a2e146463d43d98c4219b433580c92aba075c43e856a831f068c31082b30d5a21d4412856b06aa55743db8873104620e438d82a9052a57a437c86fb08e617fc424818f10060f648a686f9098e170c86a885b0a2e))) (q (q (ReplayFast.packedGroup 6 0x2b7a154c5650ac600c4154423f83ca08fc41d475b848648c2395c1f50e1a333a348c03d03aa1d52244c6a70d320aeca3041f183d2333a0d9c5a90b4e2a5a09ac1b31bca122409a82c50ac215940f88690846f19b48a5881c83e304d418e81b3046e389430586130abe15840f8825104de0b5c2f145ab859a3592244c5ab026a0c742b085650912072c6848abe891306cc09a831d0d3e182c30986050d3209440f887110cf6122209ac1350e5620bc34f869903661c4438983b11242157c30986050ac20d0c0a288e90eb6179a474c60b0c0a19fc06d939c905f1cac09a860b0c261814244867b0cfe333c3adc1ef04391cae09a85ab836616ac13c82d68b5709e4244c56117aa157c5e88ce717b50b5e34f855f0ac21a6466d871084bf15842b281e5038d09265888d8c846f06cc34f86050d3216944178711091107c62b0856503d2071a09ac1f10eb608dc6f381b30d4e1a641248d67026a2e0c15d4135826a2812124c1350366376c353855f0ac2159434c803b059204946db81c70396092487890f3039a07a469b8dcd057237d405d88ff16f21cac2d5879e826b06cc6ed85610aca0a5416b81351b6e071c0e5824921e243cc03981e91a6e37346d28df504be04146bc425f8abe01fc12f85a7151904d60d98ddb052a157c2b282c91ace23a408b8073026a06bc6a748e9852a06cc6ed855f0ac215942b180e71a9e508c0d78df500ee161c4e48de8846f08dc0f886a7288a23a491089c193822e2c18b8b2e93830c641898c2691d32c6418c8ab0846f1d6c0f881b30d4e1a6415c88e90ac21a640d986a7057243cc0ce82bb046e182c30986050aca158ca2281a713820884a2d830f159a094c5998081019602b40138103293a10e4550860b0abe181418b8c1d180614245868c21167619f2586c55f183a169c59c4acd96320c5c56649c1a88a157c2b0825b04c609e45868b19162a33dc3108ded138123a62b090f30c16184c02088e904c6094a588cd2b1b112706ac6955c8eb71584a228d0b03e22c443ad85610366376c353860b0c26157c30285650d32098c10e822121e636dc12982c926a2359c5c182bb035e01cc291811a8eb715843539221062e28aa0f8c5610aca089c0e58dc9138207c40dc8561044e1d6c0d986130d4e181434c872f06860c3c685940f170237341178d36970306cc35385610d320c645c082b9034e516a4e0c1f1044e06cc34f86130d4e158434c89c10eb606e46798335061e343c6828d010e2209e46724d0f9bb636340b594650b2e3532682c5610d4e184c18781b30d320b2416c8b8124fa2e0c2cb8d671abe05bc68a49c18ac2159434841f1938215842b28227039607c46e44cf38d4e49b24e0c1b305ee089c4e0911286d71adc1b549c18d321a7c0d989c10e221c4c1d885610abe09e48d849c18ac233cc1138d0101fa2702679c5610aca089c348c1cb1b910dae310885a83e328ac0dc8acc836706cc71281b30c16184c302869103e20dac16a86130d4e158412d8331061209e46828bd918422fe63718649063e558a0f8c36b19e6051c0d9860b0d4e181434c8bf903e2343c1769621091219e4417827d075a23a403c4d0f83e233cc0a382f51a1e098c58a4d0f8c0a33cc0d9860b0cf220bc13e91d5075a23a48714bf98c0a06cc30586130d23157c2b2867b09120bc417681af04390dae6cf82ed0e5615942af82f1035e1a64302872f0d22184c353856106d60cc41848df7062a2fe460e4d099b9242d46ff4cf78abe15845888b150b4e2c32679c1b30d3e1a643878cf719e534066848bdb03722c5a599c60b0c2618141318b3299ef06cc302860b239133ce2448e24997b157c2b186990a260da25c3cb871b2912266cf855f0ac22a5c2448d04993f327c1ce839b1c1d327e9988e189733157c2b18ea8970f36242c38d9c91f723ec7124b718ac21594a124aaf8ac2158c4e4c3830a460e024e1c9c3193e142467949c38a0613f465e49919c0215a46d5495f9b5e11fc6a348fb9b92161c706475b9242270c0dc88e88d23157c2b08dfc8c7b1af434845799b9e37520d9c1b3200e0bb4a11836b8c26181410e41b386d623ec6f181f50af245fc80382ed284636a42af856124521d6c1d78389205e1c3437a8565038e169430986a70c0a1a64198833706121cbc4af81b31b7236dc13182cb091e0c6458c831f184d123e5578b2e85972f745938315173106ce34c86050e5e1a9c30983090abe158401e81b317a22f545ee8b271732186c35b8283062a369c6f481cf091d06ce34c86050e5e157c2b0863d19ee34045bc81b30c3a1aec165463d8d321814397863d0d7e1adc5c5463d8c361a64302872f0c7a06cc165463d8d4e184c18485611a162e0451583151bce098c18f8b10859700f42aa84f70d321814397863d03721b8c4c882cb0b1238147038dab1b2a20b409880c70e9e490c5b8499184c62c62165c1b90d4e184c18482cb04c62b3418a8ab0859700f46f382cb091d257e34c86050e5e157c2b08d05139233ec5ec8b87252e343c61086bf062a18846db8de90366123a1b5d0070e1a18141b5904512be0bcc13e939c92bf1a7c30586110d4a15840218041008e270c20e84b712be46344c849c1996206e45d7436ba00e177c817870d0ac215940fa81c70c16181433f91e506d6411c4e08561008624844e188e92856) (ReplayFast.packedGroup 6 0x1a9420d84b70a3a1fc470a441b9a5e037c20d85710f0a2034264854b1abd20362a58d988f0b01341a986110c0a0fec2a88da0899314b406080b701be014c02b804d0abe15842a58d331b1636543ad823f068e124c5c38375187e33243e98357100e13222b8c41b1a5e030c06f804d06a6184430283f71b2e35ac7028e0f09261514707804d1c220f4c23d8c2c883734bc05b80c30ac2158c4178387083634ea1c4c3a128550aa609e8188833f04f497f4123827a152c0c440df80ae013405f80b90712037ca288d110eb608fc6968d1d139234941a3858705523454a858d1701c6067c2b883750f16048a2b8c9c91a4a12342498d290a8e0eb49d2419f81be02fc1548d1500ae514405c8d11071208fc68e875b1a5a27246928587033e01341a38041016a1a9c2b086991a2615c42498d29075a46842448d1f057a346c14f82c9164115c6a608840855302fc06f838928a21d6c69680b91a2208fc68e89c91a4a161c0cf804119b20aa20cfc04d0abe158401a819f13390aa606f80bf071202e4688823f1a3a51443ad8d2d139234942c386130d4e158468b8d21061e28ac17d8d23048652e20cfc5691a35037e1c480c7101a2dec020823f1bd6370406f82a9042636b42cb819f1aa90aa6063880d1bd605646be40df818e20341c48b7b047e370402080310102455406f80530f0a0aa46b58571159a0b246fc83311bbd0aa601882a91076514a566c053059a15c2406c0b9101a34fa4e4c4110fe12036a85880c932301341a989910b0e364a406c0810c221a9433984f48fe315842b194f28eb70ebc5c54433868e0dca0ddc1bb02210e260628dd8827f0e348be409f872245f2026ce032a4e380c2af8563296e0134566813f013d06de6e382131b61027e02689c903aa06dc566809f16e235240b48d1c86d3033c3ad413f827e084c5b88dc6836f01345669447027f2dc46d8404d959a380c026809f0abe158c0db8369289e04fc6668d2886d306dc701804d0abe158c6ab836907da2c3469441b7836e380c2af856307120da4701804d1732027c29a83ed161a349a1c4c09f036e14d45668e03009a2e642af8563287e513c09f8b1902ae349a0dbce030abe158c0db8e03009a2e6404f8c91009a380c5cc8c9f159a27241c4843319a2027c09882d519ce31e44068d2f00b61fc40ab8ce91aa656646bd4ce9973233a409f935b1b0933a61ff8d551a8610dc20086691a62352c067921298f331e47014ce7809a380c2af8563161a513c697443399a2027c09882d51c062e642af8563256a0da403a83ed28a2203402d87f10866349c0ab816916312036015802d005220346894cd196e2336a648c0b516f6514404094b487130e2470149c9992227246964c919c0631e40264acd9c0601342af8563159a3244a278d2c9923380c0268acd0d3e1a6438a809f1732157c2b1836907da34a46938d1f0dee14d42868a7e959b2b344e4c09f1c0605a40ab8d5b1392360a566c09f1c062b340b481571a9a27246bb4acd959a027c34f86990e2a380c0268b0d1922355c95a8075199b4d6c0ab8d7e9923380c37b8a7f0abe158c2868368963335549ad8d7c959b027c701804d17322b34a1f8b0d82d2027a566c09f1c0601345cc92b500ea4d6c0ab9456809b380c586804c931707d48bf480d9a36511c68f404d9c06157c2b18605009a1844674404d813e380c58c804d018e38440b98dea809b380c67392b500c6157c0268acd1632027c01b8599101a262c6c081551ab1262e0ad816d1a85203664a81290d4a327ca13869f0abe158415484b71ad251146798c911c4614246668cd1131616b42d4880c99e732546a0816d1979325670b816d1aad324634f869919221c3c64a4ce799ce4d6c8c34cf18abe15842db85af133d20ee021883a99cf53947014acd959a380a672c3990866469426442ab89260aaa66dc03f007a36f265ecb811c112df60978de096f7031c8e64b75993216a464b4b3b9c3251c470545ab9b6a16ac6ee4b2f8abe159494581ae901715845ba8b7d036616dc5bd41b787960da204fc09f1b42380c4058e03197a1514a938d3f29ca182c3088041019a2cbca518acd010206dc0558263240e182c3098b3b19b62a5ca1483332882094266dccfd1c492cbe3028611165d2df62b08b7d16e932f65868e02984f384c2008e0a9563152c5584b8b8abe158433b91b0965f0fe45974b819c2e124c6b6409f9c061844352809f17162e046134c798abe158ca274c279ae634640b18d8e9717027c5c54c1da8522a5c5eace2519fa38525c5ce03230e4ad4038807525fd2e0659783ed09e92cee58c8e149667182c2af86050ac2178c7cf867e965f157c2b183689633157c2b183a71b452c4609b92f48553010c07782a8813f380c04f8b0d874e4ad2557cd451b3605dc68c439f828a062204fce031b42027c1c4c39f155d027e04f8389101745c495a43898a8a4ad40318cf1055203bc6b8409f8c22182c04f841d0d3e1a942af8563021e4ad41b4952700e201d41c49171079612dc97f852d197a383470a80bd080210cc3f7880b1c3a049c2498e230992142463c4adf81a60622566c55f0ac652da4e4c0e913912ac609e91d293934ad403a810692431a7c3528043008e12da466c2cd119923fe02092c891d30fa428a483b81ce4552396c6050d321cb2417c5610ac6)) (q (ReplayFast.packedGroup 6 0x207c47c864d08f2215c36886db0f7e4ab44dc40538b06014c31b894280a7207c12f891500a5097e3698af5053224b447e88f680a7160c0df86d3103e0a64233805304be23cc47ec31308f1014e0348af500d6160c0df86f50bda1b4c14c864d00661ac430d85b7275619b49eb8323108e23b43e880530ad9207e90f858388ce00cc01a8583161a246c49880e523ae272a2c1c46711fa119c2c189cb0d6a2bd44e28299006a00dc4b389ab0c6625cc2bf45838b0600cc01a8949103e3b824a4c46715ea13244d586bf138a186c48a858305321934018803512361b7c8b48479110624c44128839124615bc3378e4f079e252240fc9b10b060a642338035053a207c198891b064a3f0a4d8c9150b0600d47d745838b06245612d95a6920f05747b145838b06119c019803523b2119c57a89c50b0613244d5861b006600dc48a8843105e15a478982a12095160e23389cb08ce2bd44e282990b0626ac48393aa8b072bd423389c5053200d401b863324ee160c2bf88fd0d5a25ce2d2953b1235259e35a84672a7a246a48ac46705322adc48d4907864a246a465c06700d2232646482f5103d2326019803505360a74770481f806600d47db82a11df511e6141934e85330a641218467243e239214cc46704862394464829911ba18a423c8243119200cc46a80ff1e110a66121829911a911e6121831328c607fc467429984862324121846711ca06fc46c861b0c7e199c35f8033006200d4034806b0436096c85688df0bda0a6436985b727ae014e14d80528533090c23388e5037e236430d86670d7e155c38e8033006a00dc034806b11be17b436985b7276a15b476f8fc7103e11e414c483b843e0fda233c973120e20ec48a824312ce235446788cb0642119a4b3c973122a18744b38b691209259e483883b006200d44d8825b043520ee35686b90d6e20ec4b349b1920e245430e863f006200dc8b48325110659ec41c84f72aea19ba4b9c923120d24de2d2914c924700c401a81ff2835241e4d88907064a2252483c923122a24dc4b989071232585c3fe4973924625cc2338914926f248c4b989150c7e24dc486850b24d125ce35786b912e5248e4918b0d16e2142c5b88b2f0d76245430e8035052e4594b3d886d1226243484f9581228a24443478bc496e3245449b890716331ae423349b1922a090c46888d50ffa21b484f89b092472454121892311a2235446787fd10da427c58c4923922a2dc44938923120a1ae457b4b71922a18745b4c3170d092cbe48a88eb11de1ae465f4b2181fe21ea342c3230d092c6643088ca9363137c465491595ea24524b8c65117e9245648a8970928707fca31468583f21a1248acaf5122a090c57a88dd12862a5c0729169125a220458687a508ea23da4a1c24315ea23748b4887f0e9e1ff44d88942961b00cc01a814d21892bd631691d4959b0a042bc49c9a2f2264689e829692fb00cc15b495f82a653ba4a1c9a1128623fe362883a82ff220c41c817e902b053440a483b806a00dc3188582905f18fc336480d8c522da2264c035006e13223f8c28521511f6631b8b688fab18d42888031006e0ef41fd478584aa44ac1274729806200dc738907d079e424238ac64b280116ae2d7899c848b1abc150829f048915e62ab91b88ae3187439445658c3a21ba264c6c524e91226019803523ad106e7178ecd02ae3b0a1c4c91b01fa24c212fc92b037e24c2124caf521a9090e13195a6847f18748b241bf8d9225f2091c029007250d204ad31f029a0ac2029c29f1e0d001e2b880530a9615c405a839f000d015e16494a8800f0254a22805700a615c4003869f0d4e1a641c4882f29c2385c7048b810246084c3ad82b90e2a387c656880d2899048e2b88057016a1814309821d0d4e1a6415482bb165d0256a22805311d2001a02bc57100a6152c05a8dfa80a7001c02980b5009a0d4c30886a50c0a0fcc9ab84f480a715c400380b50c221a940299357288a2f3428a4053809a0d4c30285ef0ae202d40c4800700a6017c35380310d4a02648aa84eb01f1014e003857100ae014c07480b50c2204f43528bcd0311014e09e86a70d32014c084809504260ae202bc571000e015c0298337012b517469a80bd1ba5015ea238571000e02d4309801b066e21c202ac40d0fe1014e01885650ac623fa003cd2f0182106c3c284c9071220bc0038dd11ac603046ea849301be362c05a82a9018202dc69a80b5009a0d4c6a5857902ba02546ba87d507fe484a003c4c90f0a0e244178d2f016e037c05a804d06a6157c2b0875b0246001c12f83371abe34cc6cc8d9d1b122e1c6ca82cd0926364466482431b0e48c4a238e60800f048c69780b701be001c11f83371a65001e09184c90eb61e141c4882f01be014c02b8055009a092419b8d991b122e1c6ca834709260dd4a6187d9000e06fa124c12301be0cdc6af412389921d6c3c28389105e037c05a825f0492048c34f86990e2a12246c6412384be1a7c3ad86990e2a0e2441781232852157c2b08bcf17a62ee44c88b3a891315846cc8d9d170e1bdc5e9412382461222124c25f049216ac6b882c91b9116ae12f83350b550e2634f86a5071212da406c04d0abe257c23f85c31ab635042b48cca899313246974785883602d41cf857181be368220dcd2f0836151c264c0c31c29106e69780c30d3e) (q (ReplayFast.packedGroup 6 0x208c03282d500d2090c00781c30d6e1a3436c81bf0df5091612188db0d1a244a057c0af0486237c346891880d702bc00682430fba13ec486868d11a9019e033806b001a4994019406b848a2414057892f0db2090c46780531266019416a8069001e070c00680330d6e18842ab871b10ea21cc41287b910462144aa58a2b2b5616942b586ff08e6249a033c245001a14244934065801600d44be4037a31e46d43464033848a002c01b803324ee24aa019c00b00a6090c0338065006600c40078035006e01a4035825f24ee26ccad381c312220adc429825b063e0b54176954f134256ac321881f1339097e0058243006e49dc46c4245961a002a006d5a70016003401b9277048a09e44e24245922a00344d5866700d201ac05785ed001a090c472864300a6273c005800f00d22c3449881c3123607e418f95ab23ea26f2057c489001500461c48eb680170a643ef888f001a090c0198035116a00448cc84c90afe02bc00588e511a2236c30e825f11be1b5479182451f9915fe01a80370b0255042bf400b8992003c03482430fbe00448cc81c50712002a264c7df0022466457a806900d613242f34389a0de08cc7fd40af8fbe00448cc88b505322bd42c180af04be26e42d389a484bf00443ef825f15ea1c92057c93f0b4e24ea005c2430016019412f80af111e00cc01a8e8b1cee0a8475040118fbe003419480110e52272c1c489788e531f7c194889b116a18743c7889510ae223a008c2431116004429287de880b1aec202401180d6097c3ef889506520c7445a8243001e00441bf95250e511e3e121888a8e53223c1408299001a1ca4515896d127e26f44c2871f25d6118c47f86e50f7a15e44ce4729801a22f40dc86e30c86223c140825f0e361aec4648925124e24a423194948e4b0194018803700d65534301860d258e0fec2a1845c880b0c54414429984be101457a89590e4a10a44a787df05321ca412f8af50fbe0a64264c035006e01a403584c90c6617ac2bf472984be10144ab8af512b2019403583cb08b201a42f389510b4e1ca2392c91500ca01ac57a825f079611644478033006a00dc3928fc51e1e0a848214725880a097c006895b111e2bd4032806b079611643c788450e9e1c923c7c40504be090c4698af512b2190c006895b0c4a19ba202c24315ea101446e84230c8200344728625076e0194035825f079611643ef888f001e00d4034883b0e4a21d43f48839080619ac1b685a50f1e0c140e288db0b0e3e9a41dc03720e91c9631286bb0e4a1c8c1e9883a8f1f090c01a80370b4a15a43c74405880a22d657a88b4880b003445e84230c3e01940358af504be0f2c22c888f006600d401b871b0d761014392872310760f4c7e282a11e1d20ee0198031006a38c41508e50880b108c30f864f076e01940358af504be0f2c22c87df0016090c057800f00d221d443687e9107219bc33585a51076101469c836d0ea60c1411481c51d1d20ee211861f0486003c034822b045e1d4c0e18dbe8fbf097c4478af5001a014c121806500d6239c4e789c712ba190c35d861d0fbe266c22e842510762534907887510722454337483b801a014c4e7861d0486239c3218031006a00dc1fa84f7052e21d441c866f04b618e441d46158c2a0fda3efc053001a273c4bd850900a62bd44e3825f12ba23ac43a897b107223bc47989cd11ee23b40068053139e1f7c26489ae91ef014c57a89c704be2574032806b11ee253422c8423211d23de0298af5138e097c4ae88eb10ea20e447788f3139a019c0328035006e01a403588ff136641ec2b48fca91df003402989cf0c3a090c4738643006200dc33588ef083e108c1fa894c91e7014c01a80370b4a16dcae089ae91df003402989cf0c3a090c47386430cd6108c476c50d129923ae0298af5138e00344e7888f11971aec5f5425f80a6149c12f8933001a273c4478af5138e187435d85191336140c9d488730fee148c4bd898d12022b2212fc91500a6149c12f89231299097e0298af50a4e271c12188e70c86223c033806500d201ac12f89cd03fe518c48e86331bae26ca12fc3cb001a014c4e7806700ca00dc034806b063213244d9825f2095232630e8857863e54e240fc6e32ac51f56212837121010a66121800f002201ac14c41bf80a6090c47385a50b5256ac46d400da15a00340df8033006a207c15b88f9250e1f54476481fa43e019c03482f4801b019c01a8069052a003440f88571f7e0a7c17a902690af003414a88ca903f003414a8067006601a44648f08801b0a54006429389461372006c1bf250e003437386c30e5e1cc4302800f0526492a3eec963133116ae0fc87dc8b07160c2d547d591de03f447541bf837e014c85689cd0faa266c033803300d625ec27284c312023c720dfc053215a27343ea81bf135e0194034806b0f4e4f142f6845f138e25342db87288fb306e436547d58a1e1f643ea81bf00a601a4033806500d6146c4d947d580a61f5428d89cc8fab146c57a8053037e00cc018803700d201ac2f689c70b6e1f5412f8f111cca05d482445838b6e16a44da44678486003c008806b0a420a6632c86ed0a3e0dfca10425f80a625341ab897a80a7160c8568053103e23e431b946303fe24bc18982990b0642b4029863728c607fc4978323037e269457a8a970c36183c0fb95a704b6) (ReplayFast.packedGroup 6 0x1942e182870a46323209ad287026a13b43d38a9a89db4a1c502413592f243944b3928712e6141c09a8b6f16f2143c28b94f124222d9209ac97312f24394943813525564db498289630a1e13b45e4819d19c62c0c661888f0d7a51bc3748cea92f7143c9b6497392f243944b39287215a487c4b94979a50e487c5ab497396f257cc5c4496d951a29a454f95f31535259e9438af3148d258e41d930492bf01d493f42bd83de07d415e4265814e0994976495d932231924add5c7137525660fe94e6891f123c190832515490a2e0df828b03851e3604394cc8b630334a3e44cd824e133421ad1c1012506ee06386fd0df216c421a40a38c0e18341f080872961000e319950c800307443c687650146000400181ba84ab0814193825492af1ba42e486c50e2118a6314867e8b27164c8794951805200b4017802b1dba38b41f68ed8929f0ca48f8494d86524adca0a484d8c6a1b0442649498c3a4c64632484d88c62132495c02d005e188449549438dce1c4a49fc5d5094d24ee041815292674484abe49318d72142414b46cb864a1b2a497c44b188d24b635f856e92571adc2b7400b80163c0a494c00b194d178600585e0924f002c5de491f8016247a492c00b176d248e0058c748d07002c341491d8016331a1ddc00b0775246e0058b4e8783002c1e0491980162daa48ac00b1555080e005820286f7002c1bd444d80161132489c00b21d5244600591ba921b002c8d6490580165402480c00b23410246005809091ff002ca0545998016166247ec00b275d23e600593f488d7002c2354269801609a247bc00b214523ce005909c91df002c8c248ed801646fa425c00b109523ae005919a91cf002c8cf48e5801642621dfc00b077d237e005915491bb002c87e48db8016439a013c00b004d01e600580788557049c15548d9829a0cd41999529216e225415b86a3051a4ae4388814503de177c31688d92936054a46cc00b00ba034cad193ae8d9706e436548d595760c941918b948d971b2c8ab883491a7072494681e90e2d23462ab86bf0502213a467d4730e5d044609281109193049c249840119c90d563598354827f00fc09f45818b02078a202c283080911b6144846c8b7700b42dd48c78c46574a45ec6bd1721131e35884c6912f2c0444b48498d6e2122277d44509dd18d627e8634916b04dc0c4489b826e4bfa2cec60d0b39219e359886690531b044144433871610ca1e2c289037d01ae1e2806a8e4b0cac3924895829a49f2447c14d24d50afe0a682be8577053415d46cf829a1b3a445c2792aad1e860a687a08f1305343c448798d7a331239dc71b0e75023e047910c860718ac18148498e362122277c63709dd21be35a953a90631b8c418483b829a2bea414c2832355207e36093028ff31aec43c47e78d624ed23efc6b52a791f7601794908f1f316c026472989f64972392c1fb0ff11bfe00583b103e646ca2e2c1dd0b8904fe063813e8d1729fc5808a5c8cd71a2c8ff46358d824c5227fc00b2c16461a27cc4f9118e18d402380410786107432d86550c7622ac45488b711663194441887f10721d3c335889f0dfe230427f86ad23bd13fe02380410786107432a88b70cb622cc632888310fe1d3c31d88390cd6227c27f83f306a622043fb88a309fa2b1237fcd03114519ae214861f0cd616942d785a7117222bc85684a711824b5444846358a4613e227fc6030c0e107227cc8c709fe22ac00c8063114222bc31a889f06ca108445184f906ae41ca31ac4ff115e228445586351182188437f88b716fe22cc39288a910de228a392c3bd008e011400c806100c654441fe8603264d1bfe27f83bd0032018c31593268d131a5c34d84b68c6b006403183bd0c6a4c9a27fc8a1115613fc344805f008e00544488109114613ec29586ff084a22dc62288b3231621fc3a792a88dff224407f8f1889ff22ac34486ff09fe228237fc995002a004c44f83bd12bd1a2691e88c08b9b011c02184690b99179e072889c8b9f142c8ff45cd8dd612da2d8c131025e1bf22c1cd03227a31922c0d0f30b964c1a264c14128be13242bfc6eb09b913260a09370857b053415e44b38966170c53f84bb14e512ce52e8a5b0982299208dc139022e046c25993968917173c8f040ad8016438a045c40b016202b422e84570116195ca7e4373801631c2052c1d10076049c1ce85b10f3d00163b387d7014a00141b94489868e0e2c1ad448583da0abca03938288cf027410b8086871316243f3840285734c8439f40958282025214cc6d709822d0a13fc8230f5a1b6416c82a5059e16945e1425f846208bc7f542459d2e3a441168ea48487098c96f824f22521e72103cf0902d2397a0dfc14d0571064e068936682270e541ac40af950628441908a268153053414682be8127049c089406b840e02a404940678852108c5f6406589161a2424240538c6e086c1108035832606ba019c00b00f246840f987108063189c2ea950c801f0b1c631400d8b9a19e2005c00b001a09fc0a69620801b003c033800d00661adc3108053048600c447391f903f20c5c854403180ca002c0a696210d4600c401a95a706621d24034c6030c1e088a007c067001a0c5c033806505aa00cc006805323e621cc436882321a601ac0579227048a003c233891c801f019c019800d23e621b486980af10e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149c33390d918a630fc51d8bde98c71d1c30b4c3f8a924c725efcbdf187d2ef682d81591ef1216642c8bbd1f212fd65fa9014806703540194c5b9cb239c43348e6898b33bd479186691e3530b6847901d0cd242525efcc2d17be3b3a629c3ad08bd2f5633385610abe335c5ea4c51a15a1452616cc2d187d217e647885e988b3bd43348f22987f3dbc78c81551f3530b60b6815b1d892f8e7ce8f1b02aa3dc242fc85f1f45097e3fd8c2902aa3c6a122c25f048a2f8c8054c29a1f63e1a60bc16d02e6056c7614bf59e9a40c47f88ead17a304945e846158c1218525f6d52717c92f165088a1b1787282c50785651419216642c8bc51cba055c7b4485982b205cc5e144e389c621625f5c15502d238f25f2c6050c220fca1fdc6050c220fea5f1c2331fa103e635386a501f12f7e0b08f5897b3241415d42a197020a8414e8fa897a71abc91c4a3b968628ec2118a4c97a30b240004b0d80762c325e7c06300be13824e3c07100da138242fc85f1d8e055c7194859828e0bd220dc8590836271c71c8ec096cb2d941bf4b9786260c645cb44e380ee138a5e4ce611a323f2468981551a2d2f160b8815b1c752f0e0b78e40977b392c0b18f5a9773519c6cd8d8f02ce35ca12fc25f04892ede0f0812f22492ed650a85a714252ebe00e81ae973f2da44f64b99841e085c30b4b918c0a184c1104b8fa9d202725c5c60725292e26301965092072e2c5c489031c5605ec7684b8b971605bc0b581731c652e2eace816d02e238ba481c1791206392a5c4ce4712063b322d7c5b70b5e31421c2c3a307092d160ae8e488b770a7c2dd4b37966e108c5a24b819f563ff414f8eee96ff3cd481082cd1fad086610c94ce843f181c10f49cf939e29fa5b8cb7f16e23c0414f8fba96ff2dc414e829b1db52de630e93f916f12dee65a8d0719e92de635d881c96e33ecc77c82a120452c3601f8b0c94772d0c51d46958cce589c2128694885b10b454485af15092dbe1dc841c96d7128c2d14b6996d240a47a182c91fd12da65b48f37058a3cb25b4c2c7059a3f6246fc2c7059a3f72216c5b7085903e607c88de96cb158c8ee4b3580762d9242ac0c510a925d642a80c91669015e07180568ad300b42b4839712e92d9601e80391cf52d6e02281e500f12d5e3218c5296ab1d1c19742e783c20b9a569cad314fd2afe37e8abe969f0b24171439b873642441c8908087370e6c1c69088968710a42128a3481970104065807890ab3a0c42a8e9495a716bcb1e4acf959e404c80c4acf8a6a14c480a42378c3a1abc11b497392e6450a1bdc37b06a1209e3338acf104e2b4a59ac0bb1d092cbe1f3948c8333066487982be961b00e473e4b0381c20452155c03b0555027e01f809e85cf0e741734afd8c562d6a57dc63315eb1b148604af1805e490256ec493130d2b1619b8213037d0ab60a682ad0d55075e5628fff03ae3ed2562c1d903ba3eb2561cac3158a077c0e88fde958b2b0c7e781d520012b0e0e981e103ba3f4a55dcfe103a2400a55bc29d05423ec2492c9250762494a2cdc3a10b352ad60f281c2801f0484163800f05bf529c16f4ab394120c944eb4aab9946326a42cc41b02de21624e7ca970852109461449cd8de212da4e5c2d903720b3a4e3c15f02c638aa20dcf57083500061178000938b07640ee8fae920f241c72c49bd908e2bba4dcc647278d26d67d1817b1c9926ce7d181611da52346468887e9363050c06d8372935f07ec4d5c55f0c66185a401d0d3213e0a141908802934b4acc8b449a1824a038414e8100933b1844305841c93370f9c06b83a7027a5164a258079003e06a4746499987da4d5a2bbc0d7074e52b21dfc0dd0cee0ebc22c43ab8322448c02283ab0aee4b641df93be931b051426e49858e3658e20f4c1e303d20a2a4beca1705b22a5a4bcc4fd18ca4b3c56441998332071a4b9c6df0db61b745da496d8a6a3dc24b3c31f06462e7a4b1c5351e35247e7c590370a6a40ca47fc65b0839236e1918ab290630db48af482b808a07a403c45c5a09658048294443825e171221ec443087a01e2413cafd08462b722b6c6bd0ad9205e17693bd056e025495c406780ce2f94609406780ce2f8c2128bde8ff73d8c7b886691ef51fd64f6832513a11f8e3f18c1717920c7c58147e38fc62b0c1928b8e8fc70c8c1908ab48dfb0c844f546c986460c7c50e42cf8dbe0b3a359c1f927611a3e03b807309b918be7dc9021053e3bf22b3c187030a159c2f084d70aa61a0a2b3c187030a23fc2f0845128190f1e1e3891e89df4a4c430418f831e053403981ed05620aea276c6b318f5121e5ec8b9f08522f22143c2d90db21bf209ad3dd050e4a1c8728ca90a2204d40ff8637215a433498d84ef09da2ebc65d831d2b1e2bc414082d90db220c40ce8cb10ca21f9c65b42878a224a1c143848721ca3162243c287250e121c87290ad19fd13b61939188890f0a1c94384870d922a32243c50f1602170c09a80ff0d8213dc9439183090e0a0416c86d909da33ec31786fd10ba1fd43d1806525e60a9a276c6d905b21b042148b54890f4a1c5e89183250e2f6427b81350d8203fc28785c30c5e121c40b8b351601121e3fb95d10d1e121a143c511250e291c09a80ff0ace144428792870c6e42b466182870d3a460c4b6428786ae13dc46d819d1056209c3f187fb07b6) (ReplayFast.packedGroup 6 0x2a0453589f914fa1b7c248861d0e753056540831913f10c060a5806b015e2a0c5408301144d2db635b92d296572a0418b8a2684af2cac5b64183a0aa3e440988f911e7e3a7c05c825703052cae18b8319165505c60b88f9297e724ec07a80e9216e225a5ebc50914b92c6e03594ec95b3535c626850719392b3e13b833e893b127423d847d1dfd1cfe39f8eb092bf424c7aa8493210d214e5eb831717262b1c1928c208e7f3ab429a8e86800b124c002408f85d601e201ac2790c5a214c1108763006901ae047806b136631f439f84f50d361a84158807500da257c22e8639082623aa559c07505e926d64da816f02e639ba047c08f19125664551cbc51f4605ac790495398962a5a06ecacf265a03747c04089a72a02244a989028e7f0ef41e18454811f023c19e443986262fca165c2cb172e10e41918aa288732e5c58d408f811e31f20a4c663135d03762978f82811f2acc31c83430a56104c04780dd04e610e407780e9029252720bfc17f0e7d2afe06b9356956701ac22a895f0686104c06e846726b6240a2fdc0710bf51dfe60a8ad8887f10a4559425784ae1dfa173cabf13a9068e52d81a314e5070609982e680d707040354203840a0c9c8ce41c1a2da14aa035cc7d00d610ec295418f84f21cba035c06b128e33140e081070036331c0c741c1998a26ca0c7c62d04f22e2c5c488ea80d733141e18655087e111427a94dd17761054238818f04de080c0358609004e0d0c0e0911d1365063e35086a9088a10fc664818f00f20bac65f4cc9821626ca663cf730f0133162958cc104de11149ab89032b320d0a660c279258532fe197833c97cf1ce48c5864b0c9a2b822aecbe70aba31a265dd1af14612b2e9658aca9127224c54e4cb59c4638742988da0996332c465a4cb789ea0f0c2954c8b982a33ba644cc8b20b531f663e8c88996b41547c8853520a132ce227844900f1251e03a8946996332c42988533209d31f663e8fa10a5e3e72569c5df15a532c67c7852f1f19322e82c85311f25312e6258cb698cf2a7c5198a1d01fa29a25f4c9db13a603f44ea4893912628c23fcca1713ca28b44ff8a99063e1fe23c1c6d321a103166dd80c50f052b6663384211915259e56c896717d132a673c822f1dd52b5e1298ad687a701341e983cd1a4d2cce3058605166619e2045c0d101152dbe329956484a70ec41d68680838307041294397809a0e5c1c58e0a84e319545b7426b84d609c403c4ca78a064aa2648c5c915f52d9e1428b6698570074660481f8502207a569c5d521c2178211dd205047516be56984290b5d30566488c15084a30aa651c2c71df5327e30e94fb0ae1326e37e832513a932462148c148e331c6411682311d2530be7868e6302ba3db2483c9071de916ee53f8b01185d0dd61a3838b06e90e4e75f8f3b1e923ca479883930b7531fe0ae87fa800b2104002877882d33c5c0b48e66947728ec5c04c4f81a60e7a5f6c46921751bf618f86fc96071874577491582424e3a3d0c0d317d917760908b02814b04f456f40038bba000a016c02d01491b5631589148c8f1b543d043898c8e0e2260acc7f0846313a4bac97520c52f6e06d845c912f29fc44b8cc280033e1c74480bb00012c5e16382c51e5d1c0e1d8870309c128de51b8a450a0e299a46ac8d5162e309418f8bda962f235458b45af8b5e3052417d145229220ba3c1c783030516662cc8f6e98f3180c304825098c73bcc3348f1e8b333d843348f76835316646ce40038352000a62ec02b224d19be9d3866e98ab00740cb8870988b32cc42c4c1598ba31525f6d42f27111cbe17683428d871b0c3974bc5978a2fb47694bc582da2f125b6cc1506262db2064c0bd01923a625c0cb8118f1081e1038f92825740e47e58f211ff204ac2dd4beb82de05ac71b4a378a16142451b4b459ef23c840ae8e6e85af0b5c7628beb1eb10b5e16b8beb02ae38c216bcb451d9d03de07b947f05ad2e067a78ff3059240ca150c2a11701305e48282be81ef146c26d851b01ed2fb60b98f08978b05e47c940f7978a03da000cf871d122f5479380011efd2406147802681ef0b5c2758c17077a240419490d918c61b9c16b8bed1276311436280f6982f4364631935705ad24066218c63263a1b9c16b874909d6305cac483a91201318e16b931d09d6240a622c083171e568cac24c17a1b24d5a5eacf8b1e4e0b247bf42d78a360b5c5e2c66721b2149c66942d789b643b43479291215a4364621931d05ae52cc0a382ed015a043492381c904be0cc42938bc517aa2f7c7868ebf059a3baa5efc15502d63daa5eacf931eba057c76942d7a63a2f7c1de8bd509b6199c60b82d70c72083c631833c982f4c741a14bd589b64c745ea814705da043420d4bd597aa4c7433384db0dce0b5c60b4bd5a63a136c34786e717aa305e04a841a84bf30a43fd825f02aa31124e2c9c515750a861508eed05363b52479c6990d4e1a944794bbd9c4636840ad8d84936726cc60b8bbc936726cc7ae40f980824e5404080f8991f05740af8e5e991b3b240ba8e4298f718e411049758cd241ba42ac85512e931e680b8ff320663d3c63c8eae97eb40545fa80bb1d5931e605d8125000131d616682c9205931c67a38f31058a3cea629c2ed037d314614e902c92030cfc19e80d512012f7e28d84db18a2136c3739187012a)) (q (ReplayFast.packedGroup 6 0xd0403a807300da047c47b832f220e4e4c125824d08ba0002075d43723f614ac58e90db217632b4085810d263e14441a0802301d601d436390670d9e23c2687c0a5068534362b083c32619342e63e868a9a1342e408595bd0219324e03780731925341e074893a8d8f0e0429584b7065e1a7cb0a45af99b233ec61c85af15fd10b63458735002210b454b8a1714c62a3c3638a86801f45c45ed8cef173e003a682c0d9055134067388fa502ae3dea58ac217162a1cca67fc335083532de0b78cb699fb1f7c67dc97d19c533de7788f5f02ba395a5d0c21b1742088267ac05325160d0a679c0d31bf50006000868a973f095c21c8acb084a2e7a677d28f1572285a20ecb891716107221fc73518ce0c941918a06885302bc21f842892fb25f44ff41d5a962021ea2286370f3a021a04fc1d5013d00b6122900b1fd63f048358f451d4a419405d802c80a743940294ce7a0a64024334905c956707d455985ec99cb00ac0178f12859b0b347f0416f82de4b447ae416f82b205bc7224c8d9f163d940ab8e5a99173e2c813817320712dee5b18b2996f632340bd81791c6d059e6458b2902ce05e47654c8d9cbe05dc7844c8b9ed63c240b0905a98ab52f43404b7faa0a315255ccab916fe3cf41648fe298c72cc46d2880a97bf2f7c0af8f5c98ab081c5f5cbeb1c9a05d47694c2194fe095cb164bf582b23b2a5a4c42508712ca67908f7902be416a0b6cf8702da4072420cef510823cca000c91f00022e0429a8eb320363d4c57c8ff6963b1a6c35086a52b75015e38c900d1faa08cc74c400f801e015a304c60923a12c5e7aa8ff92072407457c8eb4962b511439fc0d50e7d2bfe646815f02c638d255ccb7f058e0b14795473f99ce56422b4c5951cd5076e0ed85688d2b2fd439f869491bf237c58b8f388e7f037439f85351ea23fd457c903483974914ada81ca8f1b035c3c648d59d763b8c1668ef6891f2e2c1fb42cb91aa0b2c16c848e939f49140f18c5492a3508c10c479f9aa208644a8403980721e7a4b3c1d103ba3f6a3cfc2310f3d10e6594843916910226782902519aa02222ccd28f0b32057c6318f18904f39746728f688fc70e2c1c790768d2b3a1c7be8f251f122be47c2441181a21042243c8d5091e170c58e406780ce1a52208c41115fd015e02b903b20421bdc81f442992ce1f8c243842918420c7c58a477f89aa134c03c4067939e1dfc03386d3062611e40728827157106560ca926c956f2adc76b829b1ded2bb60c88c54832b0654aaa477f8efe322a556cb85155a2a5a563cac715da03f455c4ceb9fca40f41198e9e99d35114ac846958d2a589a5a4cb2916912bfe1d0845c8113022457f8aa88d2b14b434a92d699cf083c9c64ce582ba3c12671cefb1eca057472d4cd99ed6323c7844cd3828e13724decfa1195a334a2f9d1390be626f2669d0931e3a39b4275815d1ee9334621293cc999b41fc2498f4c999750dc08584712175308e2d295b707b12efe7f995151fdd2e5e3578b3e964716941ec4aada51e2cb45568b230d1a464c97e4acb86324a3c1898acb172e308c5df8a2a850f1ad41434cc98da61abc4e44aa595960c6418b8aa4998f239c19d4bbf8d6a2efa1c1c025070532fe36e8cbe998b1abc14b4cbf8c9a0c9414092af20bd0fe6225862b07f1320e2ab8c82996f3e4c72f81571ed52dee737905b02ea3c8232dcb7b1a190dde32d83770ba2573a37cc6af0df13246477872e827304e49cc4c898d721abc5ff4c0d86e23032641c71f05061b0486e4c7f981644f497e448b80f2239c2454c5b8d8a1c3a24fc46305021b0424f4bc58b922f148af4c4d86a63242584c3170c3a4514342887f0e9e2c22625c6b90a121c8a614d24f10f52ca618c831716513056ab9959484ff0a0413f4bf38cb6560a5f4c6a30e251fb605e87ed26690e261b8838897a316944d24bc788c64d924c2c6bb13092f169248afa97530504a1e4b618dca0a144284b53a8a6363a5a6c65704ce55925a5cf091f2605547b541719cbe05c482d4b2b9876512a551cbc51546416a58dc7fb1852055c62d4af981762f42573c6070c1a19e2555c6a30e2125d63e684f480af3d9c8108f3d207e015c7f1496da082003e82e8f09204e3d048f781e1001d21664ba900c8fbf316463f8c5a8f9b181c30683bd2b210ce67d083391ee91e5e0e981dd1fa91e262b892e914c51cee03a806d08b9130e39d84c309762d8239dcb4b09822d4a39acbe913cd19f64b68f5c8bb326bc0fd87cc893b17642eb80788923181c306867c806b2e24a52803486d3418c297906c8673055c736407d80fe01f4713430180d6461c27f8301067201341a986990c0a1cd41fd859717e6095c0448a5c86731a64302873515b22cac6f94301996a01aa09ac1ff19050476193826324420ce410d8b8b171226bc0ca4089893a2be2035c06b01120474472852b09e604d48568a7f1602596491e936d178e2aac5d48c97169a1f7c57341838b6e1e2208ec06b011242b444b40898112239408e8b1b272a216208ec089163601ac65b852b08e20ffc08e8a83150229ac5138a5d16562b940c1408986024e540448903092249841b4821b0f2e0d0a248c14f02150c068b5806b163614ac180916d092249844ca831d15062a045088a7d14f21adcb3d44918a5645b41ff8c1520aa37c479f81831506) (ReplayFast.packedGroup 6 0x1a2c00d8471067a02741258ccb236e2d5439f40a3801e000413b82a9196e019ea1b800f847a052400080d9116a075c12b80f9073e0cdc19a928b22e2084c13180670a4e46642f581c9001e439421640678002098c12b820f042e084c11e814901b222d40eb80f9073e0cdc19a928b22e205f405190e521724f7458a85ed2a0654fc27b863b0386225c2168d0d18ce019c846932316e2121a051c00104ae083c109823d0292036445a81d701f20e7c19b8335251645c40b38c630146139c3e7857312da34544e04257847a00040a4833703ae03641cf88b5066a4a2c8b882631652095c293919917b617ac0e48cd904be439428885ae84bf2e7c68f4257847a2ca4000826303ae052419b833522e2095c2889503185e30e42148cfa84af00040a48263066e075c6718335185e0b2c66c423d84f200020ebc149000203641cf88b5066e0cd4945917109d630ac367808327ba098c13c80ab047a149c8cc8bdb0bd6071c6778c2103aa2a940eb8acb002242345b490330dee2c9211ec0010d9e098c0a480d9010602ac13c820f042613ac9ee84f309e20e7c45a8337066a4a2c8b88c6317322c742b98c2106d202240ead05b20b214bc829414981d601f65a58bdf17ea3b4a000c00100fa33cc4d380010292149403e852726a21c94271821f20ae03ac19f89b30e8e025c5b781d517c626cc27b823d04ae2d2a11ed20903ae1fe20a4c001043e415c075807d067e26cc19784e903f608f43e78149217218dc04e821d003a07b4467414997c608f45a5928f04be075c0a48ab2847b07ec31686752a91087e03a807705e9075e5a4825681d713ac5514089938231ac552407d80024a0c00089a70836000488586ce80030cec1a180eb01a60224000874700fa075685c863719d101f600087450e8e0d0c29380eb26a21c940698189023e22d4052917100fa2f6c29291a9251602240b384f709d226ac9a889cf12a221f42f685eb166a18cc2d1959124921e7c34589c5170203241c981d5251e47bc55641d5885e10948be84390ede3c248f7904b27224162075c0eb09ce0004293834322e201f45ed852523524a2c0448cf503aa45c48cc928b0bd62f6c6568cfc83ab1d1c19587450436078c0eb8cad03a9075e2f685eb0aea2d942d141d58fbe347a075c00101124f74075860d0e86075468840eba7ba0004293834322e201f45ed8525011208f48cc87490d4213d498883c9043e58dc87990bb01d6075c5a18b80847b0004292834322e2149ca6e837f00fa2f6c945808906561d145c5821b03aa078ca7088270b4617ac2cc407d868645c404480010a4e194c03e80d30312017c11e809716dd08f68c387cd081101f619d800101120d0c29291710572194c293832b0e8a01f430486291666441428a407da61e13a4988917123524a2c8e9805f027a520c4a388f30c2e08f41e586670e6a12cc67b8d0f12ce02ec13093e700f90ae68b885270ca62dbc5c582b885430fa422a41d7952e27fc53e8a99148229c452986b5167d025e1f4878080fb075c03e80971c4e08bc72a41d79d02583c71f41d5a30e13d434d95ba81130004293834322e202245ed85252b460dfc8d4928b185613ac19d832b2a4a17ac9ee81d51a3d022600085252b46149c1a1917106fe538c58891a916c64a2c61584eb09e6199c32983b52cb20cec0e1952511fe474c247811f290615dc33d895129c2075c3458089154a1db41508ef3098640123b6c76d1fba08bc74d476d961a1db405d8e751a2e3ac23b6d333225a09843f1879b1e2a41c47a590830eda33549c848ff8d02445c33f448fa2e20ae68e980db290651ec5d0867a83ab5384616408587160e547034001868600040428975057245c485c950313424a2c0be90e50bda123ca5881d50c6e0074467448f82ce13dc6718d1b13790ae64ba8085068645c4945817d00020cec0b3831d09d2139c15c848f01a622d41cf80f9135617ac47f858f0bda26bc19749ab9a3e31643fd815f19cd15ce2f585ed11fe163c4d5448f82ce45c49458cd904364a3c3ef85ed0ae64d7424785148573059c27b841f0f9e33644e0825705724a3a47fc9cd11fe14aa68dc7df152e1bdc7388f7b02ba3c8a688d4e1168925d604283432516000427984eb09e225d40698083127622d41cf801528b64e5468d8b8f27ba45c494594e120b6423c79090932072347412b839901920a742f5935d025634442614d1f952e4a3cb164d1da0b630b49474d1b92ea0d0c945893b002a516c069839f09d613cc042917100022f6c58e852304324f74a70905b1e42424c81c82571a2f3354261436986d241a258ec41317b52686a4c839e8d9f13ac594408593422c741a180850d9d34564498d1386320c5c4f74d118b2a2732367c62d0d9e0cea21dd1870f9a53bc32a8409977618ac475408581a6062402f91712516102421d867307d218b400e801b010a1e041e0821d0abe06ba21dd18729de195421d8bba9a1f3a04713815d1ce5209ea708826963b2c7419d4c6b864632ec18c89ee963b0acc1974a3b928e474a4d0c4f3068625d449d80152516516caa491128abb1574635497589d6000459448f789b60c02367c83f065d1b1e2818892849b1dac4d0424b81ae23a48c38974800350dc00040eb947629f2000ccad1a1e33d40008d0f0a2a3112000c0eb1a1e436c656810d263e))) (q (q (ReplayFast.packedGroup 6 0x182c302867f199e07340f88667009a00bc0428cdb225a37621f8c00b009a0d4c6ae8245966206f6005855f0ac230cc1f8415782ae0914a9481bc848b09140ab86a71722329419b82ba848b055c12281bd837a055e27581570266165c204cda11bee05646c243ef8c261814a2483ee87e3002c2af856119410fbe005860b0abe18142b0867f0bc630721e4c47b1c390aae23d82aa826304c402643018b2e461a10cc1d303a2372a0f7c06300ba115a0e5c0df1b16030468c413188f612046ab412d809a157c49c896106ae260a042c085009904a6286944280d704c45be8d98806704a4096400b801600cc0a281cb25ca072c0058033189e2e42019c00b006601aca3f815680d71a9c035872f0426314a035c00b263e00ce00581ef190a00cc1d681cb0c161a9c291937d00d60afc15d82130e5645ca0f7c0330792002c1d681cb0d3e1a64621868f19a6516c3ad871080670c0434f869900661c4417683f080670fbc0e5804d06a61844302803307ee1b0c28a8219177100ce005814107621c3434f860b0d4e157c30285610d320fc406e80330cfe06fc0f78cd687e34c7c00543ef80161c3435382bb284601341a986130c0a04cc5f2958f230d0f860f781be80173884005831b85da269a005c69f0d321c4c180831b00e2017406d800b240d0c6e0e5869f0d3237ec389430182662a8a130d44511d104ce27583c8826304cc0988d8c849732546cc42458a1a59720e5c1cb048a092c10c83008497092c026835304c215042a38be5289613fa130c2610603184c12586a7061d098634c869f0e26092c30986a706120cc40e58301010619cc34f86990e1e1a9c1f090b72845092e34c831b0d3e1504389824b04c10f8630586130c0a19fc6f1887084c309840e583c996a6514c6b9815f1a890c6e13081cb1779098613084eb1a0e072c55143018d3e182c2af85610d321c3c2aa8713075e1d6c55f8275245109860e58245848a2ee42a08bc90d321a7c389824ba572269a122c1cb09d608f410cc69f0d3251fcacc8712839701341a986110d4a15142a58be5039659745e641cb8a921a6434f8713066e2e420dec6110d4a2f320ccc06300ba117a054c073009e05340548b8302362252054c073170602a403e810581de24ea054c0a91706106a054c4eb1706240a039c27901522dbc03940a980e60b2c082865301ae02a45dd89b30c5a0f7406e88ea820b013c3298199020a0a8a0ccc0830ca6054c68384f3051a086415f411794fe2c045ba40dd802a072a039c073009e565c13c811701ba4b0a08bc2790596045c039804f029a460c5f694dd08d2512cad084f5049610ec1e3849100e201bc37885e881bb13a4aa440a981ae0fa45dd4073859602a49ca804f05120bdc0418667029a0a5407580e909d613cc278888f0da2066425084a9139a20ec9ad9599042643cc03a807300be07fc88f8b770c5a06b448d831d0bd20d44561945910aa06f406e8cb104c21e643e1831b0a061a520deca7f1602330c64c8c9d192e191c39e419981d613cc2759395009e0a240a6852b0caa2cac08281bd0601045e2958b2b11ed02a61658083009e053427581532b464e5468384f3002a0a340548bd903da23dc478889703322d1c10982452cb2045a122d3bb04890da62c3898685970ae465b4245848a274c4ea89eb01ca279a0dec4a1175206f429542b989d605c20ebc06300c221f20e5c05f020d04ae9c893730b71047e831853520d1045e36389c2809f013ca22806b0abe15846fb8b3110160c6432d406b8c163e5c13c942322e5013e000806b263601ac00083c90002013c0ff85fe809f04ac0eb82cb07e20fa41f083ed000201ac9c59395219607fc04d830f0d3a1aa408b807d22e24a2c4d08335116a15cc0279554822f01ac00082cb025607fc0eb83f1057212348ba83e9271609e40e5888b0cce0c3c04d939507da1a040f7935f0bae01f467989a1022e062459a811f17020da4064839919ca0fbc3cb8aba87df45f4896877910810da682c8f1d02be3dd2165c515025701ac00083c9059601ac000812b077207fc84d42cb83ae01ac000944b11c904ae5f6852a820b2afc0ff83ea80d7075c035965d0c7204142758732820b13ac00081d700d645c4b2e81ff05960da431c8adf028a33cc9458b63272a041402483ef0d160754a70908f1d6a40e47909093073202f4015829d038242542f5935d0b2204aa1e0c17918b10da658e83ea859700040eb806b03fe59749ca82031116126c27991050c7619440f182792cba0b2c62a94e8859733cc19d831d15be0514b2e8b6302fa107c1f394e10d164c8c75a901d1ff2586c4b4410589e60fca035c00100d60ca419e910b01d501ae16584eb15460414885941700ea017c0368c8b00d60da4291845d18f90b2e00081d709d6222c13c8aa321f20d0a0abcd2f1b42055c6c241d783ae000486581d700020b2c945833527160f021e4c32925f50f065c4821b171644fc0d743b5a8060e4e19486a324d90da65088bb114fd045e48681370c124c5c08b42cb83ae32da15cd1670a55097e12f86d90dbe2a7a12fca190da6287212bc7f5140908f647a8aae83af13ac0eb420181b644020ebcb7b02e326d40b840a38cfa3dd2033c01d0026006c10083c0801f3fb463a8f468003003c000826304ee0aa4033931f0146342410b810b134e) (ReplayFast.packedGroup 6 0xe0419743898dc20e22184c331061101b62a1806c80cf15640fc883c800f001c0334447800e1e32039c00700e502a600380a88883001c39f4139800e04e2156c007055910ee00384408873001c5cc442f800e45da216c00712650eae00383aa8853001c40b411b800e046a204c00708cd0fee00392d88117001c04543f1800e132204ac00701290fbe0038bba87d7001c9d143d3800e58521e4c00727250eee003920a872f001c8824381800e55221b4c00722d90d8e003955a86af001c44742b1800e0ac21a4c007298d0ce600393948637001c9c64301800e1f6a15ac00705690aae00383ea84c3001c890424b800e451a124c0070c2d091600386aa80db1434036423d94160a044f941d793ee27f44f687d913a106ce5108a55149203f4505413193ca45a450b4129863a2c62085c3310e2d01b628d806c80eb28940728a0e80db01b4275810b00ea2d346604075836601f428c851709ee03ec03a81d7025204c444941d783ae2a820d9c07d00ea06cc95c82ed26864ef2085c4eb00da565c03e80758216043401180748477559c13c888b0ca2315203ac07506c501b628d806c837b118c468406d800e01b427584e92ace55243078cc12b2e17fc03e416f953e29a425e8a76822f045c55040df92e6458432689e2819f43d400380cf047501b606f81bd00da05bc10cc51b153507c65d58c5717f905be07d84f70a2e1464094ca971532298c5208a7102de1ff2036c1bd01be04a403641d7948e2a7c53b8a6918521ff2098c1312556072c357829710da05bc84f8c068397299450c8ba7163106a651180e5141904c6098886d213e055c0d1816f90da427c43987f710f6454c524415794e6454c52a41318ae2055c14b406d89d6146c28b851900da291c54f8a7714b206a4534406d80da2a745338a75026212f4846406d8c7e13dc03681330e7221fc3a7829724ca1abc2538a8880db043408589a700da006c04e8b1b067205bc6468d0104b61bdc54e81b7193d06f606f812903670c6c38b41a9897a108c846412981be06f40944157862e3222094c5170a3613ac2d284f702ae32dc93b85fb2b6204a20abc10d021601b400d809d035205bc0ab8133036645e20dec0df09d606f40e5812d196e06fc10983428397001c3828e28837b0434085806d0036027465b41b79486108c52a41b3910221fc3fb874f0f12280c53a8a9d1642299a0d4ca9f148e2a8453b824914d1055e54b8a711532298c1248a4082671b4c36e8a728263295c2118a44825b1a745f4411794ae29d44f48a1b0d962a4a06fc4eb00f901561408054810b152c58e403380ea00ca005c125001501ae144892680ab0c944e5404d817a2322019c0771249002e0e98b4e800f00cc0e580070e5a5382003c00b000e00cc026835317ca154c2258218801700cc0038611230e537cb2e8b28800f00cc0058561000e0154022804703ae01ac6cd8b87132e511428189be80d7015406e805500be018c0038033001613941308131049614c44b24055806601341a9806b17ca01541d680070016517c019804d06a601ac5f28055075a001c00586a709ca051c15d84ff000101ae00381cb010a002c2af8561022e1404035408583960154003800b09b6526494e80851b3a037c70985230691037e005804d079a14cc2dd40858016394a035c4fd047901560198007001615842af8055196a045a02ac055006606a202ac033000e002c02683530abe15842b185e300aa0f2c5f2844915fa1d6c7de81f1070232d4035808514fe2c0464c8c6f1c1a0d1c3ee837101be52ec6cc40558066001c3968cb515b2072a003c0550366151c00581d7008e010c2968033009a157c34c892104c2001c2258245025a2cec099850506ae58944d64133802a004c005855f122625dc2d4896a800f0984019800b03ae011c0228043009a0d4c34f860b02ae04cc1fd81b7000e06f4678847b265e256a003c397000e01340178e191ade0aac70542619242002c0eb8047008a010c01985611c3e37147048cbd06d106ce02a8033009a0d4c5f281cb03660984a2583d284c3002c2af8561128a25042d4893c848b011c021800b03ae24840968b3b008a15844a28941047a12f499741b38082011c4ce8033009a0d4c5f2800b03ae384c69e83cd184e24d202ac0330e5a06cc2a3805483670154019804d06a62f9400591870a2e271ca3f81b2847b002c2af85611861086602681cb0792002c12241cb8066388a02ac03300aa072c3059187077650da0e5c0330aaa112c2298033230e06ce9ab823c80ab0fc40d9803300aa56648c340558066002c2af85610bc6388ca148054836700cc308855f0c0a158c180844680ab2f2c6348507197100ce019805f00aa01740d9854f0311055e02180470016075c490812d1676157c0ab8132836700cc490800b03ae011c02280430ac238746b888fb15ba38320abccf10f1e26a2099c9210016075c02380430abe15844c489a3136e06cc59d40338066055c005804e806700cc02a8157066e1a9c68282ba80ab13ac20440338066015409e815723a600cc02a815700160fbc8b8945e810b08646d981dd1b69015601986130c0a51241a14033806604cc0a28b9101a64bfa019c6050c1602140ab86050016182c2af85610bc619fc667805504c24a2c01940858cf60fc2019c1cb001615842af85e30066)) (q (ReplayFast.packedGroup 6 0x404424a848d0732049c09e803b0fda0ffc924900f08f601dc46e901f03b63ebc1ae81e120060abc656435d8076049c0ed802f0732543c02d84cf0fde1f1437b84370fce0d721a7c01f069e2e3a03bc077039a0dfc1a28af0860b07d47b1816120390c0ea57900e83eb15140fa429f82e63e1a14dc14d05610a66206924882e740740b9900885172e0c77a4237a02e3d8ca82901c800f19cc3e780970c5a001a112c0e126d20a7c5ae41f5aa5207d477a41fd8a1a06220fad01d02f240220dbc1f511b906064b18f1c81ab061c0c2807880631434315844b01aa17bc0c0855501a600c40c28ad281ab0604018844b0c56134426c83bd0bde1434569941101aa12a20c0c0310baa143418140318062159c670844b15ce14341fc862b07e6018c00c82132a1a0d9a018cce108962b9c28683f90c560fcc2aa818100325614109803083033384225850d0aaa136426b88e68217149418e832b066213f40c08299036e149c85686e704e609dc13c82850e3e042c5298a631532279453886b90dca118c0fe88ed14fa13ec855831513fe053427187110b4a139c54786590b3a0ec20fed0ad15321b9c38992bf0d8a27fc2998a8682170cd41958331036e149c373827304f203dc38987170d8a07f403687470aaa042c18283af07fa105c9aa828a83fb06dc19880f70e2e1b9c95f831d066a0cac0c082990a4e42b412d84b103fa299c52b8a8114ea109425d908c83fb07f427b8c7d17ad07f630e81fd044a10144ed42258c3a07f418a840508c107f64e88643053506de13c829903020cc41958329066a0c740db81fd0a5203dc53180fd152d07f639a827304f2096c112864f03fa157c32c86ed077e06c413f95ab0b46492426d80f70b4a4bbc93b8543153208dc54b43bf8dda1cd432781f9050a096c1df86d901fa1ebc53182d901ee27d4271827e877f2a5c111c52501ed07f632781f9037208d43c991390fb2147a0dbc18106560ca439a81f905320a1419a825b063a06dc878855f0dc619240dc8561046a16943c983bf091e149425941b786560ca439a829903020cc412d831d0cb206dc0d881e316e6138c0fe82250c9e088c22f852f140203f44fa42238c6e2c5411141fd836e0cc419584e30a42013a0dbc32b0dda196418e83350652060414c81fd0e6a09cc13c95ab0b4616941d285ed21ca117c29382250c9e1494319865904f2096c924841724ee10e41fb8237152e28040db831516f108de07e8a6313ea0c5411b422594aa03f452441fd84e609e412d83050882157cad5822503f9110639a81f90dc619240dc82350f2644e42c6852708820dc428fc5250345110652995c314a90efe89c806d0a42147c9ee81a308be1f64aec8a48860b43bc0f18b730cb21bb422083050a421f941df859a8ac319240dc913a891f56ac247855f952203f453043fb9d260b2473f43b18dce053438883b109ba05041fd82b68a670c546414447958e2a5a220c6390556088a14cc2990a3614942938279142e2f0c508429984f20a648568a1a8533146c3458a170656060414c861b08810a6614c84419436439450942999436286450b89d30b6e155c38f825b03f2190c33688471086208c14c8a0f0a52282c3a98af3141106061948181140d0a6e38987170d5a24da0c0c44704f2060427e833106560ca419a851b04e609dc85686e70a661dfc29487130e2e12c435686c50b4a110460f8c13165a2ff460d84fb123e482414d8b388883169412d84408a6742b4373825b145a03dc38987170d5a1694220c533146227542208a268a67169412d8c0115822974321914d09ee31f429384b08883190c220444784f2060437384fd06620ca40a692bf0e2207cc13b877f01ee28b2220c4fb229909fe32c8b6a830309e40c0833106560ca419a831d04fd07f632c83af2a321104a9281a503fa111c111444184ee196420691010fca147c248911b24920a2e21c83fb0eb109fe12d8a2f13aa28b4357861d088228ac1458847108a09fc3a789ef103a1c8c27b84e315462e0c0b98bd489c70794271428b84b6275430e84411456190c33685a52b5607940f1828b13de0b64689902688833054b33418183021d1c19a8b830a6626cc67f8217088114ce292916a83030ca40c08a2e860b4e041d783a10609060619a83290656275412d8533146243945148a2d0c86149451285430abe289c50f829927aa06022afd3c5009d150e24893dc8a670cd41948a312cb2124403944fd86522274198832b066a14cc44c8bf70a860c5c2af84fd11c203f446b455f937603f44b744fd83f206e432484fd0f2644e446088b921ca552c4574543a15a0c5c46045338656096c44c888d17ee16ac459452fa26e473c97544ff89721be227ec33d06860c748f344f581ee4afa205c6570c5a31dc5a6838107a60f0c4bf43eb8dd60faa101c6d3030612b2059c203107e102c66f408da4c6023405944f1aa3a200c47144e99222239c33f44e78ab21b845e3886a89cb134c26a8cc685c304949b082e089c7078c14544c98e324032261c4f7217628da254c68129660d0a250c0fb11290b9e17386c91465126e35c899089231504036448f83723fda0ebc1d713e5121e5a6838108164832240c1f90fe111c636c881a811b023412441f183e22a5a036c50f00d9119e5bf807c88bf28c454e86cd14cd042e1df810a88ab) (q (ReplayFast.packedGroup 6 0x18c22e8259002a004c0a983070332104c0fa426f802e0174031826f229e146422c426f80be018402e8063002a096400981530652528444c8017116e0c744608b191145096612c805f00ba0624133c54b04b3017c00a8107083626cc1f4944a81bf017c031854101ba138442f94f9289501ce0238043199a422a026c047008214248478259210d005e00b826700e6011402080430a8a0ccc06f8335162d005e133852d00e6005c0238041008609bc2a485450a9609c4454800b06360ab4119906920c63d1c83085090a160132138c271111909be28b826780e6095602f805d031104ce35482ba80e7099c27580730a32145c06f8133008e25c445088a918da22ca099c01504ce004c0a9838d002e1c8445081331172192c3578c7f0e720c6443f88910e9e26542e782d313260a4a06fc381002d02be379835680e7005c039850317ad01ce021807304ce13ac1c680af01be011c4b882550cce13e4459826f083e1b6c322852b05be12e42e640df81be0e32057c3cb04ce13ac12a80150026054c1b480ae871b095402f805d00c2018ca50426784aa017c02e806100c6528400b889904ce0e0628488a284cf005c133888d22d221fc3a792a924ca22441c095970bce22e21c1d59711210e06457893f1121095612a851b00be0174021818900e5095628d8653002e47c418e8255129e13f4446803711322274a5281f9050a0dac45740538a4e228200bc8c10f4e004c00b80610f764f7413c947315aa19cc029435d8c7e19ba18dc047008a010c182cf311fde124c7fb42e18c36186216fc45b0e71099e0fd82670cae480a169c94b24ca24f2156c0470086257a14fd06308024182149c04724ca421c4c18955133d09c602280412ca509be45b8c3b113d0966200800a84ab194c5fb804100c209bc1959224831b19040c640f581ea24040a9424d8c622bd2123c6d327d612b2122cb3d0e4d07d61dc81f4846f0534482824483eb18e412441ef862e2cf49d641c18d82575a0bbc4932101058e1c293790e1d05862a2849082b30fb43d0413b8cc6095208fc11f1f2902be0f784f8806f1a2c5088037215a2a0430e80af21da04ec4ef8a2710ae27e411192be815f42b45408a11006e2a0c31f86df0e7221fc3a788cb13f2056451380af062e2c248f98c3d14f105668568a1115061b7c54080370c7e1ce443f874f119627e444188390f72187445592ab29d604944ef88f9055a1ba453d953714f207fc5a8413b806e18744a689f9027620b43a78bd7248504ee194919914f6505432f8a4d21da277c3ec8c04806f29f409d8a830ca618b413c867b142254845138037050a472c874831d13be05643df82d3062e0c4c540921f13f105662d287b9231e29ec2e5868a806f04ec5418a7d0d2e1eec54086ed14f6194c31682790cf616945088a27062e102c01b89de827729f406fc0df0d15000e375800318be480426a8cb281bf18b409d8a6b01be0da4526827923c6284453d840b0d96277a06fca27215a2a0418b813b0c5a09e48f1840b13be0c8c508868d0f82221c06f413b8e6e22ac375846902760d5c1e38381065e09e4176833a827742b454089f9063204ec0ff89f90c5a09e444591e31422160453d840b13be06e452e85ff027f03fc772413ba15a2a0418c862d144e09e48f18a7b08161b6c23c89de824b0a2462941118b4a12e464340e787461504149408f851a0aea024c33b2826023a005cea300163a240b580dd1cf1002e0058e9d008a3a4c0218e7f066e0ccc0648ea7049e1c64466400b8092037473c80431cfe002c02283fb0bba049474981d305bd012602480e71cf1002e02f801500160a5409d800b01cf0a747514049852a0962005c0431cfe011c75584931d6612340228e9301ce01243d9800b0dea2f3a024c0471d563abc1c6804500860fec4448e7f09263acc74981d3024a012409f917d1d1215244878427086210ac485891704e22422073c0431cfe011c75584931d66123402f80630a8e1372064d00902b23e1c0b080c91dea0aa40528e5902c654b47b140c9a01203240ba8e588193402401581591f0e05840bb901b01ce3ccc01d8cf30672400c14e8111203e0704064817902be08da088c1591f0e0584679900301ce3ccc0bb901b201204441648fd50676034c12689cf048e527c0fa424d82b23e1c0b08cf32006039c79981772036402408882c91faa0cec0f19129048e05e40af901d1ec60c6cb2e4111853a038408882e10eea170c126417782b23e1c0b0814502ee40740c4917101a60fc4275890682ef05647c3814502c206240698e5902ca05dc14f8f6282e719cc003801b095505660b98f6302b24022181c58f08324de20b9c4eb02e5064e1d285690b2a0e0a040c08107ba10441c08192853f51fc77a428b882a022a073c161116a039c07780d3120d07d60af8f6283b7086c5c48b8b0bb1039e073938882c3076c7998161051505b61d7882a82c30a7c80e81611ec607d40b6829f860a12e42a2806c81df03bc93c41db83b60a7c18183058a82406a181c1db053e12e403641db8a8a14b42a581f5203a152480d83051dea076c1ae900f202e3d8c28b83b114720c0c1ef94de87630f2c1e887a11cb10d7680b83991ec6038c23d8c4883b7405c7b181db0607059472c41db892640447b180d3298a3a6406481db07960f3418141db8926) (ReplayFast.packedGroup 6 0xe54246806d027a0db4344823708f6170c82d82b10126133437587790fae10cc14c8a43014a474c682861518f50a66036813d08420efc82942378042412c1a380c11e82038c1c89059072a049c246806d012631241d887750ef21df43e587d7101e044c1ad843309960f2c2d483ff0842417482980db26dd008603680210a9201b401083a9027a0dd20acd52900d900860ac8e5f00da2ac482c9053073200820e7d5291ed5071e3a680238ee6024a010c0c11e8201b4a948f6b01c600a482c8127091a00ec82980c32712008c010801b01da32b411b86f101261de48be81cd017e071c15781ce82e715140adc16520b5056603681592a522fb43d0414980da04f40a440e78532412a036c0e720b23e4c0608f41007601b407494372b32409c0ad852d092215540b88abf01060f9c0a9904b107600bc1ca8213088603220adc06d01ce41647c984eb20b614c401b406d81ce3e4c7b58cb702b6416c036834911d2487c0b943499f26056c82d806d241200da073cf9301823d0401d814107d20434083947f012a416c14a8023003632dc25287030a82039ca19867309b641741cd904b0dea0d2405c802f176e409a1c8c4a501290dd61dc809483b3492486f90a126aa4d645f940c7991e3daa003c007191d030606380ef0181052628b8ade818f03045c18f091ed6059c64780d3113502fe81381d907563efa05cc0c7017e02e48298e5f26fe3a8a060cb830291016e87285148097049c249904b20ba0e44014803b018240241f9848900961f243e287d306ea10cc2c285870b6a0ffc7f383f100b50fce01d905d2096124c09380c1201212e41c8802907e61f4c40384cb2c5a16f43a680bf066e3e4a1f9c0c120120e440148375086616142c385a90b5a0ffc7f392f707e351e405b8ea281830e4401480c103be1d543a692f70f961f4c24485a906e90eae81381d303ba07847f3900920ba0eac011936287d3056c9ad8f6a87cb15244c643df98f217f21d1c3a30a92128c4c641bf851a06fa1a5c38f072a41341a5904a839f3efc0e78fe687a30ba429d81be87170d1c1c58358879b0f9ca5143c7875a154c4c643b1a90a1e2c1d843bf8aa2474a10ec0d304390ee663084dc8763124c1ba41978696103c1f294930b2a065c203824883e707cc029421d8a9e0e7a0d3c04703f618e463d821d0136069c00b411b88d2046c25b438d8aa201b21c1c2d509410d761ae84d309aa1c3400a941303e90e06856914f009d0d5e4f780e513d9017e04c805e84cb198c132427d89221552006c00d0ca20b5c0378356801b1944228800c84f70a4c340855504fa09ec0214243864e4aac13182430672076a1b9c10b0cfd098628d803681eb0984911400b801603d211bc00b046d000e005800281ab002c06a4049801601221b3c00b08d90d7600584e486af002c274431b801626c2183c00b0efd0b7e0058c9085af002c24542d380161272135c00b04d50ab60058c16853f002c21e42938016159a138c00b131509be00586fe84d3002c1b94267801624a212ac00b0bc101ae005806a83eb002c34141998016248a06fc00b123903760058918815b002c36a40918016113203cc00b122101ce005890480c7002ca4340618016024202fc00b11f9017600588f880a7002c8bf404d801611aa023c00b04d1011600588ee8087002c47640418016212a013c00b11c900660058026802f002c03c4015801602b2009cf531e4e14d47a7400b802a017c02e800b0312010c009801709f213ac28880dd013a106a00bc00b002e00da00ac00b006e230400a801797ee22cc02981991152005c45b8043008e1f5200ac0150332002c01b85031152005c45b805f00ba018403194a1129213ac18b83190706227200ac199001600dc2818017116e22a402184f901ee0ab2005c00b0a8200544608073008601344514015801615242a0819900860174009801900c6037c91e80dd09e60d9c5c789028017011402f805d002a004c030806302a6146428d84eb114252840fa88c1002e22dc0cc88a918ca21fc3a788cb11224aac4468043008e01042aa831b001608bc11980c9066a0a7a0fac04509d64f72022c05f00ba018403180450a365282022c04500e714644504045833222a400b88b7008e01140fa88b92cc6220c44087b910461e4445988a300e6435458285a50d4216820fac1991152005c45b88a300e653e44608c650702126a039c8a301ba06644548017116e010c02e8013013a227c283842300e6151416b41998a2e017c00a810704aa0522021c0170086066402e80630a461172021c19904de005c02e80470086018c2a3851d0d12144c22c419984e209bc0fa80150026066486381528333099c0cc42718332143c1374199802e09bc0cc8511002e0174031826f052622a445b805f00c209c4a50803718ca22043fb81f5217e224431a88a28527005c1378199002a004c0a990b884e3005c02e80630a36149c22e426f84de146c1378517052622340fa804500821c64138429383ea0114020824f04b609bc28d851704e3017c030805d00c6528445486dd04e2230430e841f06b909be1378271802e22da137c01700ba018c22e826f0a4e07d420f805f008a010403088c1294222741c0861d0c7e0c5c3428c9f131e2232137c25504b207d402f801524c2042212cc467154507d600b826f00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x8400292090046409c29683370192416400f84bb000e3a8c0608f4100123c240708cf30666397c820807b0462156c04940238012008400f9611005e416425d800520a60e640608f411e120384090802b00760b5405f81c6803f008482c802f000a414c1cc852d01823d040048f0901c2048401d801f091a124c260904d0046040414a804f0082409c38b803900523172020c02f00420014904852d00123c2402c81d48073008416a81d303ba1c5c7f3900904c6064a011c02120b203047a0801f09264134246800520a60e640048f09024200ac01d876f22fa008c813822503a607740f08fbf1fce402482e81910b2a15a41818215212e08e4124402381823d0401d80091e1200ac090802120b2001482983990ede45f400f8493209a12340179209066e03240ef81d10531007e010905901823d040048f0901c2007c0118768803f03047a080091e120484070802120b200bc296800520a60e640808295009e1bd421a84ca800b002412c802f0a5a001401c8041209a0e84010905901823d040048f0901c2048401d80db0402115c31583cb003e123425f924906fe545420b904b068a194403b8af106b2092400b87c502861dc4813810103ba47bc1069008803f00bc2968041209a080406d8039004241640608f4100123c2407081210076014400f8dfb204e07740f090090cee4172020c005005e14b4010905901823d040048f0901c2048401d838f092600e400f804b01b601048258a3b079616e409587cb052a202402786f50995012e00482588073107c010905900123c24b08847d08fe416c1f1805b0b8900160038ea3004241640608f4100123c241ff8039081a0014826401f80564bdc37a801e807300bc010803920b101061d3804a807312fc0284007805e0084003904d0082075427580c100123dac07c80391cbd012e0e680bf0286005a020c02120b203047a0852d001210549a8828b1cbe0e9c1d796110095001e003802e807300240ae8f08800f00840038041241100be0109059001203047a080610926413401c802f00820ce4103404180123c24a6285b1018d001e00482592a16152c1d080068073008482c80c11e82124c826848d07320e54020402f80123c240608f41024201840178ea3091a00840368039204e08947df905909264134015803b006e05842a581671652034cb2e82130c72084406488692222077457c9249099e3f9c1a79589060258b2036c0091546124401b4039804241640608f4100c2124c82680091e1204840158143006e05842a58b2920a6034c19981b720820cdc82e80c90cd2077c01c4061804241640608f4100123c24070805118920144010905901823d040048f0901c211f482d84cd02c2170a02cccf309d6031a028c02120b203047a080091e120384090805907320e541ce838f0696414c825905d209a096418d902700a204543bd87750f6a1dac03091ef122a13141714061a91a2cbc1f18b2880a303047a082c9032e3f9a020c0e720a500be010905901823d04249904d091a0024b0884bd005e076453f402f804241640048f0908fa058482d4021804200bc0048161154500be2a4802080530b2411b40218042002478480291ed6059c10e8c8e805300840a2800915be1b3a010c0091e123e4c0aa80eb1ed5007e015917d009e1dbca5f40079ed60024784800702cd002603681cf01823d04071806d0052414c0108009078e01b4014905301b6008409e80c11e824164a42904d0a960e84a8a840d0402115c31582d6801300240a49058801301b4014905301b600240cf905a80131dd40048ea3003e412c23d802f0052414c2a5806c805f1f2c014905302ca397ca51808107960e2c826401f8052414c1e68e5f02b600a482983a700da036c2a883e3082a115a004c0c11e82038c036802920a6036c09e807f005e014405b80bb1cbe4024030800920960e9c1f39459002e324c00f84a706c90026014905300da04f4030905d0ef61ed43ba80c11e8200247f3809f209a0e84020902705920b9204fc58707610026036802920a6036c09e80c11e8200ec5ad81e5074241341a383b1001216140c581c5048208e41558408805f01fc0608f41024e1de43b3877501c601b4014905301b604f401d9475044e03b4804806120ba04647df81eb002e0e9c1d0904b209a00bc1a383b1013e00242c28fe703160712076c0c11e82049c3b3806d0052414c06d813d0076230c7f3816d20ba0e740ef811928ee048c7df904b1336397a014c02100da05647b580ed016a036406680d301923a8c72f8029029241641cc829b07fe100482692492096044c3ba87612911044e01081591ed603b405a806d01b203240668ea301a6397c014814920b20e6414d83ff00e21004826837f004a03047a0806f01c6024c08994751186089c0e18fe6822701b407680d31cbe00840ac8f6b016a036406480cd1d4600a40a4905907320a6c1ff8401209a492482583cf00e20dfc1a287650f8e044c0b984bb006d0a6e0608f4101c64cd43b287772a1e52140ef81d1209a0a6682e8237a2063f9a0a4c06d01da01c401083e481db03b40cf806c81db03b472f905b02b205947b540ed82b201b405287a1271203b4582402180da54a47b5806d004205240b98e5e8043008482684af00da04f414d810c804303047a08f6b01c60084825839120b2) (ReplayFast.packedGroup 6 0x9e41a1801f11b20a4c0048227065e2254144813d061e474c304400980da024c2e585a5033243b485680770e3e00245458a1b13d22a4c311864900ce0edc2938a56801301dc049806d079616940cc90ad062e01ec03b800901260c5c149803700da14041e590ed0b4a47c418e894f033242b403f407780da024c1e585a5129e066487690ad13aa28c45038a29010a20b4410955d033a4f62036c0090526194c4a786e704f242b403b8a31143e18ac33f80db073e4ae403640938ca609e42fb8009052647c419982790d021c5c12993d10a52263203bc09303f2002414991f1063a194c0cc86e704f242b401b80771436282450986b70c56188433f80db073e4ae442d828313d901de0048293006e024c0fc91f1063a0664856828500ee29141b58a3c80ef0024149803703f247c418e86e70ca643b413c90ad23f618ac2fb867f23c61694b3480db073e0aa495c807714ce2a4c50181b9062604fa03bc3170a4a01da049c009052647c418e8653033243b4856803713ae27a44e989e10d6e1884142885b03ee0e5a047c46f06a102162d285cb17810026042865304f20d0c5b791730012022e06b8268810b09e4179834280ff01fc4ed8a5f1446299c0fc86b716cd01fe03f8a8b148a28c44f487a92cae1a3203fc6b900fe28f44f08a290c4a120203fc6b90c7a18844eb8481143d01ee50d8a09141a18f45094077850a0bf43df87bd0f721fdc0eb80770c6a29bc8c789dc80ef29848c789da80db253c014405b8d3a2aaa02cc71f16c1014619084ee80130bb400440358dde09fa019c071006500be2a6838c803f0cec000833c801f1c7465f400984f200d2003c12f018900060178009066e0cd4000807f003e013a000c05101b20024154833700020adc10986ce8003001c007800080a300bc004833501b206241548007001e4bec0288001800200ea028c335005e4664003800f066e0adc15d86a32396084c0d68a17096a2ed457f404b85ce281c19189d28077286c4f68315140d00be003800f0012036419b8335055200bc01d82630072012caee8050807700bc06c80090552001c0078337066a2254131805100762f7418c8b2680a340b4786829d13d900ee02d87f4805f0cd486680d900120aa490f90ad000e0cd4131843f07020164b2e804a803f0cd4930400f81b200241548337066a01dc00f8209005e003c1318ab4805f03bc036401f84c601dc00f800901b20cdc19a802f21ca42b40c4839f026e1eec0a682792b6201ec0288a0118a22ae2000d0ad0012487c000402f80ee0cdc19a902d000a01dc00f8337066a00bc01d829d13dd00be00f808500ee0cd4142808b005e06c4047402f805e03bc0af8f6c811f0a7412d815f21ee0c5c3df827916ae2e12045c077066e0cd401d408580ee0cdc19a89d5010a022c0028aa50077138c01d802e81170014856801f053a1eec0a68a0101fa2aa2042c077066e0cd4816407781b20cdc19a807704c60214002808b01de49e400d80f101560c2c7f08f651d3a0bec11989d481170cd419b807704c60214045407fa50a1b9c03f894281170b3479d4085956a43bc10491990103326c173407f84de1c4203bc263003e01dc14e800480ef0b141638337066a01dc44a82090fea2ad450292fb01de3cc203bc337066a01fc18f86fd23322744877807680ff0cdc19a89ef09c601de01d8c70803f007c00480d9116901866518ebe803f0cd400f8f0c80a3439485682c100ed007e75f83371945002619b8335030a098c004810d02c2014410490c7156a037c0778005003e05e403088d500fe3b9c1648ebc80ff0b1c1628eb880c327b402dc3191435007e19a833701b20614131800900a2082c0b090c704122ad406f80ef000a043400f89ed06322af45d680ff1e1639d41198ee8803f237c00f40518012098c19a800500b6014428d808880b7146c002800902c2016c03f8185021a098c19a806080ff1ccc39886070d362f3202dc16127ba0614004810d066e0cd40778c2b0a360204042805b0a96098c55a8b6909e61464002854902c2036403f804504f21c5c94781f30ba253a4b2e8b3716262a940bd8700810b098c55a8009066e07ac0d780d5005601fa040c005030a00240868337066a27b402d8213009501468568051087d002e93690cb2832002a03fc263066e0cd421f800e805f00bc7a3407ba05a41a437b906e80ef016c500406d86160a4493c40618112016202dcab70c5d01667b6815f1e1901460b095428097398c0ba8f0c808302246174009866e098c19a816100822e74025851b09c6053439880590012014202cca3721760ef4a6f813280a333ac01c906c80970cd40208b9d029a0584398854b0a920cdc01d826309c6061406c804b020e0a34028873505261c5c96281f3158a0fd44ed8a3713d6274c4f189e913ca1ae446f823e80a3250c39a404b808205840b3404182c20cdc0c2935b056e084c594403b9706023c93c403985ce32ec64d8317140d00be1648fec8057135c2ed87168053344c002400986720022011c1412a11007e7f588df1e8a0b248154009968a311406682a90a324814a6f4005800a001c05c8f92800f001405a80071d4602f405b80bb20a6397c804854b003e00248b8808480130024204401f8ce20fbc004c3dd0871001e19c80051cbe030c82984150a9645c40454005805e)) (q (ReplayFast.packedGroup 6 0x4ac27d803525d2061c18c89f28323140c0c5c317012500d65108031006e04ac52486b909f6282c0d9818b14b243b400486e713b2294c1228d03062a21d44f987b905da13d495f88150b4a07a48c7803514a1062e505812b14921ae451083170a7d062619586610091061e0959265132a293a018c12b141600c4436909f030e294c28d84df14b1061e018886d213e21cc52486b914161c6c0c38a2103660a1405585170526292c24884630dca30d20c3c3b514b2060e8b489d9064e121a018ca4914161ff451a818314a600c496e8a55036627641da8a5922d222043d2850908ea49944f98b59149d060e4988a4882ff21b484f88750fd21f845068a0b1412462c3258c0b21620f6c50a8a1906da457c509417b8cb201220b9cc03171a59ec5fe416d82d63e820b4c4eb0145017e31c925f00be00620b3c6872545030e95e811115dd012628d91990e921bbc3738393009202de25980c3016e068c0d9815517a602fa024c7490dce146c054851b0e921b9c8cc8001251645c4027804911fd030e0618a9682cb48b45af922a82bf30f42538bd113a90576176801e82b7035c1d6801482b3194c1b940878e1203d203cc08700f1045e043811682af021c2614155810e117a0a4c0870ab9050e04388528283021c51b413f810e22fa09ec087117504de0438b0e8267021c53a412b810e295a091c08713d104860438a1a8233021c54e4115810e299a089c087154104360438a308213021c5494107810e2a62082c08715c504060438a0281fb021c28a40f9810e2912078c087151503be0438b0a81db021c4ee89db13d627942c189e8814b04f405292e52c89022e159930701162d3205bc0b71429039e043959281cb265454640e38cae0954135867a81c3021ca7040df884a05fa06dc71d213e4a043ae40d985061a4a061c053142d01d60b48f9880a728b407e8a62807700ec05f8053143a29a463386af0c3a1c8c43988230f4a1fdc43a87b908ea28140a68289255627acb338a9511e229dc43d83832575014e2848a688077030c05f825f0076014c28481a880a718fc357861d0a12283419289db255627d418c9400807718fc12f80bf0d5e187492a91430076142418c89f5051226540c18a5e807702fc357803b00ea199c2db805301ca28a201dc25f0c7e450c43f874f1102208c30e80bf0d5e495401d85a500eb091c03a81a8807702fc30e8721094e0d5c01d93a9050e288c03ac4bd0b86145c03a40c7834a256434e93868187332405fc087153a02fc02780c3017e013c53f8087153a140c30e8a9f000a0c5c5179261132a0c7412f8b6d1511030e0028317130102fe05f8a010186146c54f897b153a4aac0e540c3945e02fc500897b153a030618b8004817f021c54e851b153e232c436909f0a32145c0ab404d803201341bd40b58b4a16dc2538a12813b190c12e402f805e0a82048c8db27420c945c6408986260012043d3df215a487c0274079917624ac456407780ee063c037827d1a1601bc13c8609051213ac187407784f2063c144806f0c120c3c340814d28fe0aeca5982bd11e2265456b406f851207fc187806f05d20f44a94889480df01dc037807923a602a203bc2eb112a04f466e406f80de0bbc44a813d031d01be176807700de095438b407781b6063a037c28900de42dc144806f0576051c15f81ed04cd01be0a0806f04ce0a249cd83d080df4e6c0c7406384aa1a02029ca170b6e284a00dc1430035010627d86b90e521b748a9802d10fe2b243a7816b268900e6439888124b100b63f987f7213e21cc92c401d816a1c5a00dc00100360104069965d15be01dc043801d04e2338200ec33300360104b2e8adf01a607f403b80870c72453c00e8b63000201bc031854900a60d840ca8c2b020a146c0d785fd038600e4016800507824a3a043c6390bdd01de00d804115be59740378090807300e4002404180362d8c367401d80360ce405f940e8037010419c804100de018c1998001003a006c3ce80c280370004199801b049e021c86580890009006e02080d3003601bc031800115da0bd42e89424803b010400d8cf3003a01dc2a28166803b021c19990cb00020074002824f011302242648aa4803b0ccc02080d3003609c418d806f00c633cc04e954d0bb6058430681af003a2e3a04ec06f05e9006e0438041018201bc679800100360ccc865809c818b093ca898250810f01bc8728086813b00144d3809c8187553410f409da51e31640af87fa8037034c1df8091013a006c084816681830104679800101821a04670807903da4f62060c04119e60a4c3db4087808233cc069914f010e2ebc04e404180de0bd405f80c5066600044d380051712432caa6804080df030c03781ed25160304043c001018a453c043809c818700140f3928b03da01bc199876300025974a4f8339229e07fc0fd80c681830bc40f383330002030c86580c128d20014063c0571549031685680c38ec60bd2060c333000207b40f383de817f000419981da817b3bcc774822f1ce902ee18c80048173082461540b78abe28aa05ac29304fa114c2288014815713dc4068031146d027e149851705e60bc404f8079296609f204fc2f300f209ea049c321050a1b7c27840858a3200da03fc6e718b501ee0c2818700020b4c34040778b260ad4911406d98fa155401b406785da) (q (ReplayFast.packedGroup 6 0x1c7426884d909ae04cc08a86dd08c6011400783270242043414280330202069cb39801a806700540078327003a1344099831d022a1b04086846300ea044c36e831301b221fc41a85190061006e07c814110f203c2007c01d09ae13642a4800f05be0402007c01d00ea048408981230c9a1344099811508c61b04007810902420a0400e84d102660454231807502261b7400a831d0e3a450c44088010af249340784015803a057408080150e1a007a00ac01d022a005414a931f19d90056042812105ee01d40898325027e04041408123040a007400d9291026612e40448047002a016c188941700c203fc08a401580ea044c17887070086005401b8033021d02261408075022604cc36f871d0062454c08a888108c6127c40085790932042441880f0808f09b4053813a803701d4089808502420074375836709aa134c0808115003e1c2c07a8ced064a048c023801b067d021600e8075022604340908321003e0bc4179870d010a0d742698307020e0114a098858810b02240428123003a007c38682d5021a0484142807502260c8436f964111021eb416781b101ce2fcc2954089803e0bb400e82f100362b3c0214085803a007c38682f305da043403a811302420c84045826303b6041c0ad8858803b01d4089801d01ae02140c1801c810b007403a811302420c840868165064a048c04286eb063a032c0848089036211a46554089a442081417982f10dd61a74354828f0e1e12dc1d288dd008e1e14062811c810b01d4089808902420bb40808281010a00dc09980cb021f042436d85590e3a213408a4085810a022206bc12106420432044c121025a007403a811306420c94044810c810b0074065810905da0bc4179810100360484099807502261c7413e829f0062127c08a401d8196042403a81130e3a021438b82ed02420404140801d01ae04ca00ec08502421c5c176810105020b5403a81130196042432286db003a043c16887ad20bd007604286eb0e1e1b1407894d3003a032c084807502261a243a083a10b4e311c0834085824200742ef81070bb603c430d85a500ea044c06581090db6156438e811b033a045435e80850ada51bc0808825027e4b04142875f0265046e08a808502020bb49de92b8811348840914085824200742ed80f10d7a177c08383a50196021437580890e12046a042c0ff05021694084807502261c7409984e712f20214018401d824201d408980cb0212191436d801d0e2e04b42d280890266458444187b910d637bc2c480310362039c1b68663025604040fd842f187a0f841fe412b803a0224099807502261c7414080cb0212035e06b916081131c5c2d294f500ea044c06581090c8a1b6c37592c10e821c4c0808115021e1b1414087b101e2048c8a18883104a20e43d480f90a2e0f241e98037006217e4083401d80ea044c06581090c8a1b6c16a82ed002a0404140801d0b4a1c1438492b10246022409588830f7216241b6811a825701d408980cb22c20422044c5a500ea044c06581090c8a04cc4b980750226191444187b910d637bc01881b104c900761768101050201d408980cb02121b6c38e80890d8a1c3c3758133003a041c8a280d79102070408a408985da040414082d500ea044c06581090c8a1b6c38e80f10d7e0224099801d020e45142d3888311021ee43d693010b12125c168401d802a0bcc065810900ea044c00e81f5006e113c22280f9006245843f585e4811303c4a6982ed02020a0400a82f305aa032c084807502261bac095810703ea035c0448135021904ae36d91450b4e22049e5874081130bb40448100819701d408992c50202032c38b82d50242045436f812b021a0c840c9846302660df4018864b228622043d2882882cb048403a8113063a0c940b28205024504ae37480cb0e1e1b14078811502421a7438b94d3258a04040ff926d061e0c74199922d221604ac00a819308c604cc28b84eb006e31f406b890283271ba4065870f0d8a03c42ab92c502020484140807502261b7c38b82d50d5a1c7456687ab110206c48a291eb020d04ae03a81130dbe1ba438e8377006204ac09981bd106904ae1bc84b681974b14080807502261c742d285cb0b92041c078861b0256048436f8281019645144418881104a15e40ff81150f52118c07c81330a2e18e4888803701be00c2065c12b024217442e9807502260c7419281230cba064c1798015008e4504065811d819a04720c9c12b03070c74096926c82574b14080810d0506172407886bf0b96041c30d85a500ea044c38e81210dbe0c848a288831102221441285790ea215ac08a846308e611dc09985170a4600dc95e803080eb064c8cc812103061ee403a81070256048c321810901ce1b8cb3395370b16046407885a5044601fa0cac36d21ae04520c9c12106520434142871f0a3600dc03a81070a4a088c09986e5022a055425d92bf1c362134080418384c201d40838183084a061e2938030830720640bd8537022a12ec292813282f714b4070412b8cc204ac876815482570cb4293804880eb0ed40048154806b0dc403a4031806200dc0958a49030600d452c8d0310da427c26f8a0a806b04ac0188037030629246818873006a0ca4024817b0c1e294488f823d2bb2149452541839492294c01a83b514b2282c0c3886d213e060a0c3c031006e) (ReplayFast.packedGroup 6 0x47f47f940138a36007c17986e719f2466400885250e92197c30180450af600dc0188a6f13ba283c536842505c255cca9b401180261b9c3a4865f00220dc40184011802e1b9c67c919911a600bc0098261007a14943a4865f0c0600d400890611fde08b411980c9019e3aaa008c0170dce33e48cc88d3005e004c130803d0a4a1d2432f860f2a2a520486f937902c6015c57d871700221a7400083090b4e047c5d1831f17dd00d621280430b4a169c03f8a1303722efa017c0170026098401e85250dce1d2432f8cf923e24664469802f097641a47fb81b904662e94759837129024212017c0170dce33e48cc88d3002600f43a4865f23e200d4017837118e500d600b86e719f246644698261007a14943a4865f0c1e47c4a8a948126f2058c02b87170d3a00045d58309023e0c7c5fe402f9fde06e450b40178a4a004c01e86e719f2466400f870b05e20bb40e4801700ae51a43a4865f187e46641c287490cbe10b401a8030802f149437387490cbe004c01e860d23e2146c12d9199003e051c16a838501ee13741d4808f142e2fe40058a2c80271494009919923e203dc5474013807e00f429286e70e92197c67c9199002e004c06488d300ae4c3c1a08709005e04e41168046805f1c2409c88d30609004e37392b904c214943a4865f0a3612c40008005003e1c240438139246a004c0c0816d0a6a05da00bc07f0e2e1b9c387803f2332098401e87490cbe33e48f882f305e2234c01780c900ae012c00b80cd01a2047c1168ff71fe614d47bf404b80e202c2017c14d0d3a183c8cc8001061228ac022802f18fa269c12c402f800a000432f802f00d212145f5402f80e200bc08f83b305f62664051403f84c200f429286e70e92197c3078cf923325454a40838726f2058c01287170d3a55ec02b80010612047c63e800514560bec0b4403d8a3600dc292803d01ee1b9c67c9199007e012c02185a50b4e01fc077856515d1012e09b856515d5010e21283890be621aa01fc6e719f200fc4ea8525007a1d2432f919915c2010c27a8aa6808f486c83040438dc21564082861d130a118c56d403f80ea00f437387490cbe33e4281803f084a276201fc03d0dce149407b87490cbe183430791f12332146c01f84eb061900fe847873b2a2a03cc4af403d8dce33e48f889e4806702040254023807a00fc46287ff1161008601b8a6909f6005200eca1f062e052200ac0750225001e055852d0cce09e414980c909223e8c04f80072071003628b8015001a007428c80310042008c28c80310a2e003400a801d0ffa21b484f80330a36302c53b40338ffa21cc41187f70a0a189c357871b0dae12f42318465163e0534640874b0a362812011c0230a3200c428b801d002a1abc0068a6d14be1414232851b1519008e00685190062145c00a801d004614143fe8c3707aa21d42d285a90fc229bc4638651083e18b433c40238a3200c428b800d002a0074010ca5b0d5e0f2c0a084650a3629a200ac00d003a146428b8015026601d4089803122a6220c3f483b7004203c403a81130e3a155c8a9887f0d62220441188010da6048408a84632bda4aec161884e804301d4089864b266e419c2e3841f08060db4a6a859f0d2e303ca684015826601d4089803122a622044008020801b00740068075022603e4315844b077a145caf58519026600c48a98881100200540789337004304546068108802b01d4089915311061ee440881090ca210e413a400d803a003400a85190062145c17f8a7702de29a4231827904ea338432885a513722a5200ac00d0a36291a006c519001a001413c83170632287c00a89f0801b00c432586d3089618ac28b85ef0e72220c3dc882506a6143401080230c961b4c39c888110461fdc00680330a12219a019ca6f117a29b2006c44b0c56003456881850b4a13fc03640238d5e296c52f8621102215ac5f88a60804318ac22585ef0a2e143403d827d00462a8a00ec00502320074517827906320054500401d862e046200dc31302010056316807700de04d4acb867f047659740b09588801f0074010827904a618b48f1803309aa003c5a68657214a038a007c00f003a006c0a080f9006e0054010807504f218b48f18253065e039c0ff8369026a17c40188781084203f47f8401b8066003c00a8021003601d400e811509aa09e431691e304a60a54b3083bd07a6048c197931f03fe092c070813501fe17c4a8980bd0136025c0314033804209e431691e30212003c01b801500ea04cc01980f92cc20f4c08b403380ea044c18e916111061fa42f2803107860da422a40218042003c083801b006e01d4089813300663192010c04302460074007802100360a5426a84d3022a0114064931f0626038407f8f21021a03f40ff863906c631ecaaa91292a2632a2021c01d0042006c00a832706260432019c8810fee18d408a401b801e040400d812300ce041c00a831d003a0084019872f006e12e403a811304e609dc1838133022a0384632926f110205ac3fb897900ca1af41a9927701e100ce00781010036048c033810705da053401b8015063a0074000814522e20e7c8e980cd01a6086c0d680f10c3600cc2d2857f0e2100ce03a811301be00c41d1841c8037003c00e82ed04c60d0c0a29171073e0ee40d380d3012a03f4594400f802a007425c80750226)))) (q (q (ReplayFast.packedGroup 6 0x21fc3a79265106617d44ca803700021b7c35c803910461f4439b8023007601e454489e1150a13b489890b3064a06e42d9803d0f05004e0028003006e288c00084fb0d721b7c4e48011144a004c51585230062192c39c887f0e9e49945148069094d004e000918b10fe1d3c932815f1451004600086df09f61ae4016872902d62b22001c0010176000a007c52313b9000e01b80010a0600dc000801313a200444f6916910fe1d3c93289fb0e6e095c00789f5002a19ac03889f1006201044fb8003009d004600d8010802b00044ae829713ee21b4291909f22de00c2009c0110002090c6894011806e00044f68011032227ba008c24313a200044f6916910fe1d3c9a289f4801f000435d86b913e9002e0fd801080030004007815480030bdc00a81210dbe00fc07c8001001e046400588811046045400c8101002604fa00cc2d9054a13b42d2809c8027048401f80f90002002c44187b9001e046402d809100de2654078954b0212018c023400b802a45a409182050111000600a863f02421b7c39c801302a2053c440882311061ee401f80f903fe090c31c8123064a009c88880010a2e04cc08a800b01e226545e2810116820462005c5170266045423181ff002a048436f871d25e22b3408c802f0201000601f80f90c7207fc00a863f02421b7c39c88830f72004c0a781510486009c888803106c622143a88881100220941de80370016000400c804d08de0d440ca8132800300dc31c81ff222200c400a8121029e0d8c36f871d004a02e4000805f0f3a04040ce81a5050203c42bc861b0d7e15bc08a80e108e64af2005c639104a0d4c029800b0032000492f879d020206740d280f10c3624b2029c3530c7220e4412835f01e2045430d86bd0ade06340ce825b2aa9009e09186390242005408485f12cce54dc4d2811901e2169412680c706be0062009c8810fee00fc07c83bd00ea04548ba80132716009c01b81ff0496565c865830f02020004148863518f604cc04c83ed0a460134029403f80aa01ac8ba812303fe565c01f810080d7015430f801502421b7c0a781510486048c192930911061ee404d81010512265403580f12a6e080c054409b824607fc02a803f82420a0400a83250dbe4c244418839007e220441187ad0f4a1ee43f0861f027a003c00281192cce11c4aa282d90d6a21bc1438109024e03c416785bf0b821a4431981b50f0e34340d08031054e0edc211817502f20f5a02ac055076e01c4018405580aa03c4311806100aa03c42ab80910192005409086df0e3a026c091864d064a4c240ff82212aaa220ca3481e30c0208ac1148e9280ab003c08c8091002a048436f805700e6026c0848123064a4c244ca888102021eb402a40ab8a4600c2054c1090dd20462008c3bb0061001e0038010801b003400840a78cce02da052c159002101de03b801081470294008409f8cce03b2037c06f00210026004801080cf019c008409d925e004204dc0b30021000e0018010812f33740084095831e0042048c2790021023e054801081171824008408988760042043c93f002102161518010810717dc0084081869a004203fc837002101f6056801080f70f4c0084073a0ce0042038c369002101b68fd801080d3171c00840658ca60042031c65100210186316801080b718ac00840578c4e0042029c6670cc9012e2248010808f19fc00840458cf60042021c6810021007600e92730a36013a01fc61f013900f60978b068023004453140358e361fcc3fb875d10e6059a00fc0390e36036c428886d02cd004601a81070022007c27d8a9b0316285a01ac107003e13ec516803510fe1d3c9328a87132a329c4ff403580222a6c083801f142e1b7c27d86b9005a28b40988739255630444ff85230c6a29c2008c187142e041c00f84fb0d720ffc0c489e5006a2a5c0088329145a0c5c122403587fe285c00f852d020e1bd42e1805306520124307911f13fe25f4143885d06321e8c40f402fa9d60bb40099529002f005c1a1401f803e1424083401f806e007c50b8107145a0c5c017851714e100be0838ae50431007e01b801f005e53ac0ae80010e5e54a4acb402f820e27fc18c80ff03fe17fc0b08f04803f00dc28d8107152e007c4ff8319254e21cc3d28475142d007e54d810725562f84098401d8652004200bc001003d004e0b0802680030014000801700fa32dc00e8013041e17fc00dcd130036043200ec001002e084c65b401384f2042c2148012802f0004075800105720cc4109808301d2054c1e294368027004c0aa80c1002600bc2848c8904b6005c4a98c250c3a0a5c131887513aa20e4321866d0b4a16dcaea40178026001401785091912053412d8035152e2e4c139826304ee050c223864d22d219ac441888110fe00743ca874f0c72312c93280170bea306c1078099046a15f48878805173650740d881f3181201cc156819b0206037201ac5091912096c31f8297229a21b484f826313aa45a405a8b94805f004c64481f1180600bc27b817304c60242017c61d00262ffc5c686d9029a000412d817104c6085c107809125e220bc9448bfa802f000416540138eae20ec0df8331173900468f885250022004c07b8a70802747c40098525002229c2009c6e719f2466400988d3002214943a4865f0a3600dc0188a6f13ba283c21281b900ae) (ReplayFast.packedGroup 5 0x26008801d0016003c04880731452002401b80010a06023c932817d10ee1d4493d808480230304000400f8a4a003c005801d006e000438d85270062062400880130c4a4a641db8b9710ea289453786b313b9004e018818900ca012418e80110122032400e8013144a22944538a6f14722774142805b010606e404685a526f259a474992b11fde028416d82dd06de44b2009c0010d5e019404884c1002628fc4eb84c70fb228f43dc805710c62c8c02240138982000435780650122016c04180a50b4a107c02583d900fa21943a8853d02fa025a008c009003a00045178a731522279c3ec882d215e0c5c346400f801601940048091006e000450a8a190d5e00442928a0f001e0f64018885d00da1d3c94c8a08802316942d4804500ae284a007c00100122864357806501222e5c5048c230105002e005800f003a00440098527014d004e008800f003a002c05f8037000218748cc832b002600c42818cc510ee1d446688a25141e07bc4ee40138a4e003a008c525001f000401d800b806e0004001871b001613d450e8a770dca003c519828514d2008435c8d030976118c01a887310924abc2418a8d189a2a52007c003001613d453b8037000253ac07d817b14d21ae4681924f1591002e001852514d2053417680370002340c43a883909f61ae42918031188204445814003806e000439b8003029a003c005861d002213ec681858310ea21b443b8839213e1d44430803b141e0bb406180aa8023003c0008317002211a4005800f0002283404980510296055a008c0370002003c00580110002064450740118a062522005c0370006003c008801505ee00040308013141a283c50986b909f61b74231862100164b4c17c801e802b0bdc0008a0d002a284c5d9852310da427c39b803102fe45bc03d8032802b0bdc009c001141a13ec35c8737094e021c04085a504be28640198caf2261002e0008a130d6e188434287150016274a008c00f006e0644000400f801e281c001814d006e000414492ab141a274c00880671432004c4788a152316191c4ca8a1280274aac4e9814d051200440338a190e6e0a540008a0f00320d5450940118e6e000401d858307d6283a007c003006e00040028013255605ec00789db22d221fc3a79265132a297a007c03702f6000c955873700021ae400a800f15ee027a007c01500064aac01b8001001e019c04a89dd02fa1ca2007c01500021ae401b817b00064aac36f8737096614ac01c8813005a004429b853907fe003c4118c1914e6229c33581ba803301bc048807f00ba02ba00ac001006e05ec00192ab05121b7c0a683eb11e2148c018864b17ce)) (q (ReplayFast.packedGroup 3 0x28144fa89ed04ae2c62007c2ed024a00ac00b81ab01a9002e00185170002000c003861d0e36002c5348a8d14ee287435c8c4b0aae118c439886d27f60164502802f1465002e0018001001200bc00580bb13e9002e0018001000e1874625886d213e002c6328a0e8017000400180070c3a312c436909f09bd002600280030002001c689831702ba281c0948a2280070004001801d001200a2001c0010006002405d8a04801300240058091000600dc000801114664aac03789eb00ce2a7c12f86af02f6003c439882300260b5437d85a50085004e0018009002228cc005889500de024403b808b0145003e000926501c9) (q (ReplayFast.packedGroup 1 0x1400792cd05da255c0048a69146629dc54a86b91896118c2ac887300b22872004c0050011003e0008029000b000c005800f0002001c12180050632) (ReplayFast.packedGroup 0 0x6146c0008003000a00ec006400580060004003861d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31684 : (runProg 6 (evenMask 217) (s31684,get4 s31684 0) p31684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h86 h91 h94 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s31684 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,Z7641,(R u1 Z12 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4949 u15 15) u79 79),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1984,(R Z5549 u106 106),Z1984,Z1984⟩,⟨(R u53 Z2736 53),Z6602,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3883,(R (R Z7822 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u57 Z1239 57),(R (R Z5040 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2154,Z5741,Z2154,Z2154⟩,⟨(R Z2910 u128 128),Z6927,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z464,Z4310,Z464,Z464⟩,⟨Z1471,Z5296,Z1471,Z1471⟩,⟨(R u14 Z2363 14),Z5862,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3078 u64 64),(R Z7131 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u14 Z773 14),Z4599,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1814,Z5411,Z1814,Z1814⟩,⟨Z2610,Z6278,Z2610,Z2610⟩,⟨Z3471,Z7428,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R Z7688 u94 94),(R u65 Z31 65)⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z4968 u15 15) u79 79),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2032,Z5583,Z2032,Z2032⟩,⟨(R u53 Z2758 53),(R (R Z6697 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z291,(R (R Z4080 u15 15) u79 79),Z291,Z291⟩,⟨Z1305,(R (R Z5056 u15 15) u79 79),Z1305,Z1305⟩,⟨(R u111 Z2216 111),(R Z5774 u106 106),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2937 121),(R Z6999 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4368 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1566,(R Z5322 u91 91),Z1566,Z1566⟩,⟨(R u111 Z2435 111),(R Z5990 u94 94),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3158,(R (R Z7169 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z887 u22 22),Z4678,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1851 68),(R Z5457 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2663,(R (R Z6346 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3563,(R (R Z7482 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3823,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1162,(R (R Z4998 u15 15) u79 79),Z1162,Z1162⟩,⟨Z2064,Z5678,Z2064,Z2064⟩,⟨(R u53 Z2809 53),Z6775,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4116 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1340 u94 94),(R Z5225 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2248,Z5797,Z2248,Z2248⟩,⟨(R u57 Z2956 57),Z7053,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4496,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5366,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u111 Z2481 111),Z6102,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨(R Z3237 u47 47),(R (R (R Z7256 u64 64) u94 94) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z944,Z4706,Z944,Z944⟩,⟨(R u117 Z1909 117),(R Z5489 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2684,Z6426,Z2684,Z2684⟩,⟨Z3596,Z7535,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,(R (R Z7781 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R (R Z5016 u15 15) u79 79) u106 106),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨(R u117 Z2847 117),Z6852,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4244,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1417 u32 32),Z5263,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2292 u106 106),Z5841,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3013 57),(R (R Z7094 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4556 u106 106),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1750,Z5387,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6182,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,Z7339,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4931 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,Z5523,Z1959,Z1959⟩,⟨Z2710,Z6514,Z2710,Z2710⟩,⟨Z3675,(R (R Z7587 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2005 111),Z5555,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2741 117),Z6638,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3914 u91 91),(R (R Z7832 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),(R (R Z5044 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2161,Z5746,Z2161,Z2161⟩,⟨(R u57 Z2917 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4324 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5300,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u14 Z2367 14),Z5867,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3093,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4608,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1818,Z5416,Z1818,Z1818⟩,⟨Z2634,Z6298,Z2634,Z2634⟩,⟨Z3495,Z7440,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3783,Z7699,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1130,(R (R Z4973 u15 15) u79 79),Z1130,Z1130⟩,⟨Z2044,Z5660,Z2044,Z2044⟩,⟨(R u117 Z2781 117),Z6732,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z323,(R (R Z4088 u15 15) u79 79),Z323,Z323⟩,⟨Z1316,(R Z5198 u106 106),Z1316,Z1316⟩,⟨(R u111 Z2226 111),(R Z5778 u106 106),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2944 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4386,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1583 96),Z5329,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 Z2444 111),Z6010,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R Z3182 u64 64),(R (R Z7214 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u86 Z903 86),Z4684,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1859 68),(R (R Z5466 u91 91) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2668,Z6370,Z2668,Z2668⟩,⟨Z3570,Z7501,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3829,(R Z7746 u94 94),(R u4 Z144 4)⟩,⟨Z1172,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1172,Z1172⟩,⟨Z2068,Z5689,Z2068,Z2068⟩,⟨(R u53 Z2819 53),Z6787,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4190,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1349,Z5232,Z1349,Z1349⟩,⟨Z2264,Z5802,Z2264,Z2264⟩,⟨(R u121 Z2977 121),Z7066,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z595,Z4506,Z595,Z595⟩,⟨(R u1 Z1668 1),Z5371,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u111 Z2487 111),Z6118,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7271 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z968 u91 91),Z4719,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5493 u91 91),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2694,(R (R Z6446 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3632,(R (R Z7560 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3866,(R (R Z7790 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u96 Z1213 96),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5705,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2878,(R (R Z6873 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4252,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1431 96),(R Z5271 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z5845,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R u121 Z3027 121),Z7103,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4567 u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1763 u106 106),Z5398,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2576,Z6206,Z2576,Z2576⟩,⟨Z3412,(R Z7358 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4935 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,Z5531,Z1965,Z1965⟩,⟨Z2716,(R Z6542 u94 94),Z2716,Z2716⟩,⟨Z3684,Z7599,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7672 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u86 Z1108 86),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2010,Z5567,Z2010,Z2010⟩,⟨(R u117 Z2747 117),Z6658,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4060 u15 15) u79 79),(R (R Z7842 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),(R (R Z5048 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2193,(R Z5755 u106 106),Z2193,Z2193⟩,⟨(R u57 Z2922 57),Z6967,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4346 u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1499 u125 125),Z5306,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2382 109),Z5954,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3100 u128 128),Z7150,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4620,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),(R Z5425 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2646,Z6314,Z2646,Z2646⟩,⟨Z3505,(R Z7449 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3789,Z7719,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1137,(R (R Z4977 u15 15) u79 79),Z1137,Z1137⟩,⟨Z2050,(R Z5666 u106 106),Z2050,Z2050⟩,⟨(R u117 Z2785 117),Z6742,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4103 u15 15) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1329,Z5207,Z1329,Z1329⟩,⟨(R u111 Z2233 111),(R Z5782 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z2948 57),Z7027,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4414,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1637 96),Z5352,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2467,Z6030,Z2467,Z2467⟩,⟨(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R Z7226 u64 64) u128 128),(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R (R Z3207 u94 94) u125 125) u128 128)⟩⟩,⟨⟨Z917,Z4691,Z917,Z917⟩,⟨(R u68 Z1864 68),(R Z5474 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2672,Z6394,Z2672,Z2672⟩,⟨Z3579,Z7513,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3837,(R Z7755 u94 94),(R u4 Z148 4)⟩,⟨Z1177,(R (R Z5007 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2073,Z5693,Z2073,Z2073⟩,⟨(R u117 Z2833 117),Z6800,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4206,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1364,(R Z5248 u106 106),Z1364,Z1364⟩,⟨Z2274,Z5809,Z2274,Z2274⟩,⟨Z2999,Z7078,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z645 109),Z4530,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1706,(R Z5378 u106 106),Z1706,Z1706⟩,⟨Z2495,Z6138,Z2495,Z2495⟩,⟨Z3337,Z7283,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4921 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1939,(R Z5498 u91 91),Z1939,Z1939⟩,⟨Z2700,Z6466,Z2700,Z2700⟩,⟨Z3641,Z7574,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3875,Z7799,(R u68 Z170 68)⟩,⟨Z1218,(R (R Z5025 u15 15) u79 79),Z1218,Z1218⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5711 u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2895,(R (R Z6883 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z427 65),Z4286,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1438 96),(R Z5276 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z5851,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R u121 Z3039 121),Z7113,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4574 u106 106),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1782,Z5403,Z1782,Z1782⟩,⟨Z2598,(R (R Z6230 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3420,(R (R Z7387 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4940 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1970,Z5538,Z1970,Z1970⟩,⟨(R u53 Z2722 53),(R Z6553 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3696,Z7619,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,Z7678,(R u65 Z27 65)⟩,⟨(R u86 Z1121 86),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u111 Z2020 111),Z5572,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2753,Z6682,Z2753,Z2753⟩⟩,⟨⟨(R u86 Z264 86),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1291,(R (R Z5052 u15 15) u79 79),Z1291,Z1291⟩,⟨(R Z2210 u47 47),(R Z5769 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2932 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4358 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u14 Z1519 14),Z5312,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z5970,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨(R Z3104 u128 128),Z7159,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4662,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),(R Z5430 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2659,Z6330,Z2659,Z2659⟩,⟨Z3546,(R (R Z7473 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3800,(R (R Z7729 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1156,(R (R Z4993 u15 15) u79 79),Z1156,Z1156⟩,⟨Z2057,(R Z5670 u106 106),Z2057,Z2057⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6764,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4112 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1336 u94 94),(R Z5218 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2242,(R Z5786 u106 106),Z2242,Z2242⟩,⟨(R u57 Z2952 57),Z7040,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4480,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5359,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6077,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7244,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z935,Z4698,Z935,Z935⟩,⟨(R u117 Z1900 117),(R Z5478 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2678,Z6414,Z2678,Z2678⟩,⟨Z3589,(R Z7522 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3854,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u4 Z157 4)⟩,⟨Z1181,(R (R Z5011 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2079,Z5697,Z2079,Z2079⟩,⟨(R u117 Z2843 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4230,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1398,Z5257,Z1398,Z1398⟩,⟨Z2287,Z5815,Z2287,Z2287⟩,⟨(R u57 Z3003 57),Z7087,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4538,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1734,Z5383,Z1734,Z1734⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6154,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3353,Z7301,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4926 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1949,(R Z5505 u91 91),Z1949,Z1949⟩,⟨Z2705,(R (R Z6490 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3649,Z7582,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3879,(R (R Z7811 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z5036 u15 15) u79 79),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2145,Z5723,Z2145,Z2145⟩,⟨(R Z2906 u128 128),(R (R Z6900 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z436,Z4302,Z436,Z436⟩,⟨Z1448,Z5284,Z1448,Z1448⟩,⟨Z2359,Z5858,Z2359,Z2359⟩,⟨(R Z3073 u64 64),Z7122,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4582 u106 106),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1799,Z5407,Z1799,Z1799⟩,⟨Z2606,(R Z6254 u94 94),Z2606,Z2606⟩,⟨Z3427,(R (R Z7394 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z4945 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,(R Z5544 u106 106),Z1974,Z1974⟩,⟨(R u53 Z2729 53),Z6578,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3712,(R (R Z7629 u64 64) u128 128),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3721,(R (R Z7642 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u117 Z1062 117),(R (R Z4950 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1998 u47 47),(R Z5550 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2737 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3884,Z7823,(R u65 Z206 65)⟩,⟨(R u57 Z1242 57),(R (R Z5041 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2157,Z5742,Z2157,Z2157⟩,⟨(R Z2911 u128 128),Z6934,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z469,Z4311,Z469,Z469⟩,⟨Z1472,Z5297,Z1472,Z1472⟩,⟨(R u14 Z2364 14),Z5864,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3086,(R Z7132 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4600,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1815,Z5412,Z1815,Z1815⟩,⟨Z2611,Z6286,Z2611,Z2611⟩,⟨Z3472,Z7429,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R Z7691 u94 94),(R u65 Z32 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R (R Z4969 u15 15) u79 79) u106 106),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2033,Z5584,Z2033,Z2033⟩,⟨(R u53 Z2759 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1310,(R Z5193 u91 91),Z1310,Z1310⟩,⟨(R u111 Z2220 111),(R Z5775 u106 106),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2938 121),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4374,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1568,(R Z5323 u91 91),Z1568,Z1568⟩,⟨(R u111 (R u109 Z2438 109) 111),Z5994,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨(R Z3179 u64 64),(R (R Z7172 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u86 Z895 86),Z4680,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1853 68),(R Z5458 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2665,Z6350,Z2665,Z2665⟩,⟨Z3564,(R (R Z7485 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3826,(R Z7742 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1163,(R (R Z4999 u15 15) u79 79),Z1163,Z1163⟩,⟨Z2065,Z5679,Z2065,Z2065⟩,⟨(R u53 Z2810 53),Z6777,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4118 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1344,Z5228,Z1344,Z1344⟩,⟨Z2254,Z5798,Z2254,Z2254⟩,⟨(R u121 Z2973 121),(R Z7058 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4498,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5367,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u111 Z2482 111),Z6106,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨(R u111 Z3254 111),Z7259,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R Z964 u91 91),Z4708,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5490 u91 91),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2689,Z6430,Z2689,Z2689⟩,⟨Z3599,(R (R Z7538 u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3862,(R (R Z7786 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u57 Z2086 57),Z5702,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2848 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4245,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1418,Z5266,Z1418,Z1418⟩,⟨Z2293,Z5842,Z2293,Z2293⟩,⟨(R u57 Z3014 57),Z7096,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4562 u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1760 u106 106),Z5388,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6186,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3382,(R (R Z7342 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4932 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,Z5525,Z1961,Z1961⟩,⟨Z2713,(R (R Z6529 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3677,(R Z7588 u94 94),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,Z7656,(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z4955 u15 15) u79 79) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2007,Z5557,Z2007,Z2007⟩,⟨(R u117 Z2742 117),Z6646,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4054 u15 15) u79 79),Z7833,(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),(R (R Z5045 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2162,Z5749,Z2162,Z2162⟩,⟨(R u57 Z2918 57),Z6957,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4328 u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5301,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u14 Z2368 14),Z5868,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3094,Z7141,Z3094,Z3094⟩⟩,⟨⟨Z811,Z4613,Z811,Z811⟩,⟨(R u4 Z1822 4),Z5417,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,Z6302,Z2635,Z2635⟩,⟨Z3498,(R (R Z7443 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3784,Z7701,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1132,(R (R Z4974 u15 15) u79 79),Z1132,Z1132⟩,⟨Z2045,Z5662,Z2045,Z2045⟩,⟨(R u117 Z2782 117),Z6733,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4096 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1317,Z5201,Z1317,Z1317⟩,⟨(R u111 Z2228 111),(R Z5779 u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7021 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z560 4),Z4398,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1588 96),Z5333,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6014,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3183,(R Z7217 u94 94),Z3183,Z3183⟩⟩,⟨⟨Z905,Z4686,Z905,Z905⟩,⟨(R u68 Z1860 68),(R (R Z5469 u91 91) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2669,Z6374,Z2669,Z2669⟩,⟨Z3574,(R Z7502 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3830,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u4 Z145 4)⟩,⟨Z1173,(R (R Z5003 u15 15) u79 79),Z1173,Z1173⟩,⟨Z2070,Z5690,Z2070,Z2070⟩,⟨(R u53 Z2820 53),Z6789,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4194 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1352,Z5233,Z1352,Z1352⟩,⟨Z2266,Z5804,Z2266,Z2266⟩,⟨(R u121 Z2979 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z599,Z4508,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5373 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2489 111),Z6122,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3317,Z7274,Z3317,Z3317⟩⟩,⟨⟨(R Z969 u91 91),Z4722,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,(R Z5494 u91 91),Z1924,Z1924⟩,⟨Z2697,Z6450,Z2697,Z2697⟩,⟨Z3633,(R (R Z7563 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3868,Z7792,(R u68 Z167 68)⟩,⟨Z1215,(R (R Z5022 u15 15) u79 79),Z1215,Z1215⟩,⟨(R u121 Z2123 121),Z5707,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2880 u64 64),Z6876,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4254 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1432 96),(R Z5272 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z5846,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R u121 Z3028 121),(R (R Z7106 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4568 u106 106),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R Z1764 u106 106),Z5399,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2581,Z6210,Z2581,Z2581⟩,⟨Z3413,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4936 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,(R Z5532 u106 106),Z1966,Z1966⟩,⟨Z2717,(R Z6546 u94 94),Z2717,Z2717⟩,⟨Z3686,Z7601,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,Z7673,(R u65 Z24 65)⟩,⟨(R u86 Z1114 86),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u111 Z2011 111),Z5568,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2748 117),Z6666,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z225,(R (R (R Z4061 u15 15) u79 79) u91 91),(R (R Z7845 u64 64) u128 128),Z225⟩,⟨(R Z1282 u91 91),(R (R Z5049 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R Z5756 u106 106),Z2198,Z2198⟩,⟨(R u57 Z2927 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4350 u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u14 Z1506 14),Z5308,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2388,Z5958,Z2388,Z2388⟩,⟨(R Z3101 u128 128),(R (R Z7151 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4650,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),(R Z5427 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2648,Z6318,Z2648,Z2648⟩,⟨Z3539,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3792,(R (R Z7722 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1146,(R (R Z4978 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2052,(R Z5667 u106 106),Z2052,Z2052⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6744,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4104 u15 15) u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1330,(R (R Z5212 u91 91) u106 106),Z1330,Z1330⟩,⟨(R u111 Z2234 111),(R Z5783 u106 106),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z2949 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4418,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1638 96),Z5354,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2469,Z6042,Z2469,Z2469⟩,⟨(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R Z7237 u64 64) u128 128),(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩⟩,⟨⟨Z926,Z4692,Z926,Z926⟩,⟨Z1865,(R Z5475 u91 91),Z1865,Z1865⟩,⟨Z2674,Z6402,Z2674,Z2674⟩,⟨Z3585,Z7516,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3839,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u4 Z152 4)⟩,⟨Z1178,(R (R Z5008 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2076,Z5694,Z2076,Z2076⟩,⟨(R u117 Z2834 117),Z6809,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4210,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1367,Z5251,Z1367,Z1367⟩,⟨Z2276,Z5810,Z2276,Z2276⟩,⟨(R u57 Z3000 57),(R (R Z7081 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4531,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1712,(R Z5379 u106 106),Z1712,Z1712⟩,⟨Z2498,Z6142,Z2498,Z2498⟩,⟨Z3341,(R (R Z7286 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4922 u15 15) u79 79) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1942,(R Z5500 u91 91),Z1942,Z1942⟩,⟨Z2701,Z6470,Z2701,Z2701⟩,⟨Z3642,Z7576,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3876,Z7804,(R u68 Z171 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z5026 u15 15) u79 79),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2138,(R Z5713 u106 106),Z2138,Z2138⟩,⟨Z2897,Z6896,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z428 65),Z4290,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1439 96),Z5278,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z5852,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R Z3050 u91 91),Z7114,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4578 u106 106),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1787,Z5404,Z1787,Z1787⟩,⟨Z2599,Z6234,Z2599,Z2599⟩,⟨Z3422,Z7390,Z3422,Z3422⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z4941 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1971,Z5540,Z1971,Z1971⟩,⟨(R u53 Z2724 53),(R Z6554 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3707,(R (R Z7622 u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R (R Z7681 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R (R Z4964 u15 15) u79 79) u91 91),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u111 Z2021 111),Z5573,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2754 53),(R (R Z6685 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z4066 u15 15) u79 79),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1299,(R (R Z5053 u15 15) u79 79),Z1299,Z1299⟩,⟨(R Z2212 u47 47),(R Z5770 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2933 121),Z6988,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4362 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R Z1522 u22 22) u32 32),(R Z5313 u91 91),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z5974,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7162 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z859,Z4670,Z859,Z859⟩,⟨(R u4 Z1837 4),(R Z5447 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2660,Z6334,Z2660,Z2660⟩,⟨Z3547,Z7475,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3801,(R Z7736 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R (R Z4995 u15 15) u79 79),Z1158,Z1158⟩,⟨Z2059,(R Z5671 u106 106),Z2059,Z2059⟩,⟨Z2806,(R Z6769 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4113 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1337 u94 94),(R Z5219 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2243,(R Z5787 u106 106),Z2243,Z2243⟩,⟨(R u57 Z2953 57),Z7042,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4490,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5361,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6078,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R Z3233 u64 64),(R (R Z7247 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z938,Z4700,Z938,Z938⟩,⟨(R u117 Z1903 117),(R Z5479 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2680,Z6418,Z2680,Z2680⟩,⟨Z3591,(R Z7525 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3858,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u4 Z158 4)⟩,⟨Z1182,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1182,Z1182⟩,⟨Z2080,Z5698,Z2080,Z2080⟩,⟨(R u117 Z2844 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4234,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1403,(R Z5258 u106 106),Z1403,Z1403⟩,⟨(R Z2289 u106 106),Z5816,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3010 57),Z7089,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z656 14),Z4546,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1736,Z5384,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6162,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3355,Z7303,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1950,(R Z5507 u91 91),Z1950,Z1950⟩,⟨Z2706,(R Z6494 u94 94),Z2706,Z2706⟩,⟨Z3651,Z7583,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3880,(R (R Z7814 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u96 Z1226 96),(R (R Z5037 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2147,Z5724,Z2147,Z2147⟩,⟨(R Z2907 u128 128),Z6904,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z440,Z4303,Z440,Z440⟩,⟨Z1450,Z5292,Z1450,Z1450⟩,⟨Z2360,Z5859,Z2360,Z2360⟩,⟨(R Z3074 u64 64),(R (R Z7127 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4586 u106 106),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1805,Z5408,Z1805,Z1805⟩,⟨Z2607,Z6266,Z2607,Z2607⟩,⟨Z3428,(R (R Z7397 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4946 u15 15) u79 79),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1975,(R Z5545 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2731 53),Z6581,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3713,(R (R Z7632 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3722,(R Z7647 u94 94),(R u1 Z14 1)⟩,⟨(R u117 Z1064 117),(R (R Z4951 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2000,Z5552,Z2000,Z2000⟩,⟨(R u117 Z2738 117),Z6630,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3885,(R (R Z7826 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u57 Z1248 57),(R (R Z5042 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2158,Z5744,Z2158,Z2158⟩,⟨(R u57 Z2914 57),Z6940,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4314 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1473,Z5298,Z1473,Z1473⟩,⟨Z2365,Z5865,Z2365,Z2365⟩,⟨Z3087,(R Z7133 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u96 Z803 96),Z4602,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1816,Z5413,Z1816,Z1816⟩,⟨Z2613,(R (R Z6290 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3488,Z7430,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R Z7693 u94 94),(R u65 Z33 65)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z4970 u15 15) u79 79),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2038,Z5585,Z2038,Z2038⟩,⟨(R u53 Z2761 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4085 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1311,Z5194,Z1311,Z1311⟩,⟨(R u111 Z2221 111),(R Z5776 u106 106),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2942 121),Z7005,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4378,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1571,(R Z5324 u91 91),Z1571,Z1571⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6002,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨(R Z3180 u64 64),Z7198,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u86 Z897 86),Z4682,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1854 68),(R Z5460 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,Z6358,Z2666,Z2666⟩,⟨Z3566,(R (R Z7488 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3827,(R Z7743 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,(R (R Z5000 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2066,Z5687,Z2066,Z2066⟩,⟨(R u53 Z2817 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4119 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1346,Z5229,Z1346,Z1346⟩,⟨Z2256,Z5800,Z2256,Z2256⟩,⟨(R u121 Z2974 121),Z7062,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4504,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1659,Z5368,Z1659,Z1659⟩,⟨(R u111 Z2484 111),Z6110,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨(R u111 Z3256 111),Z7261,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z966,Z4714,Z966,Z966⟩,⟨(R u117 Z1913 117),(R Z5491 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2690,Z6434,Z2690,Z2690⟩,⟨Z3613,Z7540,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3863,Z7787,(R u68 Z164 68)⟩,⟨(R u86 Z1211 86),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u57 Z2091 57),Z5703,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2857,Z6861,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z402 1),Z4246,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1419 u32 32),Z5267,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2294 u106 106),Z5843,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3015 57),(R Z7097 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4564 u106 106),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1761,Z5389,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6190,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,(R (R Z7352 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4933 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z5528,Z1962,Z1962⟩,⟨Z2714,(R (R Z6530 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3680,(R Z7593 u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R (R Z7659 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u86 Z1103 86),(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u111 Z2008 111),Z5558,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2744 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4056 u15 15) u79 79),(R (R Z7836 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),(R (R Z5046 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z5751,Z2189,Z2189⟩,⟨(R u57 Z2920 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4330 u91 91) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5302,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u109 Z2376 109),Z5869,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3098,(R (R Z7144 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u1 Z814 1),Z4618,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),(R (R Z5421 u91 91) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,Z6306,Z2639,Z2639⟩,⟨Z3501,(R Z7447 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3786,(R (R Z7704 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1134,(R (R Z4975 u15 15) u79 79),Z1134,Z1134⟩,⟨Z2046,(R Z5663 u106 106),Z2046,Z2046⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6734,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4097 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1322,Z5204,Z1322,Z1322⟩,⟨Z2230,(R Z5780 u106 106),Z2230,Z2230⟩,⟨Z2946,Z7023,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z561 4),Z4406,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1594,Z5336,Z1594,Z1594⟩,⟨Z2454,Z6022,Z2454,Z2454⟩,⟨(R (R Z3205 u125 125) u128 128),Z7221,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u86 Z908 86),Z4688,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1862 68),(R (R Z5471 u91 91) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2670,Z6378,Z2670,Z2670⟩,⟨Z3575,Z7508,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3833,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u4 Z146 4)⟩,⟨Z1175,(R (R Z5005 u15 15) u79 79),Z1175,Z1175⟩,⟨Z2071,Z5691,Z2071,Z2071⟩,⟨(R u53 Z2821 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4196 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1358,Z5234,Z1358,Z1358⟩,⟨Z2267,Z5805,Z2267,Z2267⟩,⟨(R u121 Z2981 121),(R Z7072 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z607 14),Z4510,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u65 Z1692 65),(R Z5375 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,Z6126,Z2491,Z2491⟩,⟨Z3319,Z7279,Z3319,Z3319⟩⟩,⟨⟨Z970,Z4726,Z970,Z970⟩,⟨Z1935,(R Z5495 u91 91),Z1935,Z1935⟩,⟨Z2698,(R Z6454 u94 94),Z2698,Z2698⟩,⟨Z3635,(R (R Z7566 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3873,(R (R Z7793 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u96 Z1216 96),(R (R Z5023 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2125 121),(R Z5708 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2881 u64 64),(R (R Z6877 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4258,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1433 96),(R Z5273 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 Z2328 109),Z5848,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u121 Z3036 121),Z7107,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4570 u106 106),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1765,Z5401,Z1765,Z1765⟩,⟨Z2582,Z6218,Z2582,Z2582⟩,⟨Z3415,(R (R Z7369 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,Z5535,Z1968,Z1968⟩,⟨Z2718,(R Z6549 u94 94),Z2718,Z2718⟩,⟨Z3689,(R (R Z7604 u64 64) u128 128),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,Z7674,(R u65 Z25 65)⟩,⟨(R u86 Z1115 86),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u111 Z2012 111),Z5570,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2751 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z243 14),(R (R (R Z4062 u15 15) u79 79) u91 91),(R (R Z7851 u64 64) u128 128),(R u14 Z243 14)⟩,⟨Z1288,(R (R Z5050 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2199,(R Z5758 u106 106),Z2199,Z2199⟩,⟨(R u57 Z2929 57),Z6976,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z517,(R Z4354 u91 91),Z517,Z517⟩,⟨Z1507,Z5309,Z1507,Z1507⟩,⟨(R (R Z2400 u78 78) u106 106),Z5962,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3102,Z7154,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z845 65),Z4652,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),(R Z5428 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,Z6322,Z2649,Z2649⟩,⟨Z3540,(R (R Z7460 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3793,Z7723,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1151,(R (R Z4991 u15 15) u79 79),Z1151,Z1151⟩,⟨Z2053,(R Z5668 u106 106),Z2053,Z2053⟩,⟨(R u117 Z2787 117),Z6746,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,(R (R Z4106 u15 15) u79 79),Z334,Z334⟩,⟨Z1334,(R Z5215 u91 91),Z1334,Z1334⟩,⟨Z2235,(R Z5784 u106 106),Z2235,Z2235⟩,⟨(R u57 Z2950 57),(R (R Z7033 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4472,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1640 96),Z5356,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2472,Z6054,Z2472,Z2472⟩,⟨(R (R Z3209 u94 94) u125 125),(R Z7238 u94 94),(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨Z928,Z4694,Z928,Z928⟩,⟨Z1871,(R Z5476 u91 91),Z1871,Z1871⟩,⟨Z2675,Z6406,Z2675,Z2675⟩,⟨Z3586,Z7518,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3840,(R Z7759 u94 94),(R u4 Z153 4)⟩,⟨Z1179,(R (R Z5009 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2077,Z5695,Z2077,Z2077⟩,⟨(R u117 Z2835 117),Z6813,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4214 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1394,Z5252,Z1394,Z1394⟩,⟨Z2278,Z5812,Z2278,Z2278⟩,⟨(R u57 Z3001 57),Z7083,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4532,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1726,(R Z5380 u106 106),Z1726,Z1726⟩,⟨(R Z2506 u128 128),Z6146,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3351,(R (R Z7289 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4923 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1945,(R Z5502 u91 91),Z1945,Z1945⟩,⟨Z2703,Z6474,Z2703,Z2703⟩,⟨Z3644,(R (R Z7577 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3877,(R (R Z7807 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u86 Z1221 86),(R (R Z5027 u15 15) u79 79),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2140,(R Z5715 u106 106),Z2140,Z2140⟩,⟨Z2901,Z6897,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z430 65),Z4291,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1444 u91 91),Z5279,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5855,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3052,(R (R Z7117 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z669 14),(R Z4579 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1789,Z5405,Z1789,Z1789⟩,⟨Z2601,Z6246,Z2601,Z2601⟩,⟨Z3424,(R (R Z7391 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1972,Z5541,Z1972,Z1972⟩,⟨(R u53 Z2725 53),(R Z6562 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3708,Z7623,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,(R (R Z7684 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R (R Z4965 u15 15) u79 79) u91 91),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2026,Z5576,Z2026,Z2026⟩,⟨(R u53 Z2755 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4068 u15 15) u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1300,(R (R Z5054 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2213,(R Z5772 u106 106),Z2213,Z2213⟩,⟨(R u121 Z2934 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4366 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1553,(R (R Z5317 u91 91) u106 106),Z1553,Z1553⟩,⟨(R u111 Z2432 111),Z5978,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7166 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z864,Z4674,Z864,Z864⟩,⟨(R u4 Z1838 4),(R Z5452 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2661,Z6342,Z2661,Z2661⟩,⟨Z3548,(R (R Z7478 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3803,(R Z7737 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,(R (R Z4996 u15 15) u79 79),Z1160,Z1160⟩,⟨Z2061,Z5673,Z2061,Z2061⟩,⟨(R u53 Z2807 53),Z6773,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4114 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1338,(R Z5220 u91 91),Z1338,Z1338⟩,⟨Z2245,(R Z5788 u106 106),Z2245,Z2245⟩,⟨(R u57 Z2954 57),Z7044,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4492,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5362,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6094,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7248 u94 94),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z940,Z4702,Z940,Z940⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5480 u91 91),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2681,Z6422,Z2681,Z2681⟩,⟨Z3593,(R Z7527 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3859,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u68 Z160 68)⟩,⟨Z1192,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1192,Z1192⟩,⟨Z2081,Z5699,Z2081,Z2081⟩,⟨(R u117 Z2845 117),(R Z6844 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4238,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1404,Z5261,Z1404,Z1404⟩,⟨(R Z2290 u106 106),Z5838,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3011 57),Z7091,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4550,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1738,Z5385,Z1738,Z1738⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6166 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3357,(R (R Z7306 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4928 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,(R Z5508 u91 91),Z1954,Z1954⟩,⟨Z2707,Z6498,Z2707,Z2707⟩,⟨Z3671,Z7584,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3881,(R (R Z7817 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u96 Z1228 96),(R (R Z5038 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2149,Z5735,Z2149,Z2149⟩,⟨Z2908,Z6910,Z2908,Z2908⟩⟩,⟨⟨(R u14 Z447 14),Z4306,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1469,Z5294,Z1469,Z1469⟩,⟨(R u14 Z2361 14),Z5860,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3075 u64 64),(R Z7128 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z758,Z4593,Z758,Z758⟩,⟨Z1808,Z5409,Z1808,Z1808⟩,⟨Z2608,Z6270,Z2608,Z2608⟩,⟨Z3430,Z7419,Z3430,Z3430⟩⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4947 u15 15) u79 79),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1976,(R Z5547 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2732 53),(R (R Z6597 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3716,(R Z7633 u94 94),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R Z7648 u94 94),(R u1 Z15 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2004,Z5553,Z2004,Z2004⟩,⟨(R u117 Z2740 117),Z6634,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3886,(R (R Z7829 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u57 Z1250 57),(R (R Z5043 u15 15) u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2159,Z5745,Z2159,Z2159⟩,⟨(R u57 Z2916 57),Z6942,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4322 u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1487,Z5299,Z1487,Z1487⟩,⟨(R u14 Z2366 14),Z5866,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3088,(R Z7135 u94 94),Z3088,Z3088⟩⟩,⟨⟨(R u96 Z804 96),Z4604,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1817,Z5414,Z1817,Z1817⟩,⟨Z2623,Z6294,Z2623,Z2623⟩,⟨Z3489,(R (R Z7433 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u65 Z34 65)⟩,⟨Z1129,(R (R Z4972 u15 15) u79 79),Z1129,Z1129⟩,⟨Z2039,Z5586,Z2039,Z2039⟩,⟨(R u117 Z2780 117),Z6726,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z317,(R (R Z4087 u15 15) u79 79),Z317,Z317⟩,⟨Z1312,Z5197,Z1312,Z1312⟩,⟨Z2224,(R Z5777 u106 106),Z2224,Z2224⟩,⟨(R u121 Z2943 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4382 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1581 96),(R Z5326 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6006,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨(R Z3181 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u86 Z901 86),Z4683,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1857 68),(R Z5463 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2667,(R Z6362 u94 94),Z2667,Z2667⟩,⟨Z3568,Z7495,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3828,(R Z7744 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1166,(R (R Z5001 u15 15) u79 79),Z1166,Z1166⟩,⟨Z2067,Z5688,Z2067,Z2067⟩,⟨(R u53 Z2818 53),(R Z6783 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4120 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1347,Z5231,Z1347,Z1347⟩,⟨Z2258,Z5801,Z2258,Z2258⟩,⟨(R u121 Z2976 121),Z7064,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4505,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1663 1),Z5369,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2485 111),Z6114,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨(R u111 Z3257 111),(R (R Z7264 u64 64) u128 128),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z967 u91 91),Z4718,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5492 u91 91),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2693,Z6442,Z2693,Z2693⟩,⟨Z3620,Z7544,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3864,Z7789,(R u68 Z165 68)⟩,⟨(R u86 Z1212 86),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u57 Z2093 57),Z5704,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2859,(R (R Z6868 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z415 65),Z4250,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1420 u32 32),(R Z5270 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 (R u109 Z2322 109) 111),Z5844,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R u121 Z3026 121),Z7098,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4566 u106 106),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R Z1762 u106 106),Z5397,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,(R Z6194 u94 94),Z2560,Z2560⟩,⟨Z3386,(R Z7353 u94 94),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4934 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,Z5530,Z1963,Z1963⟩,⟨Z2715,(R Z6534 u94 94),Z2715,Z2715⟩,⟨Z3683,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,(R (R Z7666 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u86 Z1105 86),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2009,Z5566,Z2009,Z2009⟩,⟨(R u117 Z2745 117),Z6654,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4058 u15 15) u79 79),(R (R Z7839 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R (R Z5047 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,Z5752,Z2191,Z2191⟩,⟨(R u57 Z2921 57),Z6965,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z493,(R Z4344 u91 91),Z493,Z493⟩,⟨(R (R Z1498 u94 94) u125 125),Z5305,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2377 109),Z5871,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R Z3099 u128 128),Z7146,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),Z4619,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1827 4),(R Z5424 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2645,(R Z6310 u94 94),Z2645,Z2645⟩,⟨Z3503,(R Z7448 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3787,(R (R Z7711 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,(R (R Z4976 u15 15) u79 79),Z1135,Z1135⟩,⟨Z2047,(R Z5665 u106 106),Z2047,Z2047⟩,⟨(R u117 Z2784 117),(R Z6738 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z330,(R (R Z4100 u15 15) u79 79),Z330,Z330⟩,⟨Z1328,Z5206,Z1328,Z1328⟩,⟨(R u111 Z2232 111),(R Z5781 u106 106),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z2947 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4410,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5339,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2465,(R (R Z6026 u64 64) u128 128),Z2465,Z2465⟩,⟨(R (R (R Z3206 u94 94) u125 125) u128 128),Z7223,(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R (R Z3206 u94 94) u125 125) u128 128)⟩⟩,⟨⟨Z914,Z4690,Z914,Z914⟩,⟨(R u68 Z1863 68),(R (R Z5472 u91 91) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2671,Z6382,Z2671,Z2671⟩,⟨Z3577,(R (R Z7511 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3835,(R Z7754 u94 94),(R u4 Z147 4)⟩,⟨Z1176,(R (R Z5006 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2072,Z5692,Z2072,Z2072⟩,⟨(R u53 Z2822 53),(R Z6796 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4198,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1363,Z5247,Z1363,Z1363⟩,⟨Z2268,Z5806,Z2268,Z2268⟩,⟨(R Z2998 u106 106),Z7076,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u109 Z644 109),Z4526,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1698 65),(R Z5376 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,(R Z6130 u94 94),Z2493,Z2493⟩,⟨Z3331,(R (R Z7282 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z973 4),Z4730,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,(R Z5496 u91 91),Z1937,Z1937⟩,⟨Z2699,Z6462,Z2699,Z2699⟩,⟨Z3637,Z7567,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3874,(R (R Z7796 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u96 Z1217 96),(R (R Z5024 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5710 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2883 u64 64),(R (R Z6880 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4274 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1436,(R Z5275 u106 106),Z1436,Z1436⟩,⟨(R u109 Z2330 109),Z5849,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u121 Z3037 121),(R Z7108 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4572 u106 106),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1771,Z5402,Z1771,Z1771⟩,⟨Z2585,Z6226,Z2585,Z2585⟩,⟨Z3417,Z7384,Z3417,Z3417⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4938 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1969,Z5536,Z1969,Z1969⟩,⟨(R u53 Z2721 53),(R Z6550 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3691,(R (R Z7617 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R (R Z7677 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u86 Z1118 86),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u111 Z2014 111),Z5571,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6674,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z251 u22 22),(R (R (R Z4063 u15 15) u79 79) u91 91),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1290,(R (R Z5051 u15 15) u79 79),Z1290,Z1290⟩,⟨Z2204,(R Z5768 u106 106),Z2204,Z2204⟩,⟨(R u121 Z2930 121),Z6978,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4356 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u14 Z1510 14),Z5311,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z5966,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨(R Z3103 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4656,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),(R Z5429 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,Z6326,Z2658,Z2658⟩,⟨Z3545,(R (R Z7467 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3795,(R (R Z7726 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1155,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1155,Z1155⟩,⟨Z2056,(R Z5669 u106 106),Z2056,Z2056⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6747 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4108 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1335 u94 94),(R Z5216 u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2239,(R Z5785 u106 106),Z2239,Z2239⟩,⟨(R u57 Z2951 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4474 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1649 96),Z5358,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6062 u94 94),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3211,Z7242,Z3211,Z3211⟩⟩,⟨⟨Z932,Z4696,Z932,Z932⟩,⟨(R u53 Z1874 53),(R Z5477 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2677,(R Z6410 u94 94),Z2677,Z2677⟩,⟨Z3587,(R (R Z7521 u64 64) u128 128),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3841,(R Z7761 u94 94),(R u4 Z154 4)⟩,⟨Z1180,(R (R Z5010 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2078,Z5696,Z2078,Z2078⟩,⟨(R u117 Z2836 117),Z6824,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4216 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1396,Z5256,Z1396,Z1396⟩,⟨Z2285,Z5813,Z2285,Z2285⟩,⟨(R u57 Z3002 57),Z7086,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4534,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1729,(R Z5381 u106 106),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6150,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3352,(R Z7297 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4925 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1948,(R Z5504 u91 91),Z1948,Z1948⟩,⟨Z2704,Z6486,Z2704,Z2704⟩,⟨Z3647,(R Z7578 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3878,Z7808,(R u68 Z173 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z5028 u15 15) u79 79),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2141,Z5718,Z2141,Z2141⟩,⟨Z2904,Z6899,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z431 65),Z4298,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z5283,Z1447,Z1447⟩,⟨Z2348,Z5856,Z2348,Z2348⟩,⟨Z3072,Z7119,Z3072,Z3072⟩⟩,⟨⟨(R u14 Z670 14),(R Z4580 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1797,Z5406,Z1797,Z1797⟩,⟨Z2602,Z6250,Z2602,Z2602⟩,⟨Z3425,Z7393,Z3425,Z3425⟩⟩,⟨⟨Z1023,(R (R Z4943 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1973,(R Z5542 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2726 53),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3710,(R (R Z7626 u64 64) u128 128),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3775,(R (R Z7687 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u86 Z1125 86),(R (R Z4967 u15 15) u79 79),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2030,Z5582,Z2030,Z2030⟩,⟨(R u53 Z2756 53),Z6694,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z281,(R (R Z4076 u15 15) u79 79),Z281,Z281⟩,⟨Z1302,(R (R Z5055 u15 15) u79 79),Z1302,Z1302⟩,⟨(R Z2215 u47 47),(R Z5773 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2936 121),(R Z6997 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z546,(R Z4367 u91 91),Z546,Z546⟩,⟨Z1564,(R Z5320 u91 91),Z1564,Z1564⟩,⟨(R u111 Z2433 111),Z5986,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7168,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z885 u22 22),Z4676,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1848 68),(R Z5453 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2662,(R (R Z6345 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3550,Z7481,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3806,(R Z7739 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,(R (R Z4997 u15 15) u79 79),Z1161,Z1161⟩,⟨Z2062,Z5675,Z2062,Z2062⟩,⟨(R u53 Z2808 53),Z6774,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4115 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1339 u94 94),(R Z5221 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2247,Z5796,Z2247,Z2247⟩,⟨(R u57 Z2955 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4494,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5363 u106 106),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2480 u64 64),(R (R Z6098 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7253 u94 94),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z941,Z4704,Z941,Z941⟩,⟨(R u117 Z1907 117),(R Z5488 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2683,Z6425,Z2683,Z2683⟩,⟨Z3594,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3860,Z7771,(R u68 Z161 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z5015 u15 15) u79 79) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2082,Z5700,Z2082,Z2082⟩,⟨(R u117 Z2846 117),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z387,Z4242,Z387,Z387⟩,⟨(R Z1415 u32 32),Z5262,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2291 u106 106),Z5839,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3012 57),Z7093,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z658 14),Z4552,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1744,Z5386,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6174,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,Z7338,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4930 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1957,Z5521,Z1957,Z1957⟩,⟨Z2709,Z6510,Z2709,Z2709⟩,⟨Z3674,Z7586,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3882,Z7819,(R u1 Z186 1)⟩,⟨Z1235,(R (R Z5039 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2151,Z5737,Z2151,Z2151⟩,⟨(R Z2909 u128 128),(R (R Z6916 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u14 Z459 14),Z4309,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1470,Z5295,Z1470,Z1470⟩,⟨Z2362,Z5861,Z2362,Z2362⟩,⟨Z3076,(R Z7129 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u14 Z771 14),Z4595,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1813,Z5410,Z1813,Z1813⟩,⟨Z2609,Z6274,Z2609,Z2609⟩,⟨Z3469,(R (R Z7422 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4948 u15 15) u79 79),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1977,(R Z5548 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2735 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3718,Z7639,Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31684 ok31684)
