import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s38159 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141304358953151) (lf 6051252709085342334988) (lf 90117)) (node (lf 15100813465) (lf 1080962875541815348) (lf 999920075904106552) (lf 15100813465)) (node (lf 1026932878448541828) (lf 1144037459110920238) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 141302345474257) (lf 9298185957018279116896) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1646745) (lf 3326241) (lf 1153049057485979662) (lf 1646745)) (node (lf 15637815465) (lf 1026938371845161046) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 9298194940028278063156) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145189) (lf 1022421578950361108) (lf 16175145189) (lf 16175145189))) (node (node (lf 10134659219) (lf 3277145) (lf 6051252716781923729434) (lf 10134659219)) (node (lf 31339638464533) (lf 918833285130780716) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 8486421110491804434490) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129454063665) (lf 1044959918857977888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1532059) (lf 100064618266629) (lf 7674638258362913259556) (lf 1532059)) (node (lf 105015911211163) (lf 1135032458745249836) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 9371972922318135263308) (lf 122610379350171) (lf 122610379350171)) (node (lf 16443547829) (lf 1022435875420307518) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1138823) (lf 1157564759124345056) (lf 1153022669072302092) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 1035927978913873974) (lf 1044956072580546622) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 8855256909476329340980) (lf 4899528773) (lf 4899528773)) (node (lf 811075) (lf 9372081023002843512934) (lf 811075) (lf 811075))) (node (node (lf 10403045515) (lf 3440943) (lf 7010501419716539875348) (lf 10403045515)) (node (lf 3020201997) (lf 1144034161180262490) (lf 3020201997) (lf 3020201997)) (node (lf 14966939847) (lf 7896125297933001785398) (lf 14966939847) (lf 14966939847)) (node (lf 614443) (lf 1022413882503069718) (lf 614443) (lf 614443))) (node (node (lf 12147925139) (lf 3391845) (lf 990896381961420826) (lf 12147925139)) (node (lf 34638441930775) (lf 1080963973643681836) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151174) (lf 9298122885732774887482) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419347121) (lf 1044959919126413348) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10403094669) (lf 123154228576300) (lf 990896382766727206) (lf 10403094669)) (node (lf 1564735) (lf 837769590141796398) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1026943867054456916) (lf 15101305037) (lf 15101305037)) (node (lf 16577781943) (lf 140754334285892) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1220741) (lf 3326217) (lf 7674521152677973508110) (lf 1220741)) (node (lf 56628540203047) (lf 1026922978548154426) (lf 1153040265822011472) (lf 56628540203047)) (node (lf 15638012101) (lf 8265060178308352278580) (lf 15638012101) (lf 15638012101)) (node (lf 9003056068993060733092) (lf 1130511268005314572) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1171471) (lf 3522881) (lf 6051225692985136201750) (lf 1171471)) (node (lf 7583703087) (lf 1135032459349426276) (lf 7583703087) (lf 7583703087)) (node (lf 12396716465226405969936) (lf 8265105215404137693238) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1941613) (lf 1022408385213284378) (lf 1941613) (lf 1941613))) (node (node (lf 7896026202252887867526) (lf 3285391) (lf 990883188224344096) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 1008918473160097836) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 9371972912422530613306) (lf 135804653068439) (lf 135804653068439)) (node (lf 974931) (lf 140754334040102) (lf 974931) (lf 974931))) (node (node (lf 14966595739) (lf 100064484048942) (lf 7231979457584931782704) (lf 14966595739)) (node (lf 516145) (lf 1026922976333217838) (lf 516145) (lf 516145)) (node (lf 17114603743) (lf 9298140915524447191126) (lf 17114603743) (lf 17114603743)) (node (lf 17248755897) (lf 140754334384208) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 335889) (lf 3293461) (lf 990888684574605326) (lf 335889)) (node (lf 3825541159) (lf 981896878013235276) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 9298122882434240004148) (lf 14698504387) (lf 14698504387)) (node (lf 1908841) (lf 1022418280012775438) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 3178833) (lf 7969786155846221561878) (lf 5436088337)) (node (lf 3691405347) (lf 1144052852877934716) (lf 3691405347) (lf 3691405347)) (node (lf 132505178579089) (lf 9371954895824997842998) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980484301) (lf 792721501991600160) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416393365) (lf 3219847) (lf 990899680899006496) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 1080981565829988396) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210438467608) (lf 8486466156383682871372) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1859795) (lf 1022421581366280248) (lf 1859795) (lf 1859795))) (node (node (lf 14966841487) (lf 819754097153851444) (lf 8560226095687728234544) (lf 14966841487)) (node (lf 14161600707) (lf 138546787287086) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315920) (lf 8412724223781565628506) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056379) (lf 140754334498910) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 286727) (lf 9445881521099734106302) (lf 6493992581253686394892) (lf 286727)) (node (lf 2885984291) (lf 1135006071070359604) (lf 990899682912272446) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 1080990361923141678) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123709622460577) (lf 9371981940512506298464) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1006739467) (lf 3260709) (lf 7231799298206673846292) (lf 1006739467)) (node (lf 3959791659) (lf 1144031961552699397) (lf 3959791659) (lf 3959791659)) (node (lf 8117504253868195217548) (lf 9372080995515052818484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638241449) (lf 1022431474555158548) (lf 15638241449) (lf 15638241449))) (node (node (lf 10403111059) (lf 3440987) (lf 6493992588950267789338) (lf 10403111059)) (node (lf 101716973625493) (lf 1026919677798285356) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486623764) (lf 963872580610719802) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13577312605488510795824) (lf 1022408385884373028) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698111115) (lf 9060073516) (lf 1153018272636338212) (lf 14698111115)) (node (lf 1126002723126591642) (lf 1144040757645852716) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245066907) (lf 9298239989218691383372) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800631) (lf 1044959920871243838) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1204363) (lf 3227907) (lf 990910674673270796) (lf 1204363)) (node (lf 125906229436579) (lf 1144014369836744758) (lf 990900782826569796) (lf 125906229436579)) (node (lf 5436416069) (lf 837768492375031860) (lf 5436416069) (lf 5436416069)) (node (lf 1859779) (lf 1022398488668962828) (lf 1859779) (lf 1859779))) (node (node (lf 7453250302387237781643) (lf 3359031) (lf 7231916391796985692180) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 1035951066443415559) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074081079438) (lf 8486421108292781178934) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056429) (lf 1022425977131155478) (lf 2056429) (lf 2056429))) (node (node (lf 10256632912558071889926) (lf 3359079) (lf 8560226083593100328986) (lf 10256632912558071889926)) (node (lf 34638307581975) (lf 102260219002924) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110882003) (lf 8486484160886587736122) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303419117745) (lf 1022418281623388198) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14832378005) (lf 125351036813319) (lf 8191327237512327004198) (lf 14832378005)) (node (lf 4228309039) (lf 981884780365135918) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1144037459110920276) (lf 1826911) (lf 1826911)) (node (lf 17249001657) (lf 1022439174492110918) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 122887) (lf 3260685) (lf 8559982882616152113166) (lf 122887)) (node (lf 100616656707747) (lf 1080966174210916410) (lf 999920078051590232) (lf 100616656707747)) (node (lf 1663051) (lf 9298077846437966217268) (lf 1663051) (lf 1663051)) (node (lf 61029808136231) (lf 124809334849548) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1215997189164187654) (lf 3195205) (lf 8559982887014198624278) (lf 1215997189164187654)) (node (lf 11879645328) (lf 1135033558256893957) (lf 11879645328) (lf 11879645328)) (node (lf 15101206733) (lf 9298122883533751631926) (lf 15101206733) (lf 15101206733)) (node (lf 7584194605) (lf 1022424877887946778) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825410071) (lf 3457393) (lf 7674638256163890004000) (lf 3825410071)) (node (lf 135801968320663) (lf 1135019264605519916) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 9298239979323086733370) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023669) (lf 1022424879364341808) (lf 2023669) (lf 2023669))) (node (node (lf 12819112079) (lf 102263641554990) (lf 8191210149419573297200) (lf 12819112079)) (node (lf 4228259873) (lf 1144016568389681198) (lf 4228259873) (lf 4228259873)) (node (lf 17114587355) (lf 9298167937122211463254) (lf 17114587355) (lf 17114587355)) (node (lf 1153056760913395896) (lf 1130525566756962392) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 1106053) (lf 3227927) (lf 1153025967741452302) (lf 1106053)) (node (lf 7046766629) (lf 1135019265209892940) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921869) (lf 8855419039062914973748) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454227529) (lf 1022435872199081998) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879456911) (lf 3342673) (lf 990896381692985366) (lf 11879456911)) (node (lf 12148170915) (lf 112155286683692) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 9371972910223507357750) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 855771896774901792) (lf 7584210991) (lf 7584210991))) (node (node (lf 14564139161) (lf 3441021) (lf 8560226086891635212320) (lf 14564139161)) (node (lf 12416639145) (lf 1026940568519524396) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 8265123241897275113548) (lf 14564384921) (lf 14564384921)) (node (lf 2007157) (lf 1130517868027969592) (lf 2007157) (lf 2007157))) (node (node (lf 999903581619568782) (lf 918833285130780677) (lf 8560262124484747264048) (lf 999903581619568782)) (node (lf 46734412128323) (lf 1026938369496236078) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025212121) (lf 9371954915616207143002) (lf 123710025212121) (lf 123710025212121)) (node (lf 1153060609606975724) (lf 6493893502061884063756) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 548875) (lf 141304359002353) (lf 6789194529629104635916) (lf 548875)) (node (lf 11476983971) (lf 1144013269854748679) (lf 1153030369009254462) (lf 11476983971)) (node (lf 15503794375) (lf 1144046255204073518) (lf 15503794375) (lf 15503794375)) (node (lf 8302034753247350751392) (lf 8855473108646722584676) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1812062219) (lf 3211559) (lf 1153003977911222292) (lf 1812062219)) (node (lf 12550758563) (lf 1026940570734198874) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 8043618185729653817398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909421) (lf 1044959918052671508) (lf 909421) (lf 909421))) (node (node (lf 14161240211) (lf 3318163) (lf 7969741122048971030554) (lf 14161240211)) (node (lf 1098979476296319140) (lf 837769590141796396) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232775721031) (lf 1080966172667183162) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192074417) (lf 1022424878559035428) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550627467) (lf 102263641554988) (lf 1153043561404153892) (lf 12550627467)) (node (lf 1024059) (lf 819754091852234798) (lf 1024059) (lf 1024059)) (node (lf 9224362949183415074970) (lf 1026938369496236116) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089207) (lf 1022425980218163268) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597587) (lf 3514795) (lf 5534689832924518449166) (lf 1597587)) (node (lf 8412526037914533249156) (lf 918836583665713159) (lf 8560226106682844512324) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 8412553066105004310580) (lf 7047094345) (lf 7047094345)) (node (lf 64328208785445) (lf 1022405085738827788) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9887797105876965343236) (lf 3178809) (lf 1153022669609173012) (lf 9887797105876965343236)) (node (lf 91277957943850287122169894) (lf 1135030260326170720) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 963870381587464246) (lf 1712209) (lf 1712209)) (node (lf 2056431) (lf 124809334931478) (lf 2056431) (lf 2056431))) (node (node (lf 10256777044238822162438) (lf 3178857) (lf 140752253567002) (lf 10256777044238822162438)) (node (lf 93696104730988573316399126) (lf 1026922976333217836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881943) (lf 8412724206189379584058) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445818464107209818288) (lf 1022431475763118118) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 990879889287708812) (lf 131950455947308) (lf 1153043561538371622) (lf 990879889287708812)) (node (lf 69823216705591) (lf 1080963973643681838) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 1135033558256894036) (lf 69825364451415) (lf 69825364451415)) (node (lf 17248985321) (lf 1022435876628267088) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1171591) (lf 3211535) (lf 990879888481452046) (lf 1171591)) (node (lf 819747502366670982) (lf 1135009369739460666) (lf 140753059414120) (lf 819747502366670982)) (node (lf 6107521035) (lf 1026919677798547508) (lf 6107521035) (lf 6107521035)) (node (lf 128108608413863) (lf 140752723214348) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140973581) (lf 3211591) (lf 990879889018322966) (lf 1140973581)) (node (lf 131953274978448) (lf 1144040758250029158) (lf 131953274978448) (lf 131953274978448)) (node (lf 16174948553) (lf 8486484158687564480566) (lf 16174948553) (lf 16174948553)) (node (lf 8389501005) (lf 1022435873004388378) (lf 8389501005) (lf 8389501005))) (node (node (lf 5972893717) (lf 3359091) (lf 1153018272367902752) (lf 5972893717)) (node (lf 9076626847213796245654) (lf 123151745450028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 981896874993287244) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 1022435874480783408) (lf 2007219) (lf 2007219))) (node (node (lf 12819062935) (lf 126452897726510) (lf 7969876242132420296752) (lf 12819062935)) (node (lf 3825606689) (lf 1008918473160097838) (lf 3825606689) (lf 3825606689)) (node (lf 1827031) (lf 9298185951520720978006) (lf 1827031) (lf 1827031)) (node (lf 2056315) (lf 124809469722718) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1646727) (lf 3162395) (lf 8560226076996030562318) (lf 1646727)) (node (lf 11342766245) (lf 123154362794068) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386380) (lf 8486511179185817124916) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13282160193960348811304) (lf 140752723230734) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14026940557) (lf 3490133) (lf 990900779739562006) (lf 14026940557)) (node (lf 12282388627) (lf 123151745138732) (lf 12282388627) (lf 12282388627)) (node (lf 6107586627) (lf 9298239977124063477814) (lf 6107586627) (lf 6107586627)) (node (lf 16175194343) (lf 1022431475360464928) (lf 16175194343) (lf 16175194343))) (node (node (lf 50031738707979) (lf 3359103) (lf 1153040262600785952) (lf 50031738707979)) (node (lf 833265998702641304) (lf 1144034160575987756) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1794139) (lf 9298140910026889052236) (lf 1794139) (lf 1794139)) (node (lf 7852564565) (lf 1044959920468590648) (lf 7852564565) (lf 7852564565))) (node (node (lf 6509830169) (lf 981883683873701940) (lf 1153043562209460272) (lf 6509830169)) (node (lf 97926681079912863791333380) (lf 1008926169741606958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179345) (lf 9371972930014716657754) (lf 123710025179345) (lf 123710025179345)) (node (lf 2089087) (lf 5903624713299868942348) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050865) (lf 7969786150348663422988) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 918834388602028086) (lf 990910678028714046) (lf 55528894308389)) (node (lf 127008023044291) (lf 7896026217641687826484) (lf 127008023044291) (lf 127008023044291)) (node (lf 9445746396616225063072) (lf 9372026978707803340900) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 9597722763) (lf 3457325) (lf 7674566191972782178324) (lf 9597722763)) (node (lf 3020251149) (lf 1135026961187028997) (lf 3020251149) (lf 3020251149)) (node (lf 14027382927) (lf 8855274924974350483510) (lf 14027382927) (lf 14027382927)) (node (lf 909411) (lf 1022405086409916438) (lf 909411) (lf 909411))) (node (node (lf 46732801155093) (lf 3473761) (lf 990888685379911706) (lf 46732801155093)) (node (lf 1098979476296204436) (lf 981884780365135916) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232641470535) (lf 8265105217603160948794) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419347177) (lf 1130517866685792292) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 120409073868939) (lf 9060384812) (lf 8191147093527231856678) (lf 120409073868939)) (node (lf 434221) (lf 1008905279020367918) (lf 434221) (lf 434221)) (node (lf 139103053766861) (lf 1008926169741606996) (lf 139103053766861) (lf 139103053766861)) (node (lf 17114783975) (lf 124809335308356) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 172037) (lf 3211529) (lf 5903633721598635327502) (lf 172037)) (node (lf 30239724216359) (lf 963872583764852794) (lf 1153043563551637572) (lf 30239724216359)) (node (lf 14564270279) (lf 9371783757939645825076) (lf 14564270279) (lf 14564270279)) (node (lf 130307766132901) (lf 1022413881831981068) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9731940491) (lf 3506491) (lf 8191210134026410508308) (lf 9731940491)) (node (lf 1450033) (lf 1144037459715145824) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 1080963973643927606) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859755) (lf 140754333909014) (lf 1859755) (lf 1859755))) (node (node (lf 12282159251) (lf 3309929) (lf 8560027928508030550048) (lf 12282159251)) (node (lf 105015777091751) (lf 1144016568389681196) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631447) (lf 9371954898024021098554) (lf 122609976631447) (lf 122609976631447)) (node (lf 958563) (lf 1022439172344627238) (lf 958563) (lf 958563))) (node (node (lf 120957017686156) (lf 139646903238700) (lf 7969822198936891752496) (lf 120957017686156)) (node (lf 17114325179) (lf 102260219002926) (lf 17114325179) (lf 17114325179)) (node (lf 15101321431) (lf 1144052852273938516) (lf 15101321431) (lf 15101321431)) (node (lf 16443580601) (lf 1130525566220091472) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 139271) (lf 3178773) (lf 990883187016384526) (lf 139271)) (node (lf 1035927981061849222) (lf 1144016568994218042) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980235) (lf 1144013269855010868) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266394278) (lf 1022405085873045518) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 3342663) (lf 7969732112650693017622) (lf 2214731789)) (node (lf 3959857203) (lf 1144046255808168048) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 8412724203990356328502) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980517101) (lf 1044959918455324698) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805780631) (lf 3506547) (lf 8191183119025716002848) (lf 10805780631)) (node (lf 3825655861) (lf 139646433132588) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210438565960) (lf 1135019264605585484) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023603) (lf 140749300326448) (lf 2023603) (lf 2023603))) (node (node (lf 14966841499) (lf 138547391594542) (lf 990900781484392496) (lf 14966841499)) (node (lf 97322144410151951708749891) (lf 119852807913518) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690018385) (lf 9371981935014948159574) (lf 53332690018385) (lf 53332690018385)) (node (lf 1007675) (lf 17181925596) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253521) (lf 3178785) (lf 1153040261392826382) (lf 1253521)) (node (lf 11879653541) (lf 138547391594580) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301381) (lf 8855464075059188760628) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175145191) (lf 1022407285298987028) (lf 16175145191) (lf 16175145191))) (node (node (lf 1204243) (lf 3490135) (lf 1153040261929697302) (lf 1204243)) (node (lf 1482805) (lf 138546786975788) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 7896125300132025040954) (lf 14430134419) (lf 14430134419)) (node (lf 1958119) (lf 124809335013408) (lf 1958119) (lf 1958119))) (node (node (lf 1270064576834265098) (lf 3473791) (lf 1153043561135718432) (lf 1270064576834265098)) (node (lf 3959775259) (lf 1135030259721961516) (lf 3959775259) (lf 3959775259)) (node (lf 12765696389844702937114) (lf 8855446073854818779212) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2007269) (lf 936853182742134846) (lf 2007269) (lf 2007269))) (node (node (lf 1319057) (lf 1026919680147488820) (lf 1153025970560024632) (lf 1319057)) (node (lf 125907840344261) (lf 1144034160575987758) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490593) (lf 9298239996915272777818) (lf 141302345490593) (lf 141302345490593)) (node (lf 14093884496544902529086) (lf 7674512144379207122956) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 155653) (lf 141304358756543) (lf 6493974566855176880140) (lf 155653)) (node (lf 15100813457) (lf 1080962874132037639) (lf 140752253812792) (lf 15100813457)) (node (lf 1026932878649892996) (lf 1035953265466703918) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890896033) (lf 9371972933313251541088) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1646761) (lf 3178789) (lf 5903633724897170210836) (lf 1646761)) (node (lf 15637881001) (lf 1080981567239487574) (lf 15637881001) (lf 15637881001)) (node (lf 121509793800333) (lf 9371981916323250487348) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388489) (lf 1130507970007253012) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403094675) (lf 3342681) (lf 7231844337501482516506) (lf 10403094675)) (node (lf 3557072917) (lf 98961684070444) (lf 3557072917) (lf 3557072917)) (node (lf 48933972254741) (lf 8855355991966666555450) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510992464) (lf 1130531060557086752) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1794203) (lf 8926167047) (lf 7969786163542802956324) (lf 1794203)) (node (lf 1126004372998078634) (lf 1144039658134208556) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 121510733439179) (lf 8855473095452583051340) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023543) (lf 138003474792510) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204359) (lf 3162371) (lf 990896381021896716) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 1080963975187660854) (lf 140752253861950) (lf 88255274414894044026257412)) (node (lf 5436416071) (lf 9297978767246163886132) (lf 5436416071) (lf 5436416071)) (node (lf 811043) (lf 9372081028500401651824) (lf 811043) (lf 811043))) (node (node (lf 11476787339) (lf 3457327) (lf 7231862348601457147924) (lf 11476787339)) (node (lf 90673421184014633310388236) (lf 1026943869269082208) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966907023) (lf 8043699250522946633782) (lf 14966907023) (lf 14966907023)) (node (lf 109412288176133264657432618) (lf 1022418280549646358) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12147957909) (lf 3424613) (lf 1153025968546758682) (lf 12147957909)) (node (lf 31339772698647) (lf 1135007169977434156) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 9371909862027747311674) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419314385) (lf 140752723410980) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14832328853) (lf 123151745122311) (lf 8191210143922015158310) (lf 14832328853)) (node (lf 4228341815) (lf 918834384642424878) (lf 4228341815) (lf 4228341815)) (node (lf 16980386013) (lf 1035951066443415636) (lf 16980386013) (lf 16980386013)) (node (lf 16577650871) (lf 1022431477910601798) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1351813) (lf 3178765) (lf 7969669057857863204878) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 1035930177802911802) (lf 999920077514719312) (lf 88858040197222780681601030)) (node (lf 14564335817) (lf 8412634130898297126964) (lf 14564335817) (lf 14564335817)) (node (lf 9003074083391570215076) (lf 1022425976460066828) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1215980696489771014) (lf 3547567) (lf 7010456384819777716246) (lf 1215980696489771014)) (node (lf 62125695672361) (lf 1144039658604183652) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716473473078722576) (lf 8412679167994082541622) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584194661) (lf 1022413882771505178) (lf 7584194661) (lf 7584194661))) (node (node (lf 1253401) (lf 3375473) (lf 6789194540624220913696) (lf 1253401)) (node (lf 100617327796375) (lf 1026932871938015276) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 8855473085556978401338) (lf 135804116066455) (lf 135804116066455)) (node (lf 974899) (lf 828759095103651888) (lf 974899) (lf 974899))) (node (node (lf 10805764239) (lf 100059182383111) (lf 7674701315354766327856) (lf 10805764239)) (node (lf 516129) (lf 1035930175722176558) (lf 516129) (lf 516129)) (node (lf 14967070935) (lf 9371927891819419615318) (lf 14967070935) (lf 14967070935)) (node (lf 15638143161) (lf 124809335472216) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 598033) (lf 3326229) (lf 1153018271159943182) (lf 598033)) (node (lf 7046766631) (lf 1008918475777507404) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 9371909858729212428340) (lf 14698504331) (lf 14698504331)) (node (lf 62129454243941) (lf 1022424877082640398) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436219409) (lf 3211601) (lf 990888685111476246) (lf 5436219409)) (node (lf 3691405331) (lf 98959536537644) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353737) (lf 8486529194683838267446) (lf 132506252353737) (lf 132506252353737)) (node (lf 1957999) (lf 1022413883174158368) (lf 1957999) (lf 1957999))) (node (node (lf 14563877013) (lf 3375485) (lf 990900780410650656) (lf 14563877013)) (node (lf 101717107974313) (lf 1135024762163740716) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691792317210304249880) (lf 8855401037858544992332) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1859763) (lf 1130507972423172152) (lf 1859763) (lf 1859763))) (node (node (lf 855771900466610318) (lf 819754097288069172) (lf 1153035865627951152) (lf 855771900466610318)) (node (lf 14161633475) (lf 139646433132590) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315872) (lf 8486511200076538052698) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 2072701) (lf 140753059471464) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548871) (lf 9445881521099733975230) (lf 7010501415318493364236) (lf 548871)) (node (lf 11208532131) (lf 1135006071204577332) (lf 8191237178713918963774) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 1135033558256893998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345441441) (lf 9298240000213807661152) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1812045835) (lf 3309861) (lf 7969669061156398088212) (lf 1812045835)) (node (lf 3154468899) (lf 1144031961552699399) (lf 3154468899) (lf 3154468899)) (node (lf 8707800064226900869260) (lf 7527109351664846848054) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145161) (lf 1022435872601735188) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013723795) (lf 3473755) (lf 7010501423015074758682) (lf 12013723795)) (node (lf 134702591025317) (lf 1080962874132037676) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308434414017740820) (lf 981886979388637242) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13577312604388730732592) (lf 1022413883442593828) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14698373275) (lf 98964972404780) (lf 990896382632509476) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 1135039055815114796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 9372026965513663807564) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986798679) (lf 140750239850558) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335435) (lf 3260675) (lf 999920072951316492) (lf 1335435)) (node (lf 125906229469349) (lf 1144014369970962486) (lf 1153030369411907652) (lf 125906229469349)) (node (lf 5973286981) (lf 7896044232040197341236) (lf 5973286981) (lf 5973286981)) (node (lf 1859747) (lf 1130484879725854732) (lf 1859747) (lf 1859747))) (node (node (lf 1155085) (lf 3408183) (lf 7674638249566820237332) (lf 1155085)) (node (lf 34637904994319) (lf 1080987064797626464) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065159822) (lf 8855355989767643299894) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1941707) (lf 1022431474689376278) (lf 1941707) (lf 1941707))) (node (node (lf 10256777027746147745798) (lf 3424615) (lf 990910675612794906) (lf 10256777027746147745798)) (node (lf 93696104730989123407855654) (lf 963872580610506796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 8855419042361449857082) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445818464107210014928) (lf 1022421580158320678) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14832377997) (lf 125353386082348) (lf 8560262118987189125158) (lf 14832377997)) (node (lf 8523341879) (lf 1008906378532012078) (lf 8523341879) (lf 8523341879)) (node (lf 53332690034775) (lf 1135032458745249876) (lf 53332690034775) (lf 53332690034775)) (node (lf 16577798361) (lf 1044959921408114758) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 188423) (lf 3293453) (lf 1153006176531857422) (lf 188423)) (node (lf 127004935774371) (lf 1135009369000722437) (lf 140752254074968) (lf 127004935774371)) (node (lf 5167996995) (lf 9371864822732938641460) (lf 5167996995) (lf 5167996995)) (node (lf 108203214782563847118798918) (lf 1022439170599796748) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187983) (lf 3260741) (lf 6051252714582900473878) (lf 1187983)) (node (lf 16107577512) (lf 1135033558861054054) (lf 16107577512) (lf 16107577512)) (node (lf 16174948557) (lf 9371909859828724056118) (lf 16174948557) (lf 16174948557)) (node (lf 8389501029) (lf 1022425977399590938) (lf 8389501029) (lf 8389501029))) (node (node (lf 5972893719) (lf 3482023) (lf 7969786161343779700768) (lf 5972893719)) (node (lf 7010591510958326464662) (lf 1144026463994478636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 9372026955618059157562) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056437) (lf 1022425978875985968) (lf 2056437) (lf 2056437))) (node (node (lf 14966595727) (lf 112159112134702) (lf 8560145030894435418160) (lf 14966595727)) (node (lf 466993) (lf 112155823800366) (lf 466993) (lf 466993)) (node (lf 1827035) (lf 9371954913417183887446) (lf 1827035) (lf 1827035)) (node (lf 1108019664322756792) (lf 1044959922616074328) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1187975) (lf 3277079) (lf 1153029266276384782) (lf 1187975)) (node (lf 3825606697) (lf 1135019265344110668) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 9298140896832749518900) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227497) (lf 124809334865934) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14026940559) (lf 3375445) (lf 8191210135125922136086) (lf 14026940559)) (node (lf 12148170899) (lf 5637521452) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 8855473083357955145782) (lf 5839167571) (lf 5839167571)) (node (lf 8523735143) (lf 1022421579755667488) (lf 8523735143) (lf 8523735143))) (node (node (lf 7969822190145161576596) (lf 3473789) (lf 1153035864554209312) (lf 7969822190145161576596)) (node (lf 12416639129) (lf 1035947767908483116) (lf 12416639129) (lf 12416639129)) (node (lf 15101272265) (lf 8412697194487219961932) (lf 15101272265) (lf 15101272265)) (node (lf 8389566565) (lf 124809335210040) (lf 8389566565) (lf 8389566565))) (node (node (lf 999903581619536014) (lf 918833288956182580) (lf 1153040263674527792) (lf 999903581619536014)) (node (lf 46734412161093) (lf 1080981565829988398) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025212113) (lf 8486529214475047567450) (lf 123710025212113) (lf 123710025212113)) (node (lf 1153060609606975708) (lf 7674485122781442850828) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 286739) (lf 141304359002337) (lf 7010555458514021908492) (lf 286739)) (node (lf 12013854883) (lf 1144013270459334708) (lf 7969930293024530235454) (lf 12013854883)) (node (lf 127008023060679) (lf 1144052852273938478) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445746397716005191840) (lf 9298194966416557129828) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 5033287691) (lf 3227943) (lf 6051225691885624573972) (lf 5033287691)) (node (lf 12550758539) (lf 1026940570868416602) (lf 12550758539) (lf 12550758539)) (node (lf 14966989003) (lf 8264979114614571089974) (lf 14966989003) (lf 14966989003)) (node (lf 893027) (lf 140752723279892) (lf 893027) (lf 893027))) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 7010555466210603302938) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 918834384642424876) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 65427317923927) (lf 1135009369000935482) (lf 65427317923927) (lf 65427317923927)) (node (lf 141303419363537) (lf 1130511269615927332) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14698111115) (lf 112159112134700) (lf 7674638259462424887334) (lf 14698111115)) (node (lf 3959857197) (lf 837768490630152238) (lf 3959857197) (lf 3959857197)) (node (lf 9224371956382669815962) (lf 1080981565829988436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023655) (lf 1022431477776384068) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597603) (lf 3547567) (lf 7010429358823966933006) (lf 1597603)) (node (lf 1026919682161262724) (lf 918836587625283642) (lf 8560262135479863541828) (lf 1026919682161262724)) (node (lf 7047159881) (lf 8486340042399976734772) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280644) (lf 1130491476795719692) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000834017446539126980612) (lf 3277113) (lf 7674701299961603538964) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 1135030260460388448) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 981884780365381686) (lf 62127843418185) (lf 62127843418185)) (node (lf 1958091) (lf 1022439171270885398) (lf 1958091) (lf 1958091))) (node (node (lf 12282175639) (lf 3211625) (lf 6125057710773940551712) (lf 12282175639)) (node (lf 105015777091763) (lf 1035930175722176556) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441649815) (lf 8486511182484352008250) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445818464106941382832) (lf 1130517866820010022) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120957017735316) (lf 138547391594540) (lf 7010591507102250238000) (lf 120957017735316)) (node (lf 69823216705583) (lf 1135007169977434158) (lf 69823216705583) (lf 69823216705583)) (node (lf 1576329145255452758) (lf 1144040757645852756) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 17248985305) (lf 1130522267685158992) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1237127) (lf 3244303) (lf 8560009904213916385294) (lf 1237127)) (node (lf 1035920284480454790) (lf 1144016568389681157) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679563) (lf 1035926877187506228) (lf 1679563) (lf 1679563)) (node (lf 131407143297191) (lf 140754333827084) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731791) (lf 3227975) (lf 8560009908611962896406) (lf 2214731791)) (node (lf 131953274978448) (lf 1135039056419192944) (lf 131953274978448) (lf 131953274978448)) (node (lf 16175079633) (lf 8855419040162426601526) (lf 16175079633) (lf 16175079633)) (node (lf 8389500973) (lf 124809334964250) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825475609) (lf 3391859) (lf 7010591498306157215776) (lf 3825475609)) (node (lf 9076653869361651826838) (lf 125351037141036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 1008918473160163404) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056439) (lf 124809335144496) (lf 2056439) (lf 2056439))) (node (node (lf 14966546583) (lf 131950321729582) (lf 990899681972748336) (lf 14966546583)) (node (lf 1441185969377509408) (lf 1080976068271767598) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 17114587351) (lf 9371972927815693402198) (lf 17114587351) (lf 17114587351)) (node (lf 1024123) (lf 138003609256030) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1187973) (lf 3195163) (lf 1153035863346249742) (lf 1187973)) (node (lf 11879653543) (lf 125353251864660) (lf 11879653543) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 8855446060660679245876) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13282160193960214593576) (lf 140754333843470) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11879587985) (lf 3408215) (lf 8560226081394077073430) (lf 11879587985)) (node (lf 12550824099) (lf 125351036829740) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 9372026953419035902006) (lf 6107586579) (lf 6107586579)) (node (lf 17114734831) (lf 1130517866417356832) (lf 17114734831) (lf 17114734831))) (node (node (lf 1270046982567772170) (lf 3383707) (lf 999920074293493792) (lf 1270046982567772170)) (node (lf 1531963) (lf 1026943867054456876) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 9371927886321861476428) (lf 52232909840411) (lf 52232909840411)) (node (lf 7852564533) (lf 140752723574840) (lf 7852564533) (lf 7852564533))) (node (node (lf 6509830161) (lf 1008905281503756340) (lf 1153049059767681072) (lf 6509830161)) (node (lf 97926681115941660810297348) (lf 1026940568519524398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179297) (lf 8855473103149164445786) (lf 123710025179297) (lf 123710025179297)) (node (lf 69826975096895) (lf 6051198665889813790732) (lf 69826975096895) (lf 69826975096895))))) (node (node (node (node (lf 1138821) (lf 17249050849) (lf 990888684440387596) (lf 1138821)) (node (lf 55528894341157) (lf 1008906381149601846) (lf 8191327250706466537534) (lf 55528894341157)) (node (lf 15503909063) (lf 8264961099116549947444) (lf 15503909063) (lf 15503909063)) (node (lf 1859683) (lf 9372081021903331885156) (lf 1859683) (lf 1859683))) (node (node (lf 10403029131) (lf 3522861) (lf 7969714097152671875092) (lf 10403029131)) (node (lf 3288703013) (lf 1135026961791287386) (lf 3288703013) (lf 3288703013)) (node (lf 16040845521) (lf 9297996782744185028662) (lf 16040845521) (lf 16040845521)) (node (lf 909387) (lf 1130491477466808342) (lf 909387) (lf 909387))) (node (node (lf 10182836929063844724740) (lf 3490145) (lf 8560081968405024210970) (lf 10182836929063844724740)) (node (lf 1499191) (lf 1008906378532012076) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 8412679170193105797178) (lf 52232641470487) (lf 52232641470487)) (node (lf 132507057856721) (lf 1022435873675477028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805797013) (lf 117656804573228) (lf 1153018272770555942) (lf 10805797013)) (node (lf 1024053) (lf 1080962874132037678) (lf 1024053) (lf 1024053)) (node (lf 14832853197) (lf 1080983764853276756) (lf 14832853197) (lf 14832853197)) (node (lf 17114783959) (lf 1022439174357893188) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 303109) (lf 3227913) (lf 6124994650483552600078) (lf 303109)) (node (lf 56628003282983) (lf 963872583899070522) (lf 140752253927494) (lf 56628003282983)) (node (lf 15638012103) (lf 918833285667848244) (lf 15638012103) (lf 15638012103)) (node (lf 128108474179749) (lf 1022418279878557708) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13758472331) (lf 3522875) (lf 1153025968144105492) (lf 13758472331)) (node (lf 3288719405) (lf 1035953267547095140) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192777) (lf 1135007169977679926) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056395) (lf 1022405086678351898) (lf 2056395) (lf 2056395))) (node (node (lf 14429642899) (lf 3359083) (lf 6494001599448057430048) (lf 14429642899)) (node (lf 105015777091735) (lf 112155823800364) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 8486529196882861523002) (lf 118211661586583) (lf 118211661586583)) (node (lf 958547) (lf 1130525563401519142) (lf 958547) (lf 958547))) (node (node (lf 10805797015) (lf 139646432804871) (lf 990893084902883376) (lf 10805797015)) (node (lf 17114325175) (lf 963872580610506798) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 8265123247394833252438) (lf 15101321431) (lf 15101321431)) (node (lf 16443449529) (lf 1044959922079203408) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 204807) (lf 3195157) (lf 1153012773601722382) (lf 204807)) (node (lf 1384489) (lf 112155823800325) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 8043744285419708792884) (lf 1663171) (lf 1663171)) (node (lf 8781695141208057757862) (lf 1022407284896333838) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473613) (lf 3375437) (lf 990883187553255446) (lf 3288473613)) (node (lf 3557187619) (lf 1144052852273938437) (lf 3557187619) (lf 3557187619)) (node (lf 132505178579145) (lf 8486511180285328752694) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177933) (lf 140752723329050) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416393367) (lf 3252619) (lf 1153022670414479392) (lf 12416393367)) (node (lf 31339772813353) (lf 981902372551442476) (lf 31339772813353) (lf 31339772813353)) (node (lf 103971162662587912732344344) (lf 1144026463994544204) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056419) (lf 140752723509296) (lf 2056419) (lf 2056419))) (node (node (lf 12819030159) (lf 138547525812270) (lf 1153030368069730352) (lf 12819030159)) (node (lf 13356277955) (lf 123151745450030) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 9298239994716249522262) (lf 53332690018337) (lf 53332690018337)) (node (lf 2072827) (lf 1044959923018727518) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384593) (lf 3211553) (lf 999920073085534222) (lf 1384593)) (node (lf 12416524453) (lf 138547525812308) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 9298185932829023305780) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404841) (lf 1022408384810631188) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1543675923) (lf 3178841) (lf 999920073622405142) (lf 1543675923)) (node (lf 3557187605) (lf 139646432821292) (lf 3557187605) (lf 3557187605)) (node (lf 14698569923) (lf 8043699252721969889338) (lf 14698569923) (lf 14698569923)) (node (lf 2089199) (lf 138003474546720) (lf 2089199) (lf 2089199))) (node (node (lf 10404369013426299748362) (lf 3506559) (lf 1153012775078117412) (lf 10404369013426299748362)) (node (lf 34638576115739) (lf 1144037459110920236) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696388194831515674) (lf 9298167931624653324364) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2007221) (lf 1022431477373730878) (lf 2007221) (lf 2007221))) (node (node (lf 1843361) (lf 1035926879268028468) (lf 990899682509619256) (lf 1843361)) (node (lf 918844288368394372) (lf 1026943867054456878) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961617) (lf 9372026973210245202010) (lf 123709890961617) (lf 123709890961617)) (node (lf 14093884496544902398014) (lf 7010438364923710062604) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 90119) (lf 140204310257855) (lf 7674566187574735667212) (lf 90119)) (node (lf 1335331) (lf 1080962875676033076) (lf 1153043562746331192) (lf 1335331)) (node (lf 1630279) (lf 1135032458745249838) (lf 1630279) (lf 1630279)) (node (lf 141302345474209) (lf 8855473106447699329120) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 7379454317793767374980) (lf 3195173) (lf 6051207677487115059220) (lf 7379454317793767374980)) (node (lf 1400875) (lf 1080981567373705302) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 9298239976024551850036) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388457) (lf 1022424877485293588) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12013707411) (lf 3359067) (lf 990879889286758426) (lf 12013707411)) (node (lf 101716973740197) (lf 981883680853491756) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308436063486623812) (lf 9298077849736501100602) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13577312605488510992432) (lf 140752723378208) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12550627475) (lf 139647037456389) (lf 990888686051000356) (lf 12550627475)) (node (lf 1126004372998078618) (lf 1080990361923141676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510733439131) (lf 9298194953222417596492) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800679) (lf 1022439173955239998) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335431) (lf 3187075) (lf 1153025967607234572) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 1135007170581987382) (lf 1153043563148984382) (lf 88255274414894044227608580)) (node (lf 5973286983) (lf 9371765743541136310324) (lf 5973286983) (lf 5973286983)) (node (lf 1876195) (lf 127558583541864) (lf 1876195) (lf 1876195))) (node (node (lf 11476885643) (lf 3522863) (lf 990882087907393556) (lf 11476885643)) (node (lf 34637904994347) (lf 1026943867054456839) (lf 34637904994347) (lf 34637904994347)) (node (lf 1071978771065159878) (lf 8265060179407863906358) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958125) (lf 1130507970141470742) (lf 1958125) (lf 1958125))) (node (node (lf 810731505810817156) (lf 3457381) (lf 8560172040397571784730) (lf 810731505810817156)) (node (lf 65424767508519) (lf 1144014369366392876) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511405016791359471638) (lf 8265123232001670463546) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303419314353) (lf 140754334023716) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14832328845) (lf 125351036813317) (lf 1153025969352065062) (lf 14832328845)) (node (lf 4228341807) (lf 100061195714606) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 1080987063388209236) (lf 16980353229) (lf 16980353229)) (node (lf 17249001705) (lf 1022435875957178438) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1613957) (lf 3195149) (lf 990874390923231246) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 1035930177937129530) (lf 140752254009424) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 8486421107193269551156) (lf 15638077641) (lf 15638077641)) (node (lf 1892455) (lf 1022431474018287628) (lf 1892455) (lf 1892455))) (node (node (lf 9961448974183116652550) (lf 3490115) (lf 7231817313704694988822) (lf 9961448974183116652550)) (node (lf 7583703085) (lf 1144039658738401380) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461164236816) (lf 8486466144289054965814) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389533805) (lf 1022421579353014298) (lf 8389533805) (lf 8389533805))) (node (node (lf 1677910037) (lf 3408241) (lf 7010555469509138186272) (lf 1677910037)) (node (lf 105015642742935) (lf 1035940071326973996) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 9298194943326812946490) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811091) (lf 1022418282294476848) (lf 811091) (lf 811091))) (node (node (lf 12819112087) (lf 100064618266670) (lf 7969849220534656024624) (lf 12819112087)) (node (lf 4228325425) (lf 1080966172666970158) (lf 4228325425) (lf 4228325425)) (node (lf 140202699612375) (lf 8412724221582542372950) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153056760913527000) (lf 138003475005528) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 598041) (lf 3162391) (lf 1153022669206519822) (lf 598041)) (node (lf 3288670245) (lf 1035940073407561804) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 8265123228703135580212) (lf 1679437) (lf 1679437)) (node (lf 62129454243913) (lf 1022425976594284558) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9731956877) (lf 3244369) (lf 1153018271696814102) (lf 9731956877)) (node (lf 12282405043) (lf 100059182383148) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353681) (lf 8855464076158700388406) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211047) (lf 1022418281220735008) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416458905) (lf 3391869) (lf 7969930276531855818784) (lf 12416458905)) (node (lf 101717107974297) (lf 1144031961552699436) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272279) (lf 9298122895628379537484) (lf 15101272279) (lf 15101272279)) (node (lf 1728691) (lf 1022424879901212728) (lf 1728691) (lf 1728691))) (node (node (lf 999887088542466190) (lf 837768495663366196) (lf 990910677089189936) (lf 999887088542466190)) (node (lf 8338874188302428700867) (lf 981902372551442478) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457250336) (lf 8855446081551400173658) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 1711436586065756268) (lf 140754334580840) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 155659) (lf 9408965512754617893054) (lf 1153011673955860492) (lf 155659)) (node (lf 11476967587) (lf 1144013269854748677) (lf 1153029269497610302) (lf 11476967587)) (node (lf 12027736550504451858438) (lf 1144040757645852718) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 141302345375905) (lf 9372026976508780085344) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 2885787659) (lf 3326245) (lf 990874391325884436) (lf 2885787659)) (node (lf 3959808043) (lf 1144031962157006934) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 837769591886659638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145129) (lf 124809334915092) (lf 16175145129) (lf 16175145129))) (node (node (lf 14161207443) (lf 3490139) (lf 7969732114849716273178) (lf 14161207443)) (node (lf 134702591025301) (lf 1135006070465789996) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308436063486509076) (lf 1008908577555513402) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 141303419363561) (lf 1022418281489170468) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12550627475) (lf 100064484048940) (lf 1153025969217847332) (lf 12550627475)) (node (lf 483381) (lf 1144046255204073516) (lf 483381) (lf 483381)) (node (lf 9224371956933029675162) (lf 9372081008709192351820) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986798647) (lf 140752723623998) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1044956069225103372) (lf 1597579)) (node (lf 810740302977712260) (lf 918836583665713157) (lf 7969930296323065118788) (lf 810740302977712260)) (node (lf 7047028805) (lf 8043618184630142189620) (lf 7047028805) (lf 7047028805)) (node (lf 1876069) (lf 1022399588180606988) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3424567) (lf 990888684977258516) (lf 42334217707533)) (node (lf 34637770711055) (lf 1080987063388209159) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978771065127054) (lf 9298077847537477845046) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1941675) (lf 1130517865746268182) (lf 1941675) (lf 1941675))) (node (node (lf 84023517546404981246148614) (lf 3457383) (lf 8560262112390119358490) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 981886979388424236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 9298140900131284402234) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445818464107210014896) (lf 1022424878693253158) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14832279693) (lf 131950321729580) (lf 999920074696146982) (lf 14832279693)) (node (lf 8523341871) (lf 1026920777309929518) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701915) (lf 1144039658134208596) (lf 69825498701915) (lf 69825498701915)) (node (lf 16577798329) (lf 140752723689542) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 319495) (lf 3326221) (lf 6493974567954688507918) (lf 319495)) (node (lf 127005875314855) (lf 1135009369605242938) (lf 1153043564893814872) (lf 127005875314855)) (node (lf 6107537483) (lf 963869282075836468) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563847118798886) (lf 1130525561656688652) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1171595) (lf 3342661) (lf 7231844335302459260950) (lf 1171595)) (node (lf 131953274978448) (lf 1135033558995271782) (lf 131953274978448) (lf 131953274978448)) (node (lf 14027432081) (lf 8265123229802647207990) (lf 14027432081) (lf 14027432081)) (node (lf 7315693645) (lf 1022431474957811738) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214797333) (lf 3506545) (lf 990888685782564896) (lf 2214797333)) (node (lf 9076653869361651925158) (lf 117653516222508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 9372080998813587701818) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007267) (lf 1022431476434206768) (lf 2007267) (lf 2007267))) (node (node (lf 14966841505) (lf 8926167086) (lf 1153025970023153712) (lf 14966841505)) (node (lf 466977) (lf 963882476215304238) (lf 466977) (lf 466977)) (node (lf 17114587355) (lf 8486529212276024311894) (lf 17114587355) (lf 17114587355)) (node (lf 1153056760108089528) (lf 140752723837016) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 1253511) (lf 3293463) (lf 1153030365788028942) (lf 1253511)) (node (lf 7046832169) (lf 1144026464598868044) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 9371927873127721943092) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807456308923179341512744) (lf 1022439170734014478) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10805715085) (lf 3424597) (lf 1153025968278323222) (lf 10805715085)) (node (lf 12550856883) (lf 117653515911212) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 9298194941127789690934) (lf 6107603027) (lf 6107603027)) (node (lf 7449927727) (lf 1022424878290599968) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269787) (lf 3506557) (lf 990910676015448096) (lf 1269787)) (node (lf 12416622761) (lf 1080983764853276716) (lf 12416622761) (lf 12416622761)) (node (lf 15101272217) (lf 8486484170782192386124) (lf 15101272217) (lf 15101272217)) (node (lf 8389566549) (lf 1022439173552586808) (lf 8389566549) (lf 8389566549))) (node (node (lf 999903581216882830) (lf 98964972666932) (lf 999920075367235632) (lf 999903581216882830)) (node (lf 55531042086981) (lf 1135024762163740718) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490653) (lf 8855464095949909688410) (lf 141302345490653) (lf 141302345490653)) (node (lf 1153060609606910172) (lf 990869992742436876) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 548883) (lf 17249067249) (lf 7231916387398939181068) (lf 548883)) (node (lf 1351717) (lf 837769595174993974) (lf 990906279982137406) (lf 1351717)) (node (lf 14430036163) (lf 7527091336166825705524) (lf 14430036163) (lf 14430036163)) (node (lf 9445746397716005126304) (lf 9371981942711529554020) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 2885902347) (lf 3309863) (lf 7010456383720266088468) (lf 2885902347)) (node (lf 102266058326154) (lf 1035947770123173978) (lf 102266058326154) (lf 102266058326154)) (node (lf 14027415695) (lf 8412553067204515938358) (lf 14027415695) (lf 14027415695)) (node (lf 893003) (lf 140754333892628) (lf 893003) (lf 893003))) (node (node (lf 1220629) (lf 3408225) (lf 7231916395095520575514) (lf 1220629)) (node (lf 9002839869819446395028) (lf 100061195714604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 1144016568389894202) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419363505) (lf 1022425978070679588) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14698373275) (lf 112159246352428) (lf 7969786164642314584102) (lf 14698373275)) (node (lf 8389091381) (lf 918833285130780718) (lf 8389091381) (lf 8389091381)) (node (lf 139103322218715) (lf 1135024762163740756) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023639) (lf 1130517868833275972) (lf 2023639) (lf 2023639)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 1153002877996924942) (lf 7158066364012550996100)) (node (lf 1026919682362613892) (lf 102263507550266) (lf 999920076709412932) (lf 1026919682362613892)) (node (lf 13490512069) (lf 8855274923874838855732) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280612) (lf 1022407284762116108) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887797121270128132100) (lf 3359035) (lf 7969849205141493235732) (lf 9887797121270128132100)) (node (lf 91277957943850287122137102) (lf 1144037459110920197) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192781) (lf 1008906378532257846) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958059) (lf 1130525562327777302) (lf 1958059) (lf 1958059))) (node (node (lf 14429659287) (lf 3228009) (lf 7010501426313609642016) (lf 14429659287)) (node (lf 101717107957927) (lf 1080966172666970156) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 8855446063959214129210) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445818463007429755056) (lf 1022435873809694758) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120957017735308) (lf 138547525812268) (lf 7231952435987167510576) (lf 120957017735308)) (node (lf 69823216672815) (lf 1144014369366392878) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321435) (lf 1135039055815114836) (lf 15101321435) (lf 15101321435)) (node (lf 17248985273) (lf 124809335406672) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1368199) (lf 3260687) (lf 1153009475066789902) (lf 1368199)) (node (lf 8486322021408760414342) (lf 1144016568860000314) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980291) (lf 1080962874132299828) (lf 13758980291) (lf 13758980291)) (node (lf 135805189808295) (lf 1022398488803180558) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473615) (lf 3260743) (lf 7231862349700968775702) (lf 3288473615)) (node (lf 1466419) (lf 1135039056553410672) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 9298140897932261146678) (lf 15101206673) (lf 15101206673)) (node (lf 7315497005) (lf 1022439171539320858) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972959257) (lf 3424627) (lf 7674674284960909033504) (lf 5972959257)) (node (lf 9076653868811560468630) (lf 131948912214060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 1035940071327039564) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023651) (lf 1022439173015715888) (lf 2023651) (lf 2023651))) (node (node (lf 12819062927) (lf 131948911902727) (lf 8191237171017337569328) (lf 12819062927)) (node (lf 1597507) (lf 1135019264605519918) (lf 1597507) (lf 1597507)) (node (lf 2089183) (lf 8855473100950141190230) (lf 2089183) (lf 2089183)) (node (lf 1040507) (lf 127558584336488) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384581) (lf 3244315) (lf 990910674807488526) (lf 1384581)) (node (lf 12416524455) (lf 125351037140999) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082829) (lf 9298167918430513791028) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404901) (lf 1022405086275698708) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14027071633) (lf 3424599) (lf 990910675344359446) (lf 14027071633)) (node (lf 12550824083) (lf 126450682675244) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 9372080996614564446262) (lf 14698602707) (lf 14698602707)) (node (lf 1974511) (lf 1022435873407041568) (lf 1974511) (lf 1974511))) (node (node (lf 1270064574753816586) (lf 3408255) (lf 1044956070567280672) (lf 1270064574753816586)) (node (lf 4228341787) (lf 1035951066443415596) (lf 4228341787) (lf 4228341787)) (node (lf 12765696389844703002698) (lf 8412724216084984234060) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 7852433461) (lf 140754334187576) (lf 7852433461) (lf 7852433461))) (node (node (lf 1297089471455625232) (lf 1026919680013271092) (lf 990896383974686776) (lf 1297089471455625232)) (node (lf 125907571876035) (lf 1080983764853276718) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345490641) (lf 9298194960918998990938) (lf 141302345490641) (lf 141302345490641)) (node (lf 69826438225983) (lf 6493920523659648335884) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 1204357) (lf 141304224686305) (lf 1153018271025725452) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1026920779524898870) (lf 1153040264614051902) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 8412535051706494795828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827491) (lf 9298240003512342544486) (lf 827491) (lf 827491))) (node (node (lf 11476770955) (lf 3359023) (lf 8560009907512451268628) (lf 11476770955)) (node (lf 26941055082509) (lf 1135026961187028999) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966988943) (lf 9371783759039157452854) (lf 14966988943) (lf 14966988943)) (node (lf 909355) (lf 1022407285433204758) (lf 909355) (lf 909355))) (node (node (lf 10182981044251920580612) (lf 3514795) (lf 1153018271965249562) (lf 10182981044251920580612)) (node (lf 31339772796967) (lf 1026920777309929516) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641372183) (lf 8486466146488078221370) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057856689) (lf 124809335046180) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805797005) (lf 119855827861548) (lf 8191183122324250886182) (lf 10805797005)) (node (lf 1024045) (lf 1135006070465789998) (lf 1024045) (lf 1024045)) (node (lf 16980353243) (lf 1135026961187029076) (lf 16980353243) (lf 16980353243)) (node (lf 17114783927) (lf 1044959921273897028) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 565253) (lf 3260681) (lf 7010438366023221690382) (lf 565253)) (node (lf 56628540153895) (lf 981886982408585274) (lf 990910679236673616) (lf 56628540153895)) (node (lf 14027399365) (lf 7896125296833490157620) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229124) (lf 1022421578413490188) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13758505101) (lf 3350935) (lf 140752253517844) (lf 13758505101)) (node (lf 62125695688749) (lf 1035953267681312868) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192721) (lf 1144014369366638646) (lf 62128917192721) (lf 62128917192721)) (node (lf 1663147) (lf 1130491477735243802) (lf 1663147) (lf 1663147))) (node (node (lf 118209782145171) (lf 3391851) (lf 6789149504627947126816) (lf 118209782145171)) (node (lf 135802505339063) (lf 963882476215304236) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 8855464078357723643962) (lf 135804653068487) (lf 135804653068487)) (node (lf 958515) (lf 1044959919260631078) (lf 958515) (lf 958515))) (node (node (lf 10805797007) (lf 139647037456428) (lf 8191183127821809025072) (lf 10805797007)) (node (lf 139650796044470) (lf 981886979388424238) (lf 139650796044470) (lf 139650796044470)) (node (lf 17114603743) (lf 8412697199984778100822) (lf 17114603743) (lf 17114603743)) (node (lf 17248887001) (lf 1130531063778312272) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 598023) (lf 3227925) (lf 7674638246268285353998) (lf 598023)) (node (lf 2751782949) (lf 112155823800327) (lf 2751782949) (lf 2751782949)) (node (lf 1794251) (lf 8265105214304626065460) (lf 1794251) (lf 1794251)) (node (lf 9076843046387410583718) (lf 1022408384407977998) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 3457357) (lf 1153012774138593302) (lf 5435957261)) (node (lf 3557187603) (lf 1144052852743716988) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353741) (lf 8855446061760190873654) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980484325) (lf 1022407286104293408) (lf 16980484325) (lf 16980484325))) (node (node (lf 14563877015) (lf 3449251) (lf 990896382364074016) (lf 14563877015)) (node (lf 3825655849) (lf 1008923970718318636) (lf 3825655849) (lf 3825655849)) (node (lf 12691792317210438565912) (lf 8043744298613848326220) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2056403) (lf 140749300523056) (lf 2056403) (lf 2056403))) (node (node (lf 14966513807) (lf 139646903238702) (lf 7969930285327948841008) (lf 14966513807)) (node (lf 13624713411) (lf 125351037141038) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 9372026971011221946454) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089211) (lf 1130531064717836382) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646737) (lf 3244321) (lf 140752253468686) (lf 1646737)) (node (lf 15637749925) (lf 139647037456468) (lf 15637749925) (lf 15637749925)) (node (lf 130306960662733) (lf 9371972909123995729972) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638257865) (lf 1022413882368851988) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812111379) (lf 3211609) (lf 140752253534230) (lf 1812111379)) (node (lf 3825639461) (lf 819754091852234796) (lf 3825639461) (lf 3825639461)) (node (lf 14698569875) (lf 8265060181606887161914) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 1022439171941974048) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 3539327) (lf 7010555471708161441828) (lf 1269907)) (node (lf 94905178124557991190806554) (lf 1035953265466703916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 9371954907919625748556) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549861) (lf 1130517868430622782) (lf 16980549861) (lf 16980549861))) (node (node (lf 15100813465) (lf 1035926877187244039) (lf 990906279579484216) (lf 15100813465)) (node (lf 8412634141899923931268) (lf 1080987063388209198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345474265) (lf 9372081016405773746266) (lf 141302345474265) (lf 141302345474265)) (node (lf 14093884496544365527102) (lf 990874390789013516) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 155655) (lf 9445881521099734106334) (lf 990879888347234316) (lf 155655)) (node (lf 2617548835) (lf 1135006070465789957) (lf 7674728344649111994430) (lf 2617548835)) (node (lf 12027664485213765386246) (lf 1144039658134208558) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 141302345441489) (lf 9298194964217533874272) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1138699) (lf 3227941) (lf 7010438369321756573716) (lf 1138699)) (node (lf 3154485291) (lf 1135024762902249558) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 9372026952319524274228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241481) (lf 1130511268542185492) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161191059) (lf 3391835) (lf 8560009910810986151962) (lf 14161191059)) (node (lf 101716973740181) (lf 1008905279020367916) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544182333624451366932) (lf 9371864826031473524794) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 111225344864161882050265136) (lf 140754333990944) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12550627467) (lf 8925855788) (lf 8560081973902582349860) (lf 12550627467)) (node (lf 1126004372998013082) (lf 1135033558256893996) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610245066955) (lf 9371981929517390020684) (lf 122610245066955) (lf 122610245066955)) (node (lf 8523800663) (lf 1130525565012131902) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597575) (lf 3195139) (lf 990900779068473356) (lf 1597575)) (node (lf 99517145063587) (lf 1135007170716205110) (lf 1153049060707205182) (lf 99517145063587)) (node (lf 7047028807) (lf 7527109350565335220276) (lf 7047028807) (lf 7047028807)) (node (lf 1892579) (lf 1022395190134030348) (lf 1892579) (lf 1892579))) (node (node (lf 13624369291) (lf 3309873) (lf 7010510426915794632724) (lf 13624369291)) (node (lf 34637904994343) (lf 1026943869403299936) (lf 34637904994343) (lf 34637904994343)) (node (lf 999913480043151502) (lf 8412634131997808754742) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1941731) (lf 1022424877619511318) (lf 1941731) (lf 1941731))) (node (node (lf 1237015) (lf 3506533) (lf 990906277566218266) (lf 1237015)) (node (lf 30239992635415) (lf 918836583665713196) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 8412697184591615311930) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132506789224625) (lf 1022413883576811558) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805747853) (lf 125353251864620) (lf 1153029267886997542) (lf 10805747853)) (node (lf 8523341883) (lf 963870381587218478) (lf 8523341883) (lf 8523341883)) (node (lf 1135030266232520908) (lf 1135030259721961556) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17249001689) (lf 124809335324742) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1105927) (lf 3244301) (lf 1153003977508569102) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 1080966174076698682) (lf 1153043564356943952) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 8855355988668131672116) (lf 15638143177) (lf 15638143177)) (node (lf 57731273252903) (lf 1022435872064864268) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1215997189231337478) (lf 3178821) (lf 990876590483390486) (lf 1215997189231337478)) (node (lf 91882494582086001678942224) (lf 1080990363466727526) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027432137) (lf 8855401025763917086774) (lf 14027432137) (lf 14027432137)) (node (lf 7584194637) (lf 1130507970409906202) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214797335) (lf 3441009) (lf 7231916398394055458848) (lf 2214797335)) (node (lf 135802505322647) (lf 1080976068271767596) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 9371981919621785370682) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 111830139851395718072385586) (lf 855780692867924016) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14966595735) (lf 102263507337262) (lf 990896383437815856) (lf 14966595735)) (node (lf 4228325409) (lf 1135009369000722478) (lf 4228325409) (lf 4228325409)) (node (lf 14967070935) (lf 8855446079352376918102) (lf 14967070935) (lf 14967070935)) (node (lf 1153056760913526968) (lf 1022439175700070488) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 79791760605869320014184452) (lf 3211543) (lf 990896381156114446) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 1080976069815566412) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921925) (lf 8412697181293080428596) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454243881) (lf 1022431474152505358) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10805715087) (lf 3260753) (lf 7969849206241004863510) (lf 10805715087)) (node (lf 12550840499) (lf 102258474074156) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609772716176) (lf 9298185933928534933558) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523751535) (lf 1130504672277626912) (lf 8523751535) (lf 8523751535))) (node (node (lf 14563942553) (lf 3416479) (lf 990906277968871456) (lf 14563942553)) (node (lf 12416639157) (lf 1008926169741606956) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 9371909871923351961676) (lf 14564384969) (lf 14564384969)) (node (lf 9224480056518695862450) (lf 1022431476971077688) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 999903581619568790) (lf 837768495797583924) (lf 8191327243009885143088) (lf 999903581619568790)) (node (lf 1613893) (lf 1008923970718318638) (lf 1613893) (lf 1613893)) (node (lf 1585320401054597152) (lf 9298167939321234718810) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 9445872513900345131228) (lf 5903597691702104670220) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 286731) (lf 17249067261) (lf 990883186882166796) (lf 286731)) (node (lf 12013838499) (lf 1144013270325116980) (lf 990900782423916606) (lf 12013838499)) (node (lf 14430052551) (lf 1135039055815114798) (lf 14430052551) (lf 14430052551)) (node (lf 9445746397716005191888) (lf 9372081019704308629600) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 5033271307) (lf 3162407) (lf 8559964871516177481748) (lf 5033271307)) (node (lf 3154468875) (lf 1008926172358901850) (lf 3154468875) (lf 3154468875)) (node (lf 8707854107422429315212) (lf 7896044233139708969014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855486620552901755048) (lf 1130525562193559572) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013756563) (lf 3162463) (lf 7010510430214329516058) (lf 12013756563)) (node (lf 828761849185206420) (lf 1144013269854748716) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1761367) (lf 1035930175722389562) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 1022421580024102948) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698111123) (lf 102263507337260) (lf 140752253648932) (lf 14698111123)) (node (lf 483373) (lf 1144052852273938476) (lf 483373) (lf 483373)) (node (lf 9224371956933029609626) (lf 1008923970718318676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986667575) (lf 140754334236734) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335443) (lf 3482023) (lf 140752253452300) (lf 1335443)) (node (lf 1026913085091496068) (lf 918836587491065914) (lf 990906280384790596) (lf 1026913085091496068)) (node (lf 5973352521) (lf 8264979113515059462196) (lf 5973352521) (lf 5973352521)) (node (lf 57731139018789) (lf 1022401787203895308) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887652990688889487364) (lf 3473719) (lf 1153018271562596372) (lf 9887652990688889487364)) (node (lf 91276186993368266130636814) (lf 1080987064931844192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978770662473870) (lf 9371864823832450269238) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958115) (lf 1022435872735952918) (lf 1958115) (lf 1958115))) (node (node (lf 10256777044238889312262) (lf 3539303) (lf 1153040262198132762) (lf 10256777044238889312262)) (node (lf 93696104730989123407757334) (lf 1008908577555300396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881991) (lf 9371927876426256826426) (lf 122610110881991) (lf 122610110881991)) (node (lf 8892402629997261095088) (lf 1022425978204897318) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 87971266199692) (lf 131948911886343) (lf 140752253665318) (lf 87971266199692)) (node (lf 34638576148527) (lf 1035927976698888238) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701911) (lf 1080990361923141716) (lf 69825498701911) (lf 69825498701911)) (node (lf 16577667257) (lf 140754334302278) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 581639) (lf 3162383) (lf 7674566188674247294990) (lf 581639)) (node (lf 127005875298467) (lf 1135009369000722439) (lf 140752388325470) (lf 127005875298467)) (node (lf 6107521091) (lf 1008905279020630068) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563297027211302) (lf 1044959917515800588) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1187857) (lf 3162439) (lf 7969714098252183502870) (lf 1187857)) (node (lf 16107577488) (lf 1144040758115811430) (lf 16107577488) (lf 16107577488)) (node (lf 15101206729) (lf 8412697182392592056374) (lf 15101206729) (lf 15101206729)) (node (lf 7315693613) (lf 1130517866014703642) (lf 7315693613) (lf 7315693613))) (node (node (lf 3825410069) (lf 3539313) (lf 8191147090228696973344) (lf 3825410069)) (node (lf 9076653869361651925142) (lf 119852807913516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 963882476215369804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 972874283179769904) (lf 2007251) (lf 2007251))) (node (node (lf 10403111055) (lf 117656804573230) (lf 7674728336952530599984) (lf 10403111055)) (node (lf 401441) (lf 981896874993221678) (lf 401441) (lf 401441)) (node (lf 17114587351) (lf 8855464093750886432854) (lf 17114587351) (lf 17114587351)) (node (lf 1153055660596461752) (lf 140754334449752) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1384583) (lf 3326231) (lf 990906276760911886) (lf 1384583)) (node (lf 7046897705) (lf 117656804573268) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386436) (lf 8412724202890844700724) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13282128667113555558440) (lf 1044959917650018318) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11879456909) (lf 3473749) (lf 8560172038198548529174) (lf 11879456909)) (node (lf 12282388643) (lf 119852807602220) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 9371981917422762115126) (lf 6107619411) (lf 6107619411)) (node (lf 8523735087) (lf 1022425977802244128) (lf 8523735087) (lf 8523735087))) (node (node (lf 50031738707987) (lf 3539325) (lf 8560262115688654241824) (lf 50031738707987)) (node (lf 12416622745) (lf 1135026961187029036) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 8855419052257054507084) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566517) (lf 1130525564609478712) (lf 8389566517) (lf 8389566517))) (node (node (lf 1318945) (lf 98961684070407) (lf 140752253747248) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1144031961552699438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212065) (lf 9298185953719744233562) (lf 123710025212065) (lf 123710025212065)) (node (lf 1139548161054703836) (lf 1152999579327774732) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 548899) (lf 17249067233) (lf 7674638245168773726220) (lf 548899)) (node (lf 55528357437477) (lf 837769595309211702) (lf 1153035866567475262) (lf 55528357437477)) (node (lf 15503777987) (lf 819754093865517108) (lf 15503777987) (lf 15503777987)) (node (lf 9445746397715736690848) (lf 9298240002412830916708) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 5033385995) (lf 3375405) (lf 8559982885914686996500) (lf 5033385995)) (node (lf 24741897609229) (lf 1080983766396960858) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966988999) (lf 8486340043499488362550) (lf 14966988999) (lf 14966988999)) (node (lf 892971) (lf 1022401787874983958) (lf 892971) (lf 892971))) (node (node (lf 46732801122323) (lf 3440993) (lf 7969786158045244817434) (lf 46732801122323)) (node (lf 1098977826827436180) (lf 963870381587218476) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106488855) (lf 8043744288718243676218) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507191877809) (lf 1022431475628900388) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120409073868947) (lf 8926167084) (lf 990888686185218086) (lf 120409073868947)) (node (lf 8389091373) (lf 98961684070446) (lf 8389091373) (lf 8389091373)) (node (lf 15101305051) (lf 1144031961552699476) (lf 15101305051) (lf 15101305051)) (node (lf 2023607) (lf 1022435875822960708) (lf 2023607) (lf 2023607)))) (node (node (node (lf 106501) (lf 3178761) (lf 5682272792713718054926) (lf 106501)) (node (lf 1368103) (lf 102263641767994) (lf 140752253911108) (lf 1368103)) (node (lf 14027399367) (lf 9297996781644673400884) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076771388835266596) (lf 1022408384273760268) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887797121270329483268) (lf 3391803) (lf 990896381558767636) (lf 9887797121270329483268)) (node (lf 91277957943849737030778894) (lf 1144037459110920199) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750395921) (lf 1026920777310175286) (lf 53331750395921) (lf 53331750395921)) (node (lf 1859787) (lf 1044959918186889238) (lf 1859787) (lf 1859787))) (node (node (lf 118209782161559) (lf 3260777) (lf 990882088712699936) (lf 118209782161559)) (node (lf 101717107957911) (lf 1135009369000722476) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631495) (lf 9298167921729048674362) (lf 122609976631495) (lf 122609976631495)) (node (lf 974965) (lf 124809335062566) (lf 974965) (lf 974965))) (node (node (lf 120956615032972) (lf 139646432804869) (lf 7674674293757002055728) (lf 120956615032972)) (node (lf 12819325111) (lf 918836583665713198) (lf 12819325111) (lf 12819325111)) (node (lf 15101321435) (lf 1144046255204073556) (lf 15101321435) (lf 15101321435)) (node (lf 16443580633) (lf 1022439175163199568) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1630343) (lf 3326223) (lf 1153011674090078222) (lf 1630343)) (node (lf 1035927981128999046) (lf 1144016568389681159) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14698520779) (lf 1135006070466052148) (lf 14698520779) (lf 14698520779)) (node (lf 9076870068535266394310) (lf 1022399588314824718) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957263) (lf 3293511) (lf 7674584207470803320854) (lf 5435957263)) (node (lf 3691421747) (lf 1144046255673950320) (lf 3691421747) (lf 3691421747)) (node (lf 16174948497) (lf 9371927874227233570870) (lf 16174948497) (lf 16174948497)) (node (lf 16175177957) (lf 1130525562596212762) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268893333) (lf 3473779) (lf 990893083829141536) (lf 10268893333)) (node (lf 1515577) (lf 138546787287084) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 1080976068271833164) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023635) (lf 1044959919931719728) (lf 2023635) (lf 2023635))) (node (node (lf 14966546575) (lf 131950455947310) (lf 1153029268558086192) (lf 14966546575)) (node (lf 4765294659) (lf 1144026463994478638) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 9298194958719975735382) (lf 1843297) (lf 1843297)) (node (lf 1007707) (lf 17181728988) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646725) (lf 3277083) (lf 8560262105793049591822) (lf 1646725)) (node (lf 15637749927) (lf 131950455947348) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849485) (lf 9371954894725486215220) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638257893) (lf 1130491477332590612) (lf 15638257893) (lf 15638257893))) (node (node (lf 14027202705) (lf 3473751) (lf 8560262110191096102934) (lf 14027202705)) (node (lf 6863008549520194945170) (lf 131948911902764) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134467) (lf 918836584202731578) (lf 14430134467) (lf 14430134467)) (node (lf 17114718439) (lf 1130522264463933472) (lf 17114718439) (lf 17114718439))) (node (node (lf 1270064576834265106) (lf 3441023) (lf 140752253616160) (lf 1270064576834265106)) (node (lf 3959840795) (lf 1080987063388209196) (lf 3959840795) (lf 3959840795)) (node (lf 12765696389844703002650) (lf 8486511192379956658252) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2072821) (lf 1022424880303865918) (lf 2072821) (lf 2072821))) (node (node (lf 1319065) (lf 1026919677798285319) (lf 8191210153817619808312) (lf 1319065)) (node (lf 125907840311491) (lf 1135026961187029038) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 9371981937213971415130) (lf 123710025113761) (lf 123710025113761)) (node (lf 14093884496544902529118) (lf 7010429357724455305228) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1335429) (lf 17248952545) (lf 990893082486964236) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1035927978779656246) (lf 999920076306759742) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 8486322028001467220020) (lf 1646665) (lf 1646665)) (node (lf 843875) (lf 9372026979807314968678) (lf 843875) (lf 843875))) (node (node (lf 13624254603) (lf 3408175) (lf 6493992585651732906004) (lf 13624254603)) (node (lf 3288702989) (lf 1135026961925505114) (lf 3288702989) (lf 3288702989)) (node (lf 16040730767) (lf 918834385179476022) (lf 16040730767) (lf 16040730767)) (node (lf 811083) (lf 1022408384944848918) (lf 811083) (lf 811083))) (node (node (lf 83418980840614172431630340) (lf 3375461) (lf 1153022670011826202) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 1035927976698888236) (lf 34638441930791) (lf 34638441930791)) (node (lf 65427317907479) (lf 8855401027962940342330) (lf 65427317907479) (lf 65427317907479)) (node (lf 141303419347153) (lf 1022439172210409508) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14832378011) (lf 123151745122309) (lf 1153022670817132582) (lf 14832378011)) (node (lf 8389042221) (lf 1144013269854748718) (lf 8389042221) (lf 8389042221)) (node (lf 139103322218701) (lf 1144034160575987796) (lf 139103322218701) (lf 139103322218701)) (node (lf 16577781975) (lf 140752723673156) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1155205) (lf 3293449) (lf 7231799294908138962958) (lf 1155205)) (node (lf 30239724199971) (lf 1008908580172857402) (lf 8560262142076933308496) (lf 30239724199971)) (node (lf 14564270277) (lf 8043699249423435006004) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229092) (lf 1022424876948422668) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 918813498284261508) (lf 3473729) (lf 1153043560330412052) (lf 918813498284261508)) (node (lf 3288719401) (lf 1135032458745249797) (lf 3288719401) (lf 3288719401)) (node (lf 12396644407632368042000) (lf 8043744286519220420662) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9224444023323630321834) (lf 1022407285701640218) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14429905047) (lf 3457387) (lf 7010510433512864399392) (lf 14429905047)) (node (lf 101717107859607) (lf 981896874993221676) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 9298185936127558189114) (lf 122609976533143) (lf 122609976533143)) (node (lf 974947) (lf 140752723427366) (lf 974947) (lf 974947))) (node (node (lf 12819112091) (lf 98964972404782) (lf 1153022671488221232) (lf 12819112091)) (node (lf 516153) (lf 1008908577555300398) (lf 516153) (lf 516153)) (node (lf 1843423) (lf 8855419057754612645974) (lf 1843423) (lf 1843423)) (node (lf 17248886969) (lf 140752723771472) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 204817) (lf 3277077) (lf 7969786151448175050766) (lf 204817)) (node (lf 3288670247) (lf 963882479503720524) (lf 3288670247) (lf 3288670247)) (node (lf 1663115) (lf 8855401024664405458996) (lf 1663115) (lf 1663115)) (node (lf 9076870067985174806694) (lf 1022413881966198798) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 3490125) (lf 7010555464011580047382) (lf 3288604689)) (node (lf 3959873587) (lf 1144052852273938439) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556881) (lf 9298167919530025418806) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906676941) (lf 1022408385615937568) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805780629) (lf 3187075) (lf 1153025968949411872) (lf 10805780629)) (node (lf 3825655833) (lf 1026938369496236076) (lf 3825655833) (lf 3825655833)) (node (lf 12691760790363645214744) (lf 8265105227498765598796) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056371) (lf 140754334122032) (lf 2056371) (lf 2056371))) (node (node (lf 14966841495) (lf 139647037456430) (lf 990906279042613296) (lf 14966841495)) (node (lf 14161584323) (lf 131948912214062) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 9372081014206750490710) (lf 53332287299617) (lf 53332287299617)) (node (lf 2056411) (lf 140752723886174) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1384601) (lf 3277089) (lf 1153043559927758862) (lf 1384601)) (node (lf 12416589993) (lf 1008923973335646294) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301325) (lf 8855473082258443518004) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257833) (lf 1022418280415428628) (lf 15638257833) (lf 15638257833))) (node (node (lf 1812127763) (lf 3227993) (lf 1153043560464629782) (lf 1812127763)) (node (lf 3825639445) (lf 837768490630152236) (lf 3825639445) (lf 3825639445)) (node (lf 981902380672499858) (lf 8412634134196832010298) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129856913489) (lf 1130525562998865952) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269899) (lf 98965106622469) (lf 7231916400593078714404) (lf 1269899)) (node (lf 105015911276715) (lf 1080989262411497516) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350227) (lf 9298185946023162839116) (lf 122610379350227) (lf 122610379350227)) (node (lf 16980549813) (lf 972881979761164350) (lf 16980549813) (lf 16980549813))) (node (node (lf 15100813457) (lf 1035926879402246196) (lf 990910677626060856) (lf 15100813457)) (node (lf 1026930679425286276) (lf 1135030259721961518) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890961569) (lf 8855464099248444571744) (lf 123709890961569) (lf 123709890961569)) (node (lf 115457101795695841518534718) (lf 7010456379322219577356) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))))
set_option maxRecDepth 524288 in
private def p38159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f84528838f13694e563a986b10e961a2c395939388861f129c8c0f501094e363f0938d073a4e3e1c88b30a71b1f8469f838f17014e2e3a987e10e964e249c587c91eea059c1e68f06a7171a041b7938b1a7e0e3463d538b86de1a04618c39b072230c29c4c7530e961f140b487c6a70f21144b088669b7b16b46de4a938b4e3f62548ca9315220212551caa3154e02129c2c067043e4e0e4428838907b20f408e894110bd4e0603384c526ff20ec4ad88e4a6fb09fc164488792b6221a9bdcac3158a02129bcc0eb01094dde2df8616a6eb05a40425373a4ca1db434a87e4a6e30bd41799310a6df1f743cc86f710114db63ec83b112354a3e947890491eb257447a536b8aa6492a9b4c16904fe03dc04248bb918622ea9b3c8af26cb252c49653638306079a9b0c2bb05654d7e20d8656a6bb13bc2d58574a6b7020c169535992ce24529abc7850dd61fda9aac6b70ec216429a9c6630e094d4626584a8a69f114c243534d888202129a5c7e124b20e2492d82f305ea4c529a4c1f502e621e4438c95f10e14b2e9658066a4b31f8435e8291052649629a3c4ef0a454d1636d872a906b1b9c41a53438dce1fda9a0c93f0d454cfe3798806a67b1e6c40353138fc21d9417982f52626164a416c82d12c94bde3eb844d0da24bda983c2cb23d920d63eb8907106a4c1a99dc181266520d648287f7106a1cdc4b187e4a67325cc48253078fae15e42bb869b260d1ff63ea87fca50b24542f249718fc24a1248dc7890ff5241e3e9897112ea20d44168963120e4ce2418c83112354ce62bc85770d2a1cec3f253378dce1e243fb52df8fc20bb496f53358aa6148a999c7e105da0edc1c253318fc20ee4406532f81960b22167c28105910b2e167807b05954cb606084aaa6571f840ca93028a9b1e8c09f83548a8f15343ab85468ff31bbc3ea8789076a1fe2994c45f08b600d2993c7d50fca4b54992c7d50f0a1bac3fc464f8c3e193a991c6270df2106c3cf865ea64309dc138863ea63f49a43fb493b906a24ec351531d8b76185a49ec6a3056224f44b3889ea637189c3158252921b20c448653198fc21fba98bc967120d4c56231931388c200d2988c45908aa00d2987c7f7251b4a34483530d8d9225c441a894326170b143825309a5ca25da983c7410fed4c16314862b00694c0e27a85c70b2523764a588dca60306340c88034a5ff1c1497ec96512ce2512412c825109e030a197c35f065e051c1e952fba4be250a97cc6c925c61c1444e897312854bde4ba882d120e25c441a89630fca1cec2ba52f58dce4bce3ea87f8a5e30b1438452ef8c4a1df436e863ea5db12c4975c0c109514ba63d1813f069d4b5696a8970914b1d942a7483390662292417c7d5105d4b9e45092e592ba24aa971c287057a0ac2933d2670d4523de496894b11ed4b8607782d0905f0a1c1d6882e91471ffc96882b0905f1ffc4bc882f11460aec15852df876e0e0a96ec4eb0a411fde3ea87f6a5b724144b988daa5b30a3416082b0a5af241496ac97312c54b4e4a588a2a5a3228c4a58978a59f040409252cd80aa0942965c94110794b260218271041608c218cc33b06e10c3e187875106314b1e02a827304a14b1642d817992c221ea0bbc179001a05da961c107020a1d9a960c005000e05ca8b7c2e7070545a6172834ea2cb45a48b7843122c945a6219842f22d14afe0208161010914f6328843b0a794af6105822ea5771dec18952b98702084414a44a189424adc20e849707b6121a95bc435086e121a95ac6f92567114c35f513384c609a4899453d80aa14f2958c05504ea0212957c4570d7d14f612a8033083914de29e85370ecd4ab639184e6a557015c21d8084a553189c3ee87990ecd4a9e1b892a58ef60c5a951c1a7062d22164b08884a53f09c494f52a1801e000410e86cf04414a7e02a820b04a94a7600880050002019c2038837119f257c46744d989b2021294dc7db0dba1df43f45299888a021294bc0790add4a5627585530a414a4e0c78193006922d64b988b4a4f31f5416f878906fa49e43fc5291a5021782947c97312254a364168974a4af495c2c9528b882a00d293bc61d0ee61b3c93b5289827e15226f9c2e7062d31fe48284ed07da20d44758504970b2e141ce8e1d18fe37cc92ec59d03061f6c2e5845d0b1d360e2a985e098ff2e141ce8e1d1c3e1f542d68c7f1b06241c416897524ba0e8493987fca4bb360c483882d12ea1f6c92e838f1a854a1e312863ca50b0e141c387510d5a1fba936c86912b6214a92ec7d524ba06041c24daf8fbe49b26c1c7d50b3a37cc2d68daf1b05230641988c0a50710fc3e25281a4be244a6c1c59d0b4a37cc6c1844d0ae931fe63f8b84a4ff0fdc01a527d8fbe13d42e1845d0b1549ee3ef84f50b8611742c9527992ea22de4b388b6a4ef086c31b52758faa24144838835105a258c4ba87e50d221fda939c6ef181149c6427895f11c149be3ea87fb12ea20b4483844d0daa49ac3a28574a4db117427a8592a4d71f5437782870ff249a6351897524cf259c49e52658fae498e2768574a4c30f6c21a877907fd497e4b989709b5f13b46d7525d85da33ac3c487fb076a302263fc38f07320e746a18c7f1c3a1f84173877f0fde1ab40c08388a4b716443b28388a4b3164492bc4fb09fa00d292ac79d1019494e03c807f05a5) (ReplayFast.packedGroup 6 0x4ffe3a687550f894ff63eb87d91a594f8e3bc86250c7e1f1c13d93e2a7f71de434087c4a7f31f5c3ea8dfca6bf1e5437a86270cf24d7a9fbc0570a8d4fd630e861f1c254fce90283d122f14fc63c287871bad4a262dd9288a7df41a415491a4a79f0dac9e7463d8ef24a0c31e53ed826e4f429f5c7950a921d3c3e453e98dde1bac60547cfa2c218bc89b47cd8f9a1d243e753e788be033405453bf8ad64efa9f2c15d02b61f229f1c7c50f8e05a41b853e18dea4f7622984aaa7a315a42a353cf86d202129e5c7970d1a0da43e353c780de009411853b380a601541aa53598dea132c3984f138dea4eca729c79706d604cc1a749f58dea1a2c268872a927f187c376878d127d25969ac8964927f0904326492d8e9e14b43e4492ba5ce0ac244cc627279509463c88f1280d3252c44c401f9256139400f8069278e1d54128892d1e2624fc9c18f8c925b1d549e783bc84a33c944fa406992564f1c1ce93df1315007e49584e5278e4f4449687f100d2007c03a938313ea3c9412883bd279646947298391138d394e1c88a43048228524fac39113c924b69e880450fa201a400f807527ba09449e5892d07560eb44e0492d80d201d400f8251125a4f7c4df492d925a4f7c4fd492d8dde1e149928979129624b49ef89f513c2090472953df8082010c9ea53dd9e4a4f6e1ce898aa7a34f6c9e8893ea7b74f5c3c883b91e254f66020804327aa27829ebc0410086283c9eac77b1be54f4e4388172a7a31e449e7c5d5267d4f361cc8986a79719e43c98e86a78f0e6c49553c18dea134c39853958cf21bc4396538b89de16c42bb5383875a0e9c4e353678b621fda549c5031525498e2958766a2f70bdc3b34f4194123c963bd926293b34d9c9bf492b925601d40348f410cf2007c12989d91596010c75c8a090ef6498c512824122f53ae61cc89b292573d0433c8acb13b21bb433080450fa22b0430e84e51e4a3ae4512878d04821934495895d114226cc720c2bb1c814dfe16b835906554b6e35a87309d733ae44ec807500d23d0433c801f04a62b2c3a487510ef61ee450492db144a09041ac919ea5b7282403a80691e8219e400f8253069a0edc1c68a4c9d733ae4931c04100860b949314f25875a3c943c88adc913b25cc44e526386ce0c527ecc25d1e793ebe9e080669f43019c9e080b69eeb1bd4269872a9d73282402287d11d722b027a0c07300ea0b2437a872c9e4b0e841d68add1e271bcc4044eb9843626ca743c6f10cb1394e30e8043008a45ec326862f234d390614382b0920b24144b989130bc12ac696d846e94cb1e542b287c48fa318943bc86810c791a8e03a82c889cb4e2c79284e50fa21a8c01f80450d76122c7298a688fa3139401f80451e4a19e49c587dd0d761f84365876b0fa2122c49f8e5314ca28bc1d39326927f0e4452a47d1a716139479286a3899619e430e87df0fba1f443f08eb90d9a390454d8add149a2b2c4d9844d05121bac351893f1296242c269844d156216b49318a789c831f847208e86924b252c4924eb9945e29a41cb89929d0f28d41cb89969c83010401f8043008a1d7c3a583ed1c823a1c78982a106060c5c4c54e539f823e842368e52904b01244124e9587663df2325c6eb0c9520ee4ad883b00cd220647481f5117a2202427c4c3108b4dfc03344e58e961d4c9ca8f250d1a1ac4272873127163d049e386790dfa3c1c42287c3109d23fe033938304392396491895d12d1213e1e68f74908b3f043a58753278e3c1c07087c91f9e10bc0aa85df0986239447088e312b6257c4b088ff109e21142b185610a1e3ae420e83db1f4200f41f685031d2a3f6495f81ad01d2394c739808901613ae67d7804f0a2e3ae40ad808501de03a47298e730112030a9e4c15b01094ea69d48560a78f4e349c487c8a78b23ec432c95f10c94efe2b68084a71305949c44f418d621aec7f2495392ce254c3a344e59e4a4e5427287530e964efc3e487270d1a3d7c7a0808502ca0dac9e28f06907b20f403353a783ea4e9c43453c58fba1f841de83c91f1d3d067e78f5f0eba1d4c029805100aa015c75c8e731e823ebc2a582a90a2e273a549d3c5023a23f442dc96110b513962728a92a78b10ac2b153c380ce02bc9e0d39b10714efe39387c3277e03d47ba93c11ebd4efe3e187270d1a3dd47af93bf010a059c9e0c3d11e0d4efe028805500a61d4c3af83511eea3d7c75c8e731e820c8c15489c4a77b03ec0954a9389c21f7c54953bb9c1e379c2d88dc882f305e442253b989ca02129cec3a727394ede6a693b5874633d2456c95d11594ece26b8730a7631dcc4aac95d12aa1d1a9d7c95b11fd4eb643c93ab92be213a9d4c8ff274f256c43e53a5874e0eac64d48f791ee4e8e59b8399186d23de1c7838d16191e2e3c5852111ee192a9d0cd4d273f0e3c5c7539d874a304a9cdc96110894e5e09f8350a71b059c9c4c0f301093f96028805709513c969c593950eb61d4c358874b0e5a1cac3e3938904fe03dc7f28f25010a4ac402b8659271a2b327f2d3971e4b010c0228fe51e4a18bc7d05399872e0e544c5539781ee1d2c3a987c704fe4e2404292b10d621d6c3a9865900ae1f849c6839114894e367f28f410c8e3eba9c5d3950eb61d4c358874b27164e34340872d0e5618f43e3827f01ee011404293970fc20e741c88990a72f)) (q (ReplayFast.packedGroup 6 0x52d63c9865e9bab1e343c78dd4a9670b9c1c454b184820ac2a57c6d3168d52b6984893ea957187c3c68954a9530b9c1c254a785260e1aa52c6610cb1528e42e811aa94320ec429533589d64cd2a4fc27504ad527603c84e6a9370b9c189549990b620daa4bc76d283e4b5c4b954958d2a1f92a49c18b269552462758504a91f1e1c2a987fb291b4a042f1548b88ae166c2c8548985ce1d9a422c8450981521e486897b0ff552163f18820a90725d441687e4a9031b2c3b587e4a8ff16943f7546b89da51aaa3ec1650109519e3c99466a8f7106c25254798eda1e1c2a994710bc551de1ef83faa8eb1e6437b8806a4eb49d42ba86950d361f9496a87f6a8e71dd44aa546b8eda257c93a857512ea51aaa38c915122620b492f946f8fca1a443fb546da4be15d4a35c69b0fed51a633087c4a8cf19dc9905461921a15da990c6570cba1a94990946125995196107822ca8c723c44b65461841618faa2fc6cd0aa61dc4275945d87da1414237945b91ba23baa17c59f285d51662d187e6a8af09dc9665455850a1afaa29d3170ae951462d1860ea89f1f143bd8370a89b1db4a0f544b8dba1df43f3463d8d0e18f21fcc6df07f24a1aa19c6dd286551261f69372a88f135430b54458eee504aa21c2830d1d510613f8370a87f20e444a8242a7e74fcc8f852e38d9a4b8a9b9d37312e550f6264859f0c2950ee4ba931712e5257e98b882d12bd50e61f6855309d61dc42825437904e2142a1ac865105550ce3be9286a863168c3f5542f8dc21f9aa16c6ab0fcd50ae2648453094950a63c88806a84f113449b528fa51e178aa12c633284714144788926a84316743f3541f8da21f92a0ec6e10b321f9aa0dd2d70fc9506637d933ca8271b842d287e6a80311342ba53bd8df616f4403538b84f208d29c4c2810d1d4dce282935d91da24229a0c6d1264d4be627a858aa5c70fb431952898f2249e637d8806894f1acc253525b87b6107292bc90d0ae93e86411882a92e711349324967809e504a4b0c0371f41228e3ea88a28f17187c3c5495f8fa64dca4aec2bd25f1256e3ef92568c7b189431e482f8dde20ba250c057094125663f0925a92af0ec493c49518c3e50024a5c7a3251124b63ab892c9293012c9de464b8c3e192a4a0c27f271124e63ea938a926f1f5c9ae431982b60c6249ac6e925c5246e3ea891a8c671874319411b8072046a111c03b0445087e01d821e844300ec110421d807608721f8c03d07e10fbe01e83ee87e700f41f940b3806e02ca05ac037016902be01b80ae816300dc05840b7806e02da096c04b025904ae025812a8263012c098412f809604ba094c04b0251047e01c811e818b012406240c38092030a064c0490191031e02480c6848b01341224247809a091a121c04d0485089601d8224823b00e408e4409809e1022205c04f0815101e0278406881b013c20647fb8faa1fea326c61f0c9924864b38920907f25cc41f492992e624a2454c973115100664a0801891972504465488992822222424c941109124764a0893690ab250442a48e79282239a46ac94111a920a64ad882891a7256c49a489392b6224a434c95b10d121764ad885c9187256c469489b9186226a1ecc91d07b123e648e88f891e3247447848df923a237a491c94b268124464a5894891db257447648cd92ba248a45ec8bd1199240e45e890291d322f447448d9917a2362487c9111271229e48888a6912b244444a488b9222222a413c961104d23264b088c890e72584439482392be208a462c95f121d223e4af888e8e8f25643a3484192ae1d1a41fc9510e8d0f6646283d880cf21040334839907e019a41bc83900cd20ae41b8066803320ac00c482990520062413c82700310df63ec837c8fcb1f4c3f247ff8faa1ffa2bcc7d70af115f63eb857c8aeb1f5c2ba45778fae15da2bdc7d70af518d630e86348c6f187431b42518fba0942743c6271d0d4f8626593e0a6b31b6c9ac44e58fb6139299fc7dd267d4cf63ee933ca82f09c496653218c4a4c82967c041259d4c0e3ef9302a2df1f848b752bd84e24af295cc0a5257114f613b853c84a70154129425580aa095212cc05504b1107602b841c90171f7440548098fba2022403c7dd100d20363ee880ca4ab1f7492a425780aa095a117c043045d163e3ef858e8b1b1f7c2c6438b8fc20e2a2c9c7df0b25162e3ef858a8b231f7c2c847eb8fb61faa1f2c62907c9197e313865e8283014c0a040bf807e02fa092c041024918fe312863e8c831894320465d8c4e197232dc6270cb5196631386588caf189c32b422d808608b211ac043046908c602182308467010c11943fd808a0ff21fdc04507f51006022840087ff01141ff4403808a100a1c1c7e107050e163f08384870f1f841c343898fc20e22321c6250c851fbe3ed87ee8fdb1f6c3f647e98fb61fa23f3c7db0fcd4ff63e993fca7f31f4c9fc53c780864f1a3e8c6d70fa14d563ef9354a637015498d5261808a4982806c29f05364032411c8230031504e0719412a82b17cc2b754138846213aa08c0670236216c41c540fa81e0b041628af8a81f303c15d8b8aa81b107431483e10ecd502e3b381130151502635c829305221d9ca03c4f709f200d2054c6b901512a4e0a8803d152502a635b80a9260950161a681df06a1500e0dc81b3013602faa00c6eb0c99) (q (ReplayFast.packedGroup 6 0x3bc07b848aac331ea43da8766a697062c2cd934aac2f014c02881ecac2b0654b09d3132c230654b07838aa6271d94989560f8d7a0a44149895aac1b0fb4319560b8f124bcab04c4570b15581e13d8234abcf07641c4539591324e54b0282732bcd581637886790e55580e42a88768e6b1b64a6747338e6a1a9439956018db6137439545898eca15fc2c49259071557fe96b857aabfb1bec2ea9330910709a444153138b26118c98955fb88361e7c2a253678f0e4d9aafcc5892695536e3cb87e129b557de92f9356abeb0654a8e55f384a60d32af8c8110fd157be1d592f2abdb198c372930aabd709e416455e98ba204fc2a355e781ee0b22985c6c92615511e0ff9446abcb51dc1fd83db0a89578e492890a8c6718cc23795e191be249a941c40308824a0aaefc4410805577633b87caabb70b943b355d984164b32aebc4c9269d57563ac8310924324844a255d3a4be4bcaae8c2eb02420c4aae7c6630c6557363ab87caa2d31e5c1b39168ab974bec3fb55c98c8e4942ae3c1630add53163f094c4ab8b1db43f255c3970a3812ae0c3bb028156fe27380eb095d56f6085810d2b771edc3d58766ab730ab412155b78602087295ad2b5083956d60a095b3821a042c3b355b1880e56a646c8856892356a441544898d4a1acc245448589221aac2444477890a11dc35f488181c2220425f55af85e60a441c4558d88420f5c08e958d07dd56b63238244ab57038443e81f4a5670ffc1fd86df256556a643281288e3700dc06e882a8e1f1c6c38786beab4f0c2409255a58f02190a453c8d910dd12b608a83010a060c5462844a7894e12b2163c839114e0b1aad1c3ad074a0ea464e53858bbe4932441c04d0076081c9c28245111e220c4158669043d56861f788bd1099513e222844301060204a27559f81ee139aacec47f09cd566e1689599810601fc2b7559786a6139aacac1290026090aac9c2cb23dd5646168827f05021f329eec6fb27b9563e35286b30919563645e8862ab1747bc0d490aea70b00ec3328663270956260488824847708ec333895ca5ff1b1497f55878dfa0b2aac2c4271075560e172955e914b1e8c09f88a50a9911d63bf87ee86a711d424086be86970d4c3ac834aab030a0439382ccaaff4d94420552b81ca54aa087c10f0ecd55f61078230911717ec2b743418ef218fa19bc341066e1d9a425c88b109555ee4438847015d55e631d83feaaef03f408e557590b60472ab9c0fb023a2164432894890c3222c43055718646081c123556b811255aaab7d39b10a153e608d94f9025555b604480c4aad7030cab38850aad303fc0ba812b10d221d2ab3d39b016155963b1875506a1547622e85cb0b254a2ea03951d0a8a04ec945556384f208c297fd2ff0fc9558613d822eaabf1e5c1a6555d828e54dc07f955b90a621a4095534d808a4d32aacc42f0bbe038442755578c76100a715c039006e38aaaa9c7e12a0e1f843ed95532aab30dc1c78b0caaa71f843ed955187320e3459b552b813202fa899c6f509961b6c899952aaa9f13d42a4554d9a3a0e446eb554b89fe1d9aaa4c5ad17c9551e27784eb1b3955161c8950aaa870e7459555418b5e16c46f0553f8d224bcaa9ec8e50c6544ce37a84cb08a644cca9884aaa267078426586f50db61efc39788032266114ca9e84530952174492d9529091554f613f88992a7a4b341de82110fc21afaa9ec33d06723a1aa9dc0ff025154e606a80d3229154de04880c2aa6b038406b904caa0b21a40945501807200f401d90a2a2671efc26586db0dea1cbc13f932f0dea132c36d872f0c4e540413f86250c5608bc26584530dea12a431387552a0a10d420f84ab08ca1bf48995533885e3eeaa98c27f265d54be7d28f350c8e3f2aa95c7bf0e5d54a6077937ca267077c0e6952922663bc47988f931e2e3eec7338155009a098c01e862f01a654b2899d52b1dbe3bb478091331dba3a6472c804d007a18bc0a580d72a5b20e44878672aa5703840aa85df11021302a94ce691f623e5c79a8fcb1d5e3bd402480d7007a098c0a38844aa4f3aac28a8fb6aa4b3ee428a8eacaa4713bc2758d9eaa434534a8fd1e50bbe477aa8ed4070a91546e3c293252612192aa8cc7590eca1522a8bc28d0565496e21a925aaa2b081c10e55138186024474b55118bbe2a4aa87ce9106063c826decdd31b7a3712a86c76b264d542e1c78b62aa13177c07d8a92aa0f0e741c8839b15fd54163148761083a174425581db0a91540e03e82c8aa030ce4a4f52818ffa4a042f254ff89d61422a7ec6f9049e197aa7dc11b29f3216c43354f78efe0b9c3f494f58d5a0e22a79c2d7295553c613492caa9df0e141c387590d6a2022a63c6cd298d53b61f084fea9d7113423954e998e637fc10d8b76a9cf50241c154cd8f2e5332a72c7870ff5538e3a0869b0ae953861ac82d7065953461b394d0a9bf25ec4b687fd0ff61a44a6ec7370fc9536e1768766a8d31544a3454cd8ef65332451c6ef1145536637c879f0836195aa6bc21b0ee618d2a6ac6a106f9534e37787fca9a30b9495d54cf8efe1fa2a66c3670f91532e1728367062152be36894aea99313b42bb54c787da18daa62c2e7281245baa61c7e525aa1feaa60d409071151ee37c947aa97f1b7ca5ec781250d519e3bc9466a9771a7c2ba54b98f22202aa5bc0990069) (ReplayFast.packedGroup 6 0x11b405856d5811602c2b69c79b0b9e5aeab68c147274e04aab67c28301095b3619f96cb84ea0dc2b64c6ab095d5b1e04480d101855b1634095858dae1cb2128c81504a10cf61eb851d080d0cce19e83330ecd1e763ce880a8617013cac2401d803a008c042401b80360084042430586160c143b356c38f2a1e4c20e52ad888a1804956430d824a0c1c1868766ad83496cb5fc6f90cb1027e0a69576813b027404f86be8a63110c0ae85310add55e62209578818b0ab4062562384e2588a41ec0391079127e1eb8647081103b601f80ed0109125624a849f0d7d5af6221860709cd5aee37d880ca833173ca0c56b987be1002b5bc6d71ee9212e28b812a816b02d44259514ad6b03f4180811aad670a7405956b18066105c1294839809a109c3238839112a091ab57c14701fe4e9c094529780fa4a5ab56c25d040e0882ab9c1452ae54b160fa92c502394a6607b9298ad57024406256a99c8a177c72356a7879a0f3c7a24f61879a0f0c7b056a59f02177c7bd56a381424c12aaec0d32ab95a861b38a74ad3f014c02a9564ac831894314840100e201ac53e8a6d15b22b1455c84e72c8159ee02981091e1b05fc9824e7facf63c341818e7ead3b034c733569b883e59e4b3956998e023bc2b4bce7502a23bd2b4ac46d01ba02dab49c2ff029e046ab48c14501f604a2b47c7550ec60d549d9813901515a363aa87630392070c1aa568b908e07c441d56779222242ab39d6731f3a10a47dd4fd9acee3f64790568986065452b43c155029a3a2ab42c33f04a95a0e06c9681811602baab1c6250c56558ab3fc0e301aa399ab3ec30318a159ee17f82fd1cf159e63008e72acef09a41318f08aceb00f401d8f10ace710c42168f9291ff081c47f567181b20384722566f89061002b36c853018559ae01c803d1d0959a607482d0accf0c2453a56659f76177c7e55663809a012472e4aa9809a2aa479e5639887258e27e3cfc71dea3bf42ec8ef09f8f3f1c7d885db1f6d3f1e2ef85dd1f8d5986435812aacbf1c9ca21565d81fa2a4ab2dc7011ea5596674085031eed595e06c808b015e05e60bc81f494eb18943158a74acab3d9c7b2846d1c75594e3178eecaca3051c095564f809e012c754564d8eaa1d842a584970a91592e06584aaac933be4b23cfb50bbe3f0ab22c6a10af5590e312862b04fa08c2a12c6cd07da5092b20c4b507da3e4ab1fcf9f0a063f32b1ec6250c520ffab1dc6250c4e510c9c489f6921f243c41c56398c4e18a4297841c93b31e341d4893f04822762b1bd39b015d58d67e68fbf0bbe3c12b19c4792c6310f41fe562d8cc63f8ab15cf211d220c047b85629887a03c423d84e6ac4b18943138dad1b6e198c6d956218c4a189c038806f0d1d56760e1834ea7273dc41e88f56955b3c343178f64955318943138aa51552198c5564e7381e256726d7c68b0e55064e3aa874d088a4e4a0c7c193031e4c1253ac27b046127de7828f7307a23d6a4f7cfa91f8e145c759498384e6094a431c28306e1150e3128627010201fc347453d8efa1fba209c6fb0baa49521f7c5b10b5a34621a1cd170b5e3492005c04b0016411a085c21305ed01760ae85330281002e085877b009a416c005833f20ca042c027906d259e40d402e907924c21de43db906b25920d0c840405da59e40d4026905b00160cfc832810b07de140c02e906a87df013482d89ef0602415c3bc92c880bb042c027926120d9002e085804f20da002c930906a801727dc81a8413009e41b429e853320f214fc83f850f0216013482d85031306002c4f7805d0a8618b496490570c5e0c0484087b920c9017602985db0bb24154839815901ea0214958827120ca0c0482b400b8a0641fc287800b000e016c02e82f90efe047c42f88631196240c1f7855b08ca175c2ed907d20aa169c0cf8dae93ef042c32ac77b259d194e1ed83fe8827013c836853d0a6641e429f907f0a1e042c026905b082610ec21b8435253e4204839906b20ae176431785430a0640d483e92cf03521e0430b8aa48a87002c02d805d0ab60fcc46589008a7b042c026905b009e41b429e90810a8641e432a80810106050401781010ca6095232ac54320f2013c836804d20b614f484086552c5a050232ac10b009e41b4018802f02021074329d035009e41b4026905b0ca61d243bd92610ef2588483590570a0618bc53a4543809e41b4026905b0a7a4204085815d028204043bd92610f761de481a906b20ca4b241a1d057060218bc4fb410b809a416c027906d1ce639c4085815d0a6610e41a18141006256cc32a841c8687014c1a48343067e1f1c328940c8a771174255410b8a864154026905b009e41b4b149625009a416c027906d1ce639c4b158031005e042c12a853b01061072b15c159009a416c027906d1ce639c40a0853b038a084c834825504e609d483183c520c958a6026962b20b5150e027906d1ce639c4b18853b2c52013c836804d2c4a416a29dc53b0a861d9ab18c04d20b658c4027906d0686084cb128254ac6309cc13a906307a24192b17c87b10b6046ab14c04d20b6013c836962b0a7a58a4b16c15b0f9958ae1a4833f0f9158a60a0853d005e1f34b13c27504a9589632886550f894b3e0ab92ceac47082c116562184624b2413e8658ac3f0bcc1488382a8af197ca2b8656ac3b190c13e9286ac37)))) (q (q (ReplayFast.packedGroup 6 0x386c36187710c3a2b8456e8c130dd20a1cbb985a127f237f46c684ed07da1134491893b11de247c2858637022a08546f9578f90365e361cc8b8eaef70d7c40d8e232f1a0b2c5c7839919121dec17382c518260a1cbbd836706224af41db9582aef7304c3bd82e71c3633d4bbd8e210c4e1e4ca44978f030256bc1c486ad0d6a515cbd2c6532bad5e3e70d8d8d2d725c42bc2c6a50d66121a1eec3dd08015c4e21f83feae230fb48e95611ac220e2293fc6e90e090d7ebc697911c460b2c1af51b98cee46d63c986589e8706e40779402912f1b7c943927f0c7d1406114803486bf2e3c16286c90ef22b8456e8adb15be18943169773030207ec9fc8dfd2b5e4ccc2768cf507323224173838918260a1435a86e92e221ab414985ed0bfa18042d08d8d089a3d0c280835706ba0d7c1888897042a505c15183cd015a452c7709149227610bcbc282412e113d0e0c082e707120a4c99987e1035a02fca95831300f207943d495b329820502280c77915c22b740d78121006a14043df83090c7d14066c68f43237214048da83f52e255c460d9914d079a0e648dd8c890f7e0c1c18483890d5a0d02808d61d2f1e0fea7a1c31320223d0c8db811508da248c477850a91375c4403348978dd2225c44d889d129e24d498582410cc238843c987caaf3318fc320843507b61b7c1fd5793af325e4c5c6578d902e5e32bd1c5a30fdd5e3640d978caf43058c092441980ae106401a579f8d66164abcec6631c41535e36186632bda2484a6b49299252250abcdc28105a55e6616282bb18215e5e276857aaf2b014c02881ea87c70f8c27f579385822beabc8c5a30a795e3eb0e8083088208b431f578da6765e22bc5c181070d584e0ca85b72c255e2667a83a9182549fe114927eac3b190cb0e822caf0f0eacb055453a6ce13bc2d8945312e95e1698597839276250abc0c28d05be0904457c32b05624b4c457577fa31a0a8481255d58e925752bbec6610e095dee37682c112555de606584a6a62b1b2c3b5863485d71d9417593150b255ca63749728aebb162c949858d0b1e13f423180348b1713ec230858a89bf00cc1f0975c89b3137c26c5777824206ca495c24112565db2bbad5af045d4d4e1609352aee7165ca49577183165dbe1768388a773060c2c944e389c64ee2bb6c663127d565e0789596a517174494554c18fc25302a73c7e129cd49a63ea9268a9071b14a4156e182a25b8205ac25d016920e61318838861b058418652c5829a4b12aacc1552ab1523e2d7948ea8131f84a04540d80ae5032a48c76d29215ca63629728ada303fcb6843ef828e07d21a1c3ef068508ee372823aabf315fcafc537389da4dcaa24c77128912576374895caebb1bdcbae560b8dce582ab82c15d2e095cee21e973aa723014c9c856b5829e5ad2bb5c0d72a6d5ace06d96b2aed3035c061449f885a127a425c14b10955a2612e9688aecf053408e556b81a255aaad6c2632b5956de13395b6a88f16fca2343d98c420f6229ac15d0a6908c613e82308a6317c4298551584ba5452ad3c1612b4d560e1b39582a9fb1e84a7e576581a255b2bb1c279045d54e606b9538aa6b038ca9a54af8d8a52ba4a8c78512a125260a289488c971e14325576184fe4b82a17c81b285d002e024800a8ca710d432944138776104abafc43f2c79139635484e4a82f082ca0b52bd80864af2baec79928ad49a630f92692649520ea41960aae730bacb9c5371a6224dc40c28388a67f1e4499f575b83f207dc042575982420c5ababc4570b36163abaad28d0ffd5d4e3d0865ea6eb09fc9ba575187fa00b405f574f84f208b229ac535028122ae4a988ab06555c1619f852d028115761fd970507fd15662ac80650ab95d363cf865cae97012c0a5883aa97b08b4a5e822eae93020ca81421f84c618bc103821eae8f17442a357458f26195aba1c6ab09555d062b28546aaaf1104aab42318c7608c2b9fc0c324e212fab9ec6b50d7a12bab9dc04501e211ec042802707f95c2e3ca854ea53303c4b8540a785024a62052c0a7014a1afaac0c0f72b015ce61748034ae6f03dc16657358dea114c36d86be832f256c0cb8034ae671b44226846ea72305649c8533f902a4cfaa44c7e129115cc617482eb26515cbe2d28474ae5b061cb95c18526095ca61608704a85f1ddca1757278e9e1d5c3e457258a8e1e544968544adc754dc07f96e2ae474eac43280c3001a04a2b90c6e905655c7e1db94a8ae3b187c372893a8a7b1b7429e56118d5a1fbaae7c6c32b9d16263b285892c215c6e36d82810e4e4d342434957851a255ab8cc5910382162a97cc5c725f15c5e0ba887110b15c560df81cd0b1d0cf6214833cae270fecb6d83dd09495c4647484beae1f4e6cb6a570d8dae18fab85c47b017d5c26487866e82235afc20e410f8222043ab83c08901a202c2b82c6df0c7d5c0e1038242ae0300f421492caadff10e404256fd8bbe07d2b7dc7af0f764b0a0bcc17901615be696589010ac15bde21e847b07f55bd623280b0ade75284a9b56f1a5965bbe43f81f4addb1ecc3d395b2a82b10e40b3852f28295bae23283faadd3214ca9b56e790d6235420356e5914e102ab71d26d025103b60b380ecadc3157caba88fcac5f58bc0fa56df88820ffab6ec43b0839528ea518852adb70f6c21a83faadb310fc2b756d781ba) (q (ReplayFast.packedGroup 6 0x164ac5cc6eb0c9d525698b882d292a5e5ac5bc6c3124562d613982ccb1671e8c27a813f0b8e1522bebc2ef2fad62c606981f4b15f134425258ad88ba172c2c74501b0b61402c55c43d094952c614382bb296162a627a85c50b254cae0c594b30d7a4caa2c8c18b0b3a0e2435e8590b14f062c93d58a588361e7c37c9456b1470eb4c4658a18dd649a2c4fd43b0ff562763cf94c0927b187c376824112794c3e9878972b1370fb4637586f921a25ca5fed86f16ee0aec5fe4c7598ea30bc1cd8d36b13342f49258503246d625e4aa9895a62e52eac49c6f509961cbac48c6c925e1623e2d8946aa90f16c4a438938b11b1bbc979588b8f423a1aae9d5d312c54c26984864eb10b621469c83ad177d31d61c8838d18e96226c448c7507322de2c44c39b073a2c1ab8fc1812e3d1106220963cb10f10ec2a35885874e0e94600588384e60b22c40c39130ff0e3c5bc587d831652a29adc07d26b549e62e49278b0f7174c405587983164962bd8c5cd07720654bd858778cea1cbac3ac5cd2eaf060cbab57c18db6132cbe05873899661c6229848aa4ab0eec2e99254b0df0b141608af0affb03ec0a297fca86b50d4095586d8baa5aea193c32712a9106620c9456a51f4a3ca64586b824e148a814d0292ad641d2c34c6f70cad49fe160927eb0cf10fc20158658962129ac31c911123161863be86dd0c85617e16086e90e11616e02280430c855f16312985a8a031404be2585d87726152c2dd48905ce13dca6097c5030e08a4a0358598cc25362a24c4ed28910d7e40f835eb0af01ac01a53978f464e5abb7d13325160d44108875d0ec25cd2b95c75505da0edcbb7819127665caa9a4c0fd011603649a45855830252a2c29c0df04da5bc2c28c2eb309f1adc3b3584d88665be2be8c1952fa13b86264861086bf3b8440b984906bd612e1c88d4ab0930e745c658478f2a1dec173940929650bae17482eab08b165cbf558438df2195ac20c67729b160feb9c8766b07b0554b2b583b8cc260da770c35f07223b82c15c5b7305560d633098349dc30d7c770881730730e7459c5827ab462f22770d8271dc160de3cb877b06ce1f2ac1ac3570f9560cebf091bab06318bc1f8582787420d7c40b8181304d60be2b68565028160b666b83a917f1609ea549826aee71de4b0e55cd8e9e5732770c5bf102e3b84bb98d2f305711742cb81830b1d5dce7709772b05311742c7577386be205cbb99827873660661ce8b0eaee74f7c1ce9819137a5dcac12c431097d608eb2c8f80b04310acb7c57e39706198c5c44ee186be205c770973f873a2bea770c35f102e175c770876d0d8a1f944b592d305821ba448887092e5219844b488ed09da258c99c98212fc65cfa470c0d7097e5624470573f886213b42bd86a108a20acc06b973eb0431db436287e512d62444b94866112d223b4276896326725ea4bf1c7970eda0e6cc108c390ef60d9ca6897e30f9560860b69332a73f013402482b49dc30d7c362876d0fca25ac48882c10dd21c244b488ed102e3b849cf85a13035607607096f0b0370e745a5539f89621db41ce8b3909da0604c0d4ee186be1b143b687e512d6244416086e90e1212c4b94866112d223b44b19339102e175c25c981d0bfa18143b687e512c64ce4bd4844d09da1f4c1cd839d1dc22ce2960c3ed273d3b860b6896911da25ac9698ee125822c92770c96f118225ac1e98357303e0e2416582851dc2248ac0fc7510eb21f2a960d62f0a12142c0aa81f510f221fc9d588712a6e4b0415a82392e016076bd4816d06be1db4276981b83f618440d997e38aa25f8ac0cc39d16e1605e02a80570cbd6056433981390e605cac08cb9b05762c2ac07cb6d05762fd2238c44d08e15f86bf091c6b01b090449a580ba4b61292c04c20b06a1601e1058252b00b0f3c8e2580381864eb69d681f482f3022c06c8178b0030f141e8915cafff1b7c94357fda9f604a2bfdc0fd023558be07e814d2c5d5fe601c803d0a155fde33097f5977653645e157f385aa0e2abf8c78129815fbe11b895cafdb0e3464457eb88ba16d42c7517b806200cc8bd57e5896211babd3c7710d8e5e9c971539f8a1653ac08a80ab035d0d7e40d881706be4e7cbf257e987da1dc430e844d0d8e249446e892325c61bfc23754cb8ef6532abf3c7a906195f9640d8d4cafc7045428457e1878e4532af0d5e129d523161b28123026e05aa2d9c8c50b651d1e28288f10e8d5f7e0c185b70b195f7627a8766afb716ec09f81e6afb300cc1fb961cafaf0bc401a57d58f421972be9c3ff09095cbe370972eafa316dcbab52e7aa5606c2326c2b125ce1932be7c1270a9d5296969891105621c1411b94a4af9b1bdc3cc8658af97040c09257c9887e0feabe3c5bd2d755ed622997b488d311a438457c5ab4a18fc22083faaf871b1c3618d7eaf83114c2465567aace20dabdfc38f16dd407e8fe846d203d5ef6355872ea55f1b6c95757bb80fe01e416457b981de02fa1afc81f102e0d7abdbccf105822ecabdac4c909554c4eb07931307115ece2c6858f0eca1af41c448978f02225abd8c38b0d6a1af440697af8eae164abd6c61f0f1a090445557aba3760f348a6577b8ee20fb4bbd97a989da11342bd5153a3660f3c8a957a792421c12bc7c83f123d5deeaf1863686bf206cbc78c890ef65dec5c78e2306be) (ReplayFast.packedGroup 6 0x350c0fe8d1d24be50f46a3859f2e37203ca41c5d5251150f62d7878726855076619925f2672167c68081fd1a3a1ddc40c941d1a5224dc34d93671a8a351a619cc331a014d3e2278451322930ce0fe8d1d1a1e154c275891311d6167c3708c330a0a0f9c2d2943d1a5216ac2f084b1269d50f62cf85a50dc207f468e987508ae351c24385af31c930ce2cf87752e5e30caa1dc1832a3935162ea933e992f147491d479d87761e72599c5c1267d291627a85c7317d07f60fe98151a510c962d6946a84930b5c3ba895283fb343c12485d1325650ec0fe976f1a66325c3f883ab0b5a52346a283bd0b4a487a0fec5d1064a07f42cfcb331a8907f69f080cb0dea13242298a450b3e50f440e81fd2e350c96a178324a8773404687943b1a66520c5e1c5d103f62f0aa1dc249192e64aca1d976fb25e351aa1dc78905e316b49874249b256104c6a3824907420bc4699976f1a02343cc0a8d290b5a50ec3fe5815830649eabb7c4131a8e09241788d33074204fc18d85d13256143cbb7927d1a5216b43fe8975262e343c27694c921f615d407f8451302a04c2bb7cd0f326a104c6a3824905e234cc1d0992b291a166c694548d8b5a290e3fe895f12e90bc61788249027e1e8c2e88a43148a52342648453287a0c9437a93e1094a033420a97d70aca1524bb78616a87b206ca1e43259a860c946a2548d85e217446808bc32907350c36394829787134c40f85650c2d0bc612483a11786104c6a3813f0f461744c9581ef037e072493d8d2905e21524a4681fb1a65523627485ad0ffa25e44ba897d12224c5c46098db0aea340434a93e11a860b0493f83d30cc20d5cae642f1849206fc93d8d2903de0e842098d47325615440fd8d330b5a52343fe4249827e17445218a45049222942a6841505e20bbcc994249827e1e8c2e88a43148a64a413a824925d21d94178854f082a64ce01a80cd02fe07b2c94ca45148604fc2e8825305de64cc2a399370ace64a2c9bc7a3027e0bbc1a781690ba2290c52281eb0196159c04259358b4a3512c99c7a3027e0d3c5228a430ba2103cc9481eb01964f3ac94c7a3027e0d3c0b29928b077059c04284390886129a192c6c5064957be3c495eea9070c942dd85a30f2a206c3bb85652896183c3e287c9088a510a192cd45064a2f0cc9983a11a8664bc6a38d45325664d43f2948312d6325c488927f0aca60eac9ad9351a8964cec998bc2b26b1db468759339a8a64bc6a383ad1a86343c3b698cf192e04fc8b48325873630ca18ec31d064a2552c98c80f251164be2e9992da5122ccc4078d4496670e74599592bb256350c3748bc2b2572f0c3778d470ba64cfac94c1f90109649e3778bc2b24b084496659238f22203247fc25d11fd565643488932b29648621f804500a203a49ba591fa3d642bc28191d6b23b0f248fc411f82a203f408f591ba5c60fb4af0591988a6132c2435879b1fe1674c3c5917824a06bac8ac01910ee05ca9a2c4cb0dea4d1298ad31511ca520241ec0fb1079644e2268922b2234bbcb118658b06310b4c1857d98dbe5f62957c7df255d61de36b9876afbf165cbef54c78ee2531ac5cc785317161ee3cd987ab0e71b6cc39572b8d725caa971c77125c55f0e36297c2ae0b0434b8258ff8b3a062c1c4875131fe2562c87d2ab010a01442534491809a1242256c35709596436146893ca85b168c0c185b7285961a635287e8ac031e64c34558f89ba1234242958f08aa5b7cb00571b8db61cacb8d8730b217132c2525909a82e5e62c83c5a30efd516ea2d8472b20b013c0258524b20713b42758dc2b2031b74c2d58ff8d561fbac7ec9150bc163ee3728702aad30244ab458f987ce1984a1958f78962185a770c5b91dc163d60a294f8b1e7060c0f254f981f653e2c61c79f318563c66cd85ad1b4963be2ce927cb1db382c2d68df887fb0f6c1fe457d916e4c5c2be58eb8dea12a23a2c745280163a625a86c70e11639e3738702b0ef1bc4c3b58e589621782a6ac04d00960cc22bed4d50af9638e3ec86ef051a248a3bfc77f0fd54db616f87d90b5a13b49b658e18d9e31e2c6fc4d30b7e1852c6ed43b0ffd5266a9597b908be12aa45dd26d2d5522e645d897d1172243427785b10ffe1a6c2be411fa932047ac6dc5ad2801630e20d854ea85b16342c7874f285916d626985b50c29196e378865aaaff187cabf893e8e8f18741f6874692af1bbc4ab4781880a6194384463f8c460b8441f43f78dbe1e0494383f70c7e08a444b94072e7204840be813b0225116605d845909194c4636f9311318600d2c6cc1570281630e1fb84868a031e0428057f189da1a4abd7c79f31a5574e17397f0a8ff008ca3f52798b921174bd79278aa7f1bc4c614693aa7e1a4c34c95d30fc9635e36287e4a8ff01b409244698dc251fa151c6c7057a11a415143e5882a0f92c6ac05300a2078ac69d2872db64c82a5dc96912c6255499c94bab1a3060cc5658c38dae630ac67c6e729055916b22837ca6db4db4c4b89770d322552a9fc7d312a625544ba89692a7d633649c928d26cd53163bf94c4b1971b9c9b358978fae1fdc4bb989712e9632695e8350b0871e84c2158c78d921b1c5a058c592aa24242ba535d8a124d742ba58c38cea1cb2c60d27d033e49eac5fc59b2c1162f636b9286aa7f54fc3f258bb87ee0f920c4c18908c6))) (q (ReplayFast.packedGroup 6 0x175c03680710ade50b452893612bee43ec51e85992c1143ee9b0942d14a257dc2d6879524f21d942d2936100aa014c92791ad21f61f0490083510646285ab04c4f52c1157de519936100a61544afb8a3d0b5a5c2c48a8913262e497ca00935709d2630c0fe570b80ae0144c3285e0abef4d8402b80532e1550b69b0805700a650b451e95f72e1713d4b8555f78bae4da2a8ec79b09ea49e2a16d36100ae0144a8e8a33285a16b452c95a58df6114c257542daa3a28cc9b0805700a215442538453096212bc2f086fb0df2244ca168a58aa3b4d8402b8051094e11942eb936100d601c42a884b109ce54742d6933f14b15476c7e9455a62e20b4a00873b283d50b6afb81fca6d301c4036856ea6a31bd402b805108a64d429b0c5bf00da01c42e8856ea55b10e422184a4955719e4ba24a85950a16bc2d88de4950b371c2d68dbe95071cfcc464595850e4d821ddc78907564dfa15bc2b707762a14c5392ad0b2a376c2d796ff1c1516560c585a92f66165455585af15054ab67118ad915ae61e293cc05300ae153a542c2b730920eec54281952fd60eec2cb8a85832a16a45428aab95562abc9894a858b5216bc0ca927b15072a0c5429312925f50dc06143bb856e352cc158d350b5e605468f43318f0a09043fc83b512f225dc9b288ad066262e215bd42d07720adc6889369030649e215bd42d077216a4c0a8d1f08ba1bec5248a47178a0eec64c83a10fbe24bc25284af32b60754065895b2a3a49e4c56862b0e9e13a43ab8d11056e07f432b865f255a084423e8494856f34d42a9862b0df6117425780cb018212943c787df0c3e1bb412099311a921f4ccaf8c352b4a34f4c01949112d6340c969847d28aa0adaad2c229308a1b7c23c95a4b08b56fc956843d0c8124bea1683b91a6a605468f83bb125e63442ce8d491a22154c3cc8d3d2922166c68147998ef219dc3cc492f880a0ee41dd8c99302a347c3c78bc5074207f437682410c9e24bc4198e411669600ea4099311a915ec60c19302adff062cc22542d8b525bfc3c8942cadff16a43ab96baac1f0654bd887590eca583a3a3c08930051a7602b96fe856b1dc43a342af856a1a74157595f85ae1dd41ac88aaa4d31bac14486d524d122e61a681d106a115f62d884ef117215f41be89750d3a1ffac54c437083960fe3bd87df0d6e118cc1f584f83520c5a2c9c7df309e164ac28c77b0fbe13d42e2879b30a262a2caec7850ffd56ce127975288af13ec27e86ab08ad51ce27694728217189c3cf841b0df2630c3b3865f027e56cc085595b88be033425758b78c3a62dacacc0bb091d655e3688470b27764ec4b159558762582aca9c77b282e4b3413a8310b2a309f4117594f85e60a441c5594d850e0aec49e527589de16c43c39274b297026c01a550d8d965432ca4c6ef075a1ffabeec7df2fb9651e3bd804300820c52ca2c4cd2c95642e0c094b2b2131decae881212ac237ca22bc46308ae14023ccc7990dee6424b0053218cea4c84c84d9090cb120a607782c880b72174414805b02355e7e229990a91ff013447f560faf3e20321c0c3812c1d54f6365953d2901239647292e2b2871b6c3a6874b2e6a61cc108809d052965068eb862f231164fe0749882a9230fb4a269463292104ce099835091cb2394a26593d876a633ac9dd25f0ff164e620299378dea1292a36d33928d964d620a84a4b2671b9c3778bdeb25f0eac48d592d8dde0eb43fe592b824e079ac94c6cb2b8953fe2a994feb24f0ecc3fe57a588a61bd426e86db094a1684bd242978d420a5ac72d32503f953f6c61841b28f653f409e9328a4cb4994a6fc90d29bd62fea40896911da25ac46e84ed07da525cb9985d90a095f3e27597ceb15f060ca45450b89da0fb428554fb81f60514a7d588f8b7e129abe7c5530a095e4622684ed0d9a0fb43ea861d1a8e25cca24890b1212249446e892311da4b8c239846f0dd6142c134843101ba054448755e187da5784a63433186621014be74ab18d860fb42268973096a2ac29b6c78926d95dbe3c3988eaeab1b9c3fe56cf857a5c824b2c9651b053406680941ead8b198cc7d52c189da4b02a2bc41728ad50b640681832f3d508636295c4a5af5ea496b944c8e3b1c7435f541d809e0134c5c53d3882a153a49cd3d310b1202e2d89755127117061dc85c110151e762e0879ca8370b7c4a953698fe20d7a31ec7790c794bf63408732852f0a5c239463d8de61e4431e490f921e19c26a3c9732bc6531a6a1c6fb094934ce21c841c9a531e543e54d1d8da21d0439b941b280118f636b86812d8a4fec31e872b26d21f1a687c0f305a5340697e985e98670a7c817459f888a5b3a0fecd0f0b3e30cc69981fd285e34020fecc331a66167c0fe8d1d08ca206ca0e8d29089a5084a168d3b07da64b46a385b128a648e437186e724b6100c1ee98af1a8550b62cf8c332f2234caa10cc330b7e34caa0ecc331a6650b42cf4c3383fa3474619941d0baa172ca108d46a83b167c61981fd1a3a64c46a3941d28435dbc694541d8b3e507436c88190eee5082bb7c44d324e514aa0ecc330b3e07f468e8d43283a2454489931724be509ca1e8d291a8e172cc98541d9866350c25a859f03fa3474a0e8d290b96343c2a985e10b5e64c46a3541d9866167c0fe8d1d284e24344bd943d2e36351a619cc33283a) (q (ReplayFast.packedGroup 6 0x239441c89f70eaa1d3448787c70e524e4a4fbcf01121f1c9c39189f6907323943aa874d0cc25e743e587c710721ca44878ac332ca58b602184432d3e1d543b180f502ce02141388addac5a0d32561c7550cc21d3447287c70e525a9a487d4cb15ba1ae496f950690732b0c47287550e9a1984bce87cb0d5e1a9c3979565121e57ccc7e975f0d5e1a9c33088e50e5e1bf4313862b13062ab433096732aca0c6c3aa8763069a071441c55f38c4e18a4299841c921f1d54330979d0e9a1f2c35786a711ca1cbcab28ac30dfa0c6c313862b0106107c21f84392be6260c0e298fd155a20e613796752ca6054ccac804d10723c5c78a80e10c8e243a41cc62f040e3e4c7c880e110716566784862f1e5957ce3aa87630c4e18acaf9572b8c4e18ac4c14ac395ba1894561972b07223502bf5c43d2c795e7656e83672fd65e741cd8a0eafd70e6c509579d86ce2b7435c87632a0e57deb968388ab3b1abc353872b032603dc9e74add95ba2b84afb959d19115596313862b13065592b29d6531db956761b3874d0ec6189431583112ec61d8c3a6831332ce5674ae8963b834e066c05455f7abee0e346a6562d838a0d42afbcadd2e55535ebce8e1a9fbf18943138fdea8b31adc3539958a6ab18ac31493549fbf31f43318c8291cb5facb1d8fdf2c5a19843df836732e6516431286272bee23947eb85a129ad5166bf5963b1fbe58b414199830f7e0d9ccb996a128b23224cb48b8eb2e758b4b1d83670f7e3f7c3128c7d28b20e6c70d54598d4e1d34a2c568f96b20fb45a5562dac760d9c7ef87550e9a58b4b4787c510360d7cc01cdb907363162b47c7c130063f8ab16c3690eaa1d8c3ad86250c4e1d3470a8dad06be3f8c9ff856b0aca50347d6864726363cfa9bdc2d9107d3f7eb1d83672fd6189431399852c763f7c3df87c12d420d9c41097eb26f65a3c165962cad1f01ac039807d128203d4cc584b52cb61694a6bcb4b0c4a189c6c38d8129ae312ab16d7eb331265ccbf182c5331a3b8c07885df33154deebf5963b1fbe1efc1b482d306d61894313862b0c524cecb16937b003a006cb47803532e6198c568562dafd63f7cb1d87c10f7e66241b596a106ce0da431286272c5a65ccbf182c5331a3b8c2ef8f531e9a06b4b9d95f7331f39f42818f48b31b0b1478582a11c7158b6bf58fdf104258ec3e087bf33126634b1659899f9666247a8598d8d4e1d340d587eead1f29541c789b8ac5b58ec7ef87bf0f820d9c1b497eb00ee58b419f83190376070cb47562d8eaa1d8431286272c5a662c21b854b2bee154c5b28dd91ba6535c631598b9f763d34cc4c2c52fc558b603b80710ec21d8cb2d81a9033e58b408980cd2609596eb2d8fd4ac5b01dc03887550ec21d8c3ad874d0352067ca054fdfac761d543b087630eb61894313874d2c5a5884a2187c300ee1114cc496351f9a3efc2ec8fdf1fae067c0e381cb035606a4a055989ac76189c31283672fd666167018e0918ee535c5bd596985a60b1410d8f0aac5b5fac312862732d2380cb168e08b2d358ecbf58fe306d25f8c1628f5b2ec20b4c0748e5101ee39c47df84b52ad5600eb508f230c5e5d7c7cf56598356121ab1dc7550ec61d34cb496590f92600c223834d06a20714b1d597b9e463d6c14e8e50acb31d34cb486250c5665443b199850622189c3de997b2d3e18a4b5397931ea23d147858ee305fa567450781a90356661c1df96df2cb257dacc3c7550ec21d8c3ad874d038a06fca055985b2f65e4c7a959838c4a189ccc0c07d00f61a3acbfc4b516f565f61af8db8b2f7189c312996905024e24cbac07d05a54d569499354b2d30b2ccb457e38c4a189cbf159698eaa1d343e5975f32d265d431297931e163d243178b83267665e61c78d40b2ef07141a65975859665cebc98f56ab3b1d543b181c92b3965c62d58df0b2df198cbd3596d8f8e1f2c2b28820b2d3189431597630c4a18ac11787630eaa09c41a68351038a659eb5399659dca0f2c77158fd8c4a18acbb156999e025a6477157ebb08a352ccb48c8731fa65b4bf586b90ec61a9c3a699650712526c0d187eeafd71d5431286270e9a659c13e97eab2db63f4cb48c870ec61d3418858fdb2d263f2cb5c21b171965a61cc8b8cb2cf1d543a687c6b2cb2084cb1c35f1b6d6586312862b32a163f61b38c86b1733c743178f98b14f1adc31286a70c5210f4c32c48d080161161c78b8cad470424b5158038eaa1894313874d04ee5fae3e484470d1d5ece1af9624ae870d7c41057418df2106cba9570b8d5a1ad4396537981e64df289bc44326f1401e89b914d053a401ab64c3ad05824732b04d1772496177c922542da85a47baafbcc591b662d646db94d71b5950b691183c922ed4d86065977901ea07aa8d6c6a52e8543ee2dd85650c225d0424c81ea93a70aec16289d2946f1a2c34680848fcf1d243a792788b3328dc2cc8a3f26c2015c028881b0eee129c2fd87e7192f1a94b644a3780a2015c9b08599147e28dc26484a6946f29442cc8a3f26c2015c0288a3321f6296425386070bf6493c2cc8a3f00a24d8402b84a70c1217ec3038053192e28f42d8907d21fa45dcaae92d7146d325e02b805324fa28ec64b90fca1f7166451f936100ae01442538607251116669b0805700a2166452c933f2b4a175c035805700a201c427384a68b33) (ReplayFast.packedGroup 6 0xc4c18886a71f761fbcc7e81a932cd3eee1d78c12959f1d3400e876306261a9c56781a30fde304a567c01d0ec6651c1c8972d17910ebe41c86270c56096456783bd1e5609041d7838f17112b3e3b186b90712189c315883904b200745678f291e5606fc1e68ede959f20e43138fdf04822b3cb964543b1fa3d5a1d7c1fd04822f221c1c78d0dda0ebcbc0401d870600742a187550e9a5d7c3e245438a8620e439683831ee63f6400e86252ebe58f4329841f087a207cbd98f3d1e423f2c026803b1f76175c35786b7094a17e4780815530392b5e040808306e1150e2a1801d107254cc040808306e21894314972f08012ad63b186a70e9a613c23a4543803a18943148401070620e439686270a86388400e9533087a10d49f28ad72ebe54bc20f86fd1c1e2b7c7b98fd90eaa1d842328db90aa6377c2a58545156a071c9a653e5a7ca3e8a9a6d34d1ddd54ceb1e801c95af388c4108ad71fc54e069c0843308623ec29c0d5331f952ad60aa85df01c22ad49c054d78c4a18a4b1953e59f76191c798534d9dbe191c780516f88ca100265ec62b0c4a08ba472c42d08663e5a396c6270c56589a055cf910c5e3c5200ec3830eaa1d3400e87c522de599c0554543873a150a055d34d22de239440c872d003a32f405587290a86535c9f2829f05423c2aa6bc6b90ec618940d08389035a62e4cbb40ab8c4a02ac9f281ad034e62e477c96471c054f963128e350a8618bc1ce8e1a81571adc35380ab0916150c1509969073a36329a6d16f11ca2064788934d1c7e0a842a1534d835a3e628b7c8e51032007465e87630c4a1d347b98317300645bc73c8f111d0a0c0c980d819191139e63178e78a2df386c1cd8c7c9cf33c6c2818e789ee7189431595608e5b239440f801d07064ffa00ec7c102d232f4472838310721d5435786a70c4e18ac314874d0e561cb43f4944f04fe03dc12a801d0036007c01a869d15a23cfc3238fac997b0e0c7f187c1070620e47b98cbd010245bc3b186250c5608bc79092a70a860a84c2b8e4e8a87150c5c74f73870620e4313827b04fe09d47908f571e7a0a6c5928b8904822bea65ed16f070620e465e816106e201043158625045e3dcc042854315c13dce020806b199604847b980b92d4d32f61c1862b0c4e20e412a8f3d1f963e747488503197a2f8a8b7c3831fc620644724fdf94562b4412089de91cb18ac312956111c92b5e312862729ad2396353874d11ca2b5c8b796252f6620843f784692fc659047ef81ad260265cc7884fdf8ec61d3418b83991fbd4c063128041199666241f69976a2df23941c186250d4e1d347908f9d26021fbc23487c11f9645bc0d68e4f05425a3c5c1530187063e7447286b90ec61f047ea8fcb22de06b40d183892d4d45be3b1874d062e543c748850318b1386613f973695af2b6456b8ccb308a352a472c8e50c4e20e4315827f04aa0e0c3128fe31f3e3c8c79f862f1c2a33a41208c06921f594c78048e5870618947f18f9f1e463d6c3178e190582301a2a1c39d121e5e721c1c8390c4a189c14187c30f7e23941c196210a86510ccc1934d088a0dc48b7830926021d8c3a681ad25461862980c6b70d4e122c1698fbf1f3e3944cbd846d169545be14188390706150c312862b0ec608bc9534fe5b31e3d4276dce932cba3b6a7c6ce1932d6321a665c6b90ec657da1c1cccb13ba0e0c35786b71fc90e0e3df8627107218ac14182551e7e0e0c3df86a70e9a1fa457d839d18250e0e66589dd11ca1efc3e188390d721d8c8b780f30c2e4c041c18f8ca6031ae43b195e7077945be31388390d160a0c95f916f197b36cc1208cbca2df1efc3e186250c525b7cb1f4ccb91ca1efc35393c093bb189431384452cbd276641c86b90ec618ac31489dd176a277c1d18bc926020e2a472cccb11ca277c5f18c0113ba27643df87c322de4f945f74ccb93b21efc3e1883919c228ac5148cbd22de4f9466548e593b21efc3e18627107218ac14182550cc20ef44728f3f04822b445678db322de37649f2c5531f9945be3df87c30c4a1a9c313916f2c6a1114b26944302b61c9c7898a36a2df1d543b081cd038a1522472c8390d72189cc8588e493b327649f287bf10721ae48b78f8dab463e329f2c9d90f7e20e435c8bb522de2f241d18f8c93b318a431296df0f7e1f0c31388390c560a0c12a86610eaa1d341b893e502ca058447296352c9a3cfccc589d92c7e2f8acc5c7c30f7e18a431296df107258fc65e49d98c4e09046d98dd90752154c7c048e598ee382460089d919c120e641c88e50e9a206435387e8b3132d2ccc2c38f1a0d65decbc8b82b2e70a8471f59699e2e38d42368f10b2cb0a6c771596187360e4461c5857835a3f52c1cc6af0d4e1cbc3df8730af3b0e44c1c56a79c9e3c841508b8f07222ce2b1fd63f1d2520e6bce8838ac5b38c4771829d1db93dce315862900e6615a487c7630d720e244de89b92e5920e64879967121e20e44728f731e021c947824f73879a3dc43928f72921f189c315890f1306243cab287550ec665da9c9d50727412b761c78d4c958703cc164490f9072243c56188e50c4e18ac56e868d04a52b0e5618f5695bb1d543b18adc95871d343b183111ee23c8417e829b161d243e48788e50d5e1a9ccb098fd0e5d243e47289f72c5a243a4fbc7550e9a1f2c39187c8921f))))) (q (q (q (ReplayFast.packedGroup 6 0x4e6c76483af1c7e22c47a4853f2cd522c606d95612d0114fe76483af1c7e5564122939b2d0655847a4827f01ee0b4c3948f9e875f3b2407e88b12ab2091442d93911dda053408d82f914ea3c441d7968f04ca09a47a489dd1f390ebeaac80630a7e1f0c7ce9781084e0ebc7c8886b10aa1264a9b8e628a7f03c401f8f9711ca14fc2128f9d02b63e4414192aa91630134458872d1e594e46b528f49272203f4122885b02360be41818a751e214e460b2955901e200fc122888502a205147cb8ea708864ac49c88f2d04f63c4414d9688ad4b556401f80fd048a216c13f96a5023605440a28f971d4e110c9c856a58c561894bb183031e215a3eb4795291e915a3e776814d1d9200e406f883b10a65a3c73196ab05520aac7968f7706721cb2b47c0391dda053406f883b10fa556424e8f9b03ea176cbcd5559ac7e3d24a1f8f2d0072013412f968f1dda3e4cb5295592f373e5c3e08f9ead4b5e8c7cf568fac7e3d24122963b27365a3c71f81ab1f315a3eab096811d9259d60cf8f98aac31894315829d2ac158fe1228885287e3cb4a948e3f31fa58fc788566ba6f23bb2b12c0fd2c4958fe1509688ac773e4c06b80dd01c2398c71f963f1dd950fe13a931a848b219c122963b0e590916433811500723cb4026943f048a3a9c0a29675075e20dcb3596a51f2559ae1228ea701f659ac4338443086e5a3c7cb56a58ec6189431580e301c23d24776827f2ec60594953566b848a3a9c43380fb0eaa1d8c3ad86270e9a59ac7cb964d281a5a3e4258f90acd70914753886702d2252428796411f3633be2f8856e875f3a9c3138629083e0ebc29f87c31f3a109c7c8841d1123143c4a4453f883e1d543b1875b0c4e1d347cb84252c9a33ba1d7d7e31f250916bcd8f77048a38fcc0c966a848b2144bcd8f770a7e0ebc7a4968f083e01dcc01827f02b650fc1b880531e5a013444880390c4a18acbb18f11040e0974bb08245146e3e743238f91087210dc7cb8f9302a25a9441b581990a214fcbb2568fb00609fc0ad8053010a07140ed803f1dda398c71f968f2ad9600e07480ef1cc65d9471f43afaf363ddc1d780df30050ebe796979b1eee00e41d78f9d2f022b0c0a69803838a3bb2bf1c42f2ce61f0c7cb453faf363ddca1f88510a7e076c0e88eed1cc63b24b479536af375e6c1e08f48af670eac5d857a38e021efc7ce579b9f3e09fc0ad943f1e5a013401c87bf2f363e741b887c104c63e5c0a88837019e5a947c996a78e520b42b52c7630c4a18ac3a680e101ba3bb471f9763254550fe7968891063650fc19d96a5075e3e7413196a70486081cb508f10ad4f3ddc3aa86af101a0eb400e56a5acea5a92ab0d5611e215a9619d8f7706362244b508f11040e56e40ee8e62aceb098c1d78f9cacbf3c44c7e8f48a87f0c6c433943eac83143c31386290a2a14747cb8d331f2158ee19f831b287f5a447534ac3809a098c41b48b1809a012c796833f1d4d0ebe3df8f9e863f0c7c1d7831b06463a9c29fc1c503863ddc5078e62875f63f41d78f9d1e22081c13083570eaa189c314874d1586020c3e5965f06c222c4432888f048e191c7c8841d2be6143c0978ea6875f03cc1408f9f0e4a0b4218fc53f063e054c0a48eed1d4e014c08081c3075d0c7eb20831f2c760984c7e943ea943003c057543f809a3c44b3a8207287d0c7eb1d8261009a18943158323063e3a9c7bb96a503b607447768e631d925d8c0a9968f2d5659d4a50563b84c21894313841f1f3e5e6c75383232c765e6c753806500c63e74b3984271f2212647319595818e5654429568f81a659ae0ed8e628a7f5a9c776835731fa5a3c1918ea71d0a3c44103874d029e59ac130804d0eaa59047cf979b1056223c12285431f3a191c7c8853f08721f2a29fc6270c521074af9850f0a7e3e5c7cd85db2df15e6e3128627083e5e04b1d8f9caf03107c47284272e5b57cc7c856a7b1fa5a94b47ce85029e098478882070602090c44788b106c1504607d9410acbf0be4ab182fd1e21590613096411e22081c1e58f492cbe5a3c776888f2d4a090ab47c8b12d1d5a96191831f1d4e07147bb568facbe3bb4b208f1100be098417e83bf06c23ddc19181c51d4d597e0708f9f1f26596639482caac8363f41e58f48ac7f1adc35396592a5558ee14087250d1d58960a6811aa7cb1cb412a8f6507a23d22677d40d1f2128ae150951494530eac5d04a0f8c4e18ac15682591e592766353874d2f4520e606980df1cbd0ebe020963a803b0ebc00e83a9003a0e844ec43af90722ed441c8a29145600741d086b90ec6568cb96838a803b007441c83af145228ac353874d0fd2589467a45438e4a4f9200ec54310720ebc5158625003a1d8c315874d32a20c4450745439072189c1d78cef0c4a33a42a1866319e6206441c83af145228ac6658839075e33d4b19c3911939150e00e8f7110720ebc51587630e9a283c1e58543062158961c88ccb193957deb528eea84ab189c315827304a9579e020862b0c5202840818034aa672f241c78afaa7cb660cbcd4fdf8c4e18ac13b82549f7706b405443af803a18941d78fbb004601b49e38a13024a39fa7ddc3af141f3eec5078b0f071e332c61c4fbb87320e344dc8ccb16712b3e74f8eb70c8e3aa21d7c3af13be1d8c1d786b9159e0e247dd839117913eee00e87630e9a) (q (ReplayFast.packedGroup 6 0x18442d48f49000a4ffc9ab8979122224947b280511036011465e93810ec61a9c31586290e9a1cb455f8459006a5d6440f8e17190a57b45864e178ee649dcae78b8a957f3b24002472d814207bc30885a926ae25e49b2941d12221bac0028f652c7a206c03e8ea92c8e207c3128e17157e2e04169930b058a199c7a88f4d1e96055407086472df23c9c28b872d067e3a82401c8032f8d3d96041963c9e1b07d4ac488789ddb096c98d8fd892c34eb4b55449181c25a720a7c1e10949028600280a1029e12444b049afafd63bb24b0d63d12c2069cc534961808a58f47cd98a689230284002814f033e06ac0d48051008a1ae431586291f2e4f9c01a414f9e1a001435786b71cd6535c7bb40a19f263c3400286250c523964b6f97eb1e023d9476e82690076014402286270c563bc421880a12ebe3bd40a78ee31ee6038c24888872e963a640809305013258b44b082752d09258676f951505f24b3a248c6331d76211c77c86250c5259bc2008e3108ca022cb59414f8c523bc40a780dd1c621894b378ef8829f3d9476e972b1dbe03a4050975f1dea18cc7808ef1086209a401d8051008a1ae43b1862b0c52053c7188099006a03e40808e9902961244194831b06463bac772827f05a20e2440a83bc829f3b7c0268ebb1e023bc42188edd04d200ec31286290116053c41b939b2dea10020a7cebb01163b7cbaf8ef502963a647648465259e0be405ac2a1016902867808ef1086239d47dd8e3101ba2584050814f02a23b94c908ef481433d9476e972b1dbe01347808269007601143128629106e4e6c0508ebb22de5b52050d72b1dbe0144315862901425a8c01a8e9901f2124419481d51dd525867788fbb1c62037473a8f0108623d9476e82690076014402286af0d4e5a64397962d135e3e7cb518e99028a1894314916f12c13e7e4d78e311cea3aecb408847107605447cf4fbb80a218a43158045013200d43b087631f763f460be81129f771abc35b862703ba04ecc054f9faebe3bd27b9c7550e9a15443e54f659ee63d927cdc62b0c52014404c8f9a9f270014baf8f929f3700d47ccc7610ec6070c0de81129f2f01443b0876302fa070c0894f93800a11049ff4f0d800a5fac7c9417d82fa3c327c9c00501821abc7c8c6b71eef3aa42544f65aebe3d263aa874d0f9520f60a2883c8e4f1894313872727113cb619f872c9e233f0c28b8eb09ddb1adc31286a70c526192764c6250c521002754c6250ca53a9e7e88fa70a3a3ac2742c3b3003927be4f78e850a2214547544e859f4a14747574e6380a604247ce4e3faade02ba122c4392be50026095886f12061582002cf990012001474281a91dda09140aa8f970bfa3e7a122c0051d0a06a477681ad1c7e068c76482452d064e6c43d80d90012175c0fa4a0f81b25b42421c7550ec2014c02b854a82ff03fc0954009801205fc0e381df1dda0f0c7bb417f9d4e05fc4218ec882ff00240028e8500821d543b181030c6605fc0ec93051cc63ddc02a93b31e5a283c19489c490870014742884303523e62421ceed10863e6253ac051296d210e0a380ff000a3a140d68e3f01160914b418847108621a44438871025205cc18d838d079a4f947b28f2d2cce5454788431f888615ba133c101260900267cc80051d0a00240d48eed1f3e1f041e68f64801300247cd80051d0a3e5c2ed831e8013001474280091f2e068c0d481ad1d923bb471f815504cd18ce02895e68a7f189c31498a8801300240028e850eaa1d8422181630ade49e418f80051d0a06b471f8163088615bc28781a31d9201043b1874d01b25b447538101259e02a489b836d1eca0c440a982792cae0a7c7a440099f363e4c29f86331dda03840048ec914ea3a9cb2096d094eb18cc7768a75079e0f347a495311ec929d60028e850202010402980091f7518ce00281a91d0914fe7c98f9b000a3a142ee831f83523bb2189d39b2d01099eb2b824585420a7cb2f4009800a068c7424005800a09147b2826b04ce597a002c31f048a3d940a780051d4e03ec189811b2c760022189c2451eca189431582f90c65002607d804b1f2609147b2814f0072189c314885910be2194965841f2ce6108c7c8841d0a1e04b418d83231fbe3cb2002c31f1f2609147b2814f0072014c29f800510be002453a8e63009220dc44283131e220c04b5a811b1d9203e4009821d32e63e763158629007e652a189c245022a1d8c3a6831313b929d6002885f00a609147b2814f0c4a18ac53a8f1100865a8c76480fd02360be41194a75800a217c53a8f49063e3e4c004853f00a609147b2814f00720c04b5a811b1d92001c00996a3106e00fc4428e3f053a087253ac2451eca63f478896b5039e3b22004c0d701c2398c0e18eec800b0c7cb1d831f1f2614fc1228f65029e00e4965804d1e5a0014041931a800b00e418f8f930a7e09147b2814f25960124731804f1f22002400288891092239caf984a31f2e3e6c2ec84c31f3229d4adb80af1e2238fcc7e81ab32cd29d60248e63009a3cb4162993f1e9114fe20f842f08465cb47cb431f848a3d9418f853f1dd90c7e1228f65029e189c3158a75063e260c7964a759e9209141e58f6493bb189431582329163022c06d80ae8c670c041198f108a7f0f447cf96591e910ebe3668632848b58fc1228eed079e3d22122d675048a) (ReplayFast.packedGroup 6 0x16422096710e4e393c0698e272e5638dc24c8e430c8e028402896a30131028600286250c4e010c55d862f1c69026602c80d90882034c713972b1c6e59c43938e4f0932390c323800531fa38d431781db0eaa1abc35c87630c4a189c71e838b03fa07744068e8518050166220809904fe016499784908133016407080a080b3034c02c8099088218ac31297631cb600fc35786b7095e1464298803f00b218ac22086252ec6034c72d80990a32014c73280050e4e39bc3178063019e1d8c3a68e690c3618c472e82731e5a02147308157095a3952318c00507ae18bc24f88d1110a2324b5683f305f2140c9678e548c371104268976108821c9c7a4451981a6399400284410e4e39bc31787550ec21894313862b1cae14642218e690a96145c6e686471306397228cc0d31cae00141eb84410e4e39bc3178063019e189431385191cd2593428b84071b9a2a044688647119239741f9825504e6140cab2808502c2395228cc0d31cae0014317844100c2033c3128627097e397424f864711ae2af444a93752ae2398225fc05504aa4dd4ab2437b80be018c41c40998882034c02c87550ec214fc21b84971cd602642a485fb1ce61ca4738409981a6110402c80050e4e39bc31586252ec6396c3178437092e39ac73695f31cd2176c73480050132140c0d68e54813318946d0860127fd016602c81a500a2398c01f8099260a03e425f8eb084cf0c0ca7c4139800a0f9c055864732b101664d78051007e026498280f908825cac393862b0c4a5d8c02c805f00c60184002803d0eaa1abc30d849d09322afc09c8fab1d6e3cf476c8f211c4a0f5c13381db040e3a444068f89003a1fcc3fa8fe30e522b2408d885910be233c43888231112101c04b809525425ab428c85b1124618c40bb837b10812b2631586252ec65d84b1541398c5611043129763135e127424c81392e5600143aa86af0d721d8c3138ec11d7e3a5c765849f040e076c32388d7101a0e2c76281fd112a00741d995ac82730264028803f260a26bc56481db02712b263b08763022606b475841398c56110431297630e4e0264028803f260a03e44d7849d09322afc3b1874d0eaa1d842c981ef0d5e1ae440681e7071600741338139159259647d64ac980a200fc04c930501f21104b95862b0c4a5d8c02c8063000a0f9c1eb8ac91cf6656479f8729197a216446784070a2255043038f34997b5cac31586252ec63c24b5a97611e512b2600283d70c4e191c24f81fd11a22b2478783b307622eba564c005007a189431382070c5e209c0b88dea957f1d8c3a687550ec2164c220972b00b2001401e86b90c4a189c79c8f1f1daa3acc7d48fdb040e0f5c3178647093e37ac46881db104e0e2c0b88d3a8e4f111439349af8132014401f93050ec21d8c093811301f206b425f4839adce04aa262c3d7080d12fe093805f00c6001424e84991d4e3e9c09583d72dcd110606f80e1107226bc7a68f5308fe54aa200c42325950c5e21392ca81430f347b34005800a5d7c002844101420c2c050825b26350c2e12d86250c5608bc7ec40a1800a0c5ca6b93810142189431484bf1f623f2c0708abf061659bcb1e84011c8e068c03e808308ca3b44b6a884d11d2131437e870105a63d42185c4bf197a3e9455f80a1000a0c5ca6b8fb101c23f2cb438e8b00720c2c7444abf800a18943298f4906ae385c56484bf1c8e0284002831729ae3ec407093810e5a2afc232963d1c223b44b4596d49c23001418b94d7270212fc70b8e471e920d5c564872d157e11940508fb101c21894315808303465a1c41b939b016e08bc1508f1a897f028425f81f3014212fc7a48005062e535c9c08cbd0e5a055431286291c2200e441b80672736216c46c8401000a0c5ca6b8cbd0142177c7d1846509063914058800d00225d9c2a984069c23028425f85df1e92001418b94d7270232f4396815506ae1894314966f080238445648e4508ca5c3c41b44bf800a1894314916f062e0014a6b93811e9232f425f4e8990fa07d405044bf8e5a02840aa8357000a535c02286250c5258f42008071090659c4564883700ce4e6c47484bf1f463914b6a8ecd01625c1c94e8e670a2e5a8c7554ac9807200ec01b8ac91c511cb63968f2d2c9d385e00283170c4a18a4b374e119d12068c7664cbd9d5200125bec6250c4e27dc3474ac99c6a599c71d426780a6099a18bc0050c4a18a4b6f80052fd60c5a4d7c0df01b238e2401c155028e3aba18bc6af000a0c5c7c8472d809e01347974317800a0c5c3968f4927fe3d94401932f3071200e353874d0fde2082396c0051d521cb440180510c5218ac0228099006a02849ff9647062e2054b1e807d1eca32f43b0876303ba05f4089812105a618947da8f1d2cb653a24b3cf111f4d200e35786b709491cb64d78004862f02849ff81ef0eaa184418b880300390c5e0028f652c7a028475493ff1036591c31383170e5a207c70e99750c4a189c7098ac9170e0b147ab8f511e9a3d2c335815501c20c2cad5472d800a4ffcb1e8317103e01f47b286250c4e0b4c3968b7d1c220b147a9472d800a58f403e8f651d524ffc40f82d3197a1dac05096472a7a3ed47e18fa71e3a3d4cb2d8155007609a44b343178e5a00140288f65197a01143b186250d4e18a43a68ccb2a0e0c5c200812108b24c12396c0a103de))) (q (ReplayFast.packedGroup 6 0x26fc1c9898693cb0e444f28399131d18c6318839d135918c63188aad873a261a318c7f912ea20b402287d10eda18c43f24aa384820eea548d34314eb4b54c6b4a4192f22444c734a218a6615ba50ec9b3043e269a4d7c8190e69260e02180450dbe190a382c6e70e09146636c851891af1b9c98548c98ee25e4241ec04b107922f697d9786911b0eacc674871873e0e5c4f24861889a514a41cc21b262920363a093428feb114c24747f38c3a4ec23e7c7cf22e91a8e520821f149918c636586d3134d186e04480d11c7e55b2298c7712849146640c87ec897f11a441044ad8f461dec17297dc89230fb493b429d8d8a4c9a10fc77d320102ce06d829d043e223444388bd108e60c400880b287fb10d41fe437b81061044129431f81ae5c02133d4d903f902ae3c6957e81331b34b06401f80b2007c04c8e9903563ac204cc01f00b202640d381ad1df1026600f8059013206740d28ef88133026400f803f00b2017c067800507ce1d843b186250c56044c05080ab1cea396407d80d701aa3bc477184432ec61c9c25f8edd121e3b7c181811b10c25ab2055c7610ec6044c04c801f00be18943158167035602ac06b80d51f6a1824221856f0a1e3d4cbb18e8d04ce3c72055c1ab014239aa04cc01f06f612440d58e6b0ec6007c18f837b092206ac3a6862b0c4a5d8c95180d71f6a3f0c31586252ec6593429f87271d1a00141f386250a0602647d58f15015659f204cc0fb0131124602c805f000a3bd473a8e590a0603ec06b811d1de22164b26853f10ca212c777437b803e00fc3b0876300a23f44050431f80b20c7c7718ef51cea035407180fb1cb23bc424c8eef0133145c04c431f803e1d843b181ab033a044c050837b092239a428b831e8923143c06b80d51e9a3d4429f85171e950c7e72f8e65063e59fa1bdcf5301aa395407d80991cd1028601f862b0c5229d204cc063000a140cb70401f80b2017c00283e70132036c00f80a12c9a14fc1bd8f4b1dc63a847a885171ea606a473e8fe501f656340568b4c86f70dec050801f019e1c9c9ff844184fe5a9a1bdc0a10e4e007c7a442559e7a0c8c7b840a1803e026406d80d101ba01647788e671e9a5cac7988fb11d561d5435787610d721d8c0e48f7b06aa072c0de83291f6e1524406838b0a2a323c1d3801c803f026406d80d101ba007c7338f4d2a621d543b1874d01421d6c3138439281a143c04c80dd003e036c7a6972b1e623aac7b3832301ba016477880d11cce017c3aa81c9037a04bc7bd986d1d9a219c00e80ff011621cc1d381728143026406880dd003e399c02c8ef10d5e1adc0e584a4803f028404c80db01a2110c1bd801f1cbe12640b387550ec2072c28c401f8132034406780a106f6007c24c87271cde110c02b853f2c7239b472b84912aca398412a8e5d064611043aa87610ec61d6c3a6817d281606a47354441800a1894021844114391246287816700be033c00286af0c4a09fc9ba92bf00863954c608e5b29f218bc17c8aa315220dc42d692550039007e24885312e5609fc393844305a21ca400f84ac8a631244393956504aa14c4256ce6f1cca191c72e44918e4e110cb9584910a6212b22adc00507ce18bccac8aad06463a72298c16708861d543b0849d0a33153c2b744adaaca001431286271cae39bc72e8e61064628846718a1f0c5e4e3413c8e5a892309fc22182d10e52007c73844418c5e396a00fc16704fe1a9c028968d26ea63f41b88ab5003d0dee04c80db01a2016472c8ee3093a126402c87272e564d347808eef1d3200141f387550ec218943138efd0a9e14746e698fd2ca5028604c805901420dec30485fb1df10dee06e80591de2182c7df40a18eaa1d8405085b90a91028604c805901420dec24884ad08823a643018eb0895b3bd43018fc2892300141f386b70d4e123c30186011e0911062eb80db00b2017c03180050c4a189c2208ee31dde1c9cb9583d70a2e4d342058d611b9a233c1f688fb0ab5110630686031fad0dee050809901ba016435786b71de23ed42f784a48143026406e80590a7e07ec778409980b238c40fd80a11c86016471880992c72072c71380d71c8a0c7eb26853e8133028472180571c5a016471880cf0eaa1abc35b8761063e152404c837b1c4e12ac06a8e3908821a8ccc34441800a0f9c35b86a703da3944394819f091e5af21bdc05700b238c43aa86af0d721d8c3158629039206f47cc80cd1c7a0e2c40680352706007218fce4b0eaa1abc35b87630eb6189c3a6853f281a391425580830872072498d8e471c7a38dcb4685150bb20ca4660415790ca04aa050ce2d013238a407d80a10a3a00141eb837a814301647188e4b0142072c71340a1813238b405080d51c7238a402f94f905f20c0cab18e348143035c7228e4b00b238c42fb850f0a2e391c0b3831e8133016471881a91c910166031800501b2034c22080592ce2389c393972b1c9e38dc24c8e4307ae191c04c8e2d092238bc07f80a102ae102c453965082af1264721850f0a3a145c7258e470be2110cae340a180b2036404c8e2d00c659c40698e2708825cac71b87271c9e12647218647014200141eb8051019e1d8c313874d1c52055c28b8e4708864dd4c7e8e3b062a559471a83010646307a248c0050932390c1eb8633093a38a4725851d02af5b944a4409981b2) (q (ReplayFast.packedGroup 6 0x4f3a727c03f277d250601f89409c8b00fc92c4e43807e4ca271dc03f2609256e01f895a9c6b00fc9584e2f807e4aaa01ac03f0069021601f80849c5b1bbc4054e29a036477c23691d29c4f05240944e25a4e25b1a02dc03900b5385e37893209c231dc4c5f4d018da23402200c04f080101de21780769be71f5ca394deb9cf200122bec7870af923fe01d88fe852f1a5c14b4da1805e6422405c7871015291e3618a46931f5d7c4c7431f80920c7a5bec44516f934ee22999448a171dc42854cbd8d9a646a601c6cd2bc12b4e3b6949495971b34bbd4ac98b5e51e250ac14514292b0607e9692898b10842624abf84ba5c0a020c79100812aee06996aa956b0ee4b0743e589ee0f92556c77b29352a6e3bd948894f31decae843118ef60c422e2c5c52a3929ce3a5874d0e9e1d2418642a38d420a8a534c6db2b1d29563b697f0949b1f5ca5d492b8dca24aa523c6e526a528e6b1e92b2946b1dec9514a2f8fae5fa2512d8012fc1287e01f844705024e3250ed7690bba4eb250ac0fb023528261ef96de88030384200498788da261a500c14501f61474008966080ef176403b49fbb276507a4f9c777263127b63bb87ee93d7525c53e49e580d6008405f49e18d4a1aac25449d387da48ba2a5c7490e9e152a4e5c22d0599271e36e8474938325ccaf192e29373508496a943c90534d149ac828110525f0218ac77b062926ce069958910b126b60028e3d08da3dea441c29f1161167e01f859e858f097c025814b0866220c16349a78a3a5b424b0c0d312c1004642a88d50186004420349a18c5e140c62843f387ae10841f9499784ea05841838370932700dc068882a931f058c21f856f0f761ebc3e196fb061a569c27b855c931b1e5c3e5498b807e1d5c3e29727050651f24c3c0d92da9260e15582a923411da68309059054e419a351c6a322be0f148ad46a387a26472320c0d501b63fb2318c03b29e114360a5812a8a0f143439d85068b8300fc042937505021f1a166c6d70d020d0203bc1510a2a15849e28948801f0ab4adc800f0191011601f80532791010e1909690807f010c1c8803e80870114021898e808b0e7401f4043a7be0112020c8170b8100fe022877b0082010c6f9803f149a0e3c4d940758f224cc2039c791102e4ef2022c03f008a4f6c5044045807e0e6c75c403f80e601d401f887105a100fe022887113a601dc01f8043043f40741509188808b011443889ac808b010c4c387e3143a01dc020804505821b0c8579189328249fc181894713162334b97899325c6265a03bc80f00ee26e41c7839927ae295203bc077043e3c94166838d13150b361c78076843f01dc1b987690c820b041d6807300ea263416882cd043e1fc40218045077a45f48e0863112861a8c1c789a68d471b0c317927e8c6301dc92f838f139501de3b4864105820eb40398075131a0b4437786310fe2010c022807727be3c94351898f077a28548be91c10ff218bc986407793061da432082c100e601d44c682d1059a262c3bb80730082010c03b8469132626fc4d084e7096a42ac1819180937f1ddc4df49838ed2190416082cd0eee01cc03a898d05a20e642348983137f206ca18498393d601cc01f804300ee27cc27384b5202e0a848c04641931a190452393df14020e644d64641931a0e3c4d6446b8d860eb4377935325f64c92166c2cd131a01cc01f804300ea11ac168918913824022235c631131a2b4c1608768859b18c44c68ad30ed20b044df863108d6282416689b288d701cc03a898d05a21da43188ad32d921fc479293df07790b364df8631131a2b4c3b486ef0faa01cc01f804500ea0a1c364821b059a2b048eb901d1eb21de43208983128a29a42359266937f27044df464180860114c2d86410d825df24e0c631131a2b4c3b487f100e601d41688821058227040228041215242b430090ab08da168453449c18c622634569876905821fc4410807300ea0b442eb8631008a29e44e089c70a0605448e986050b42165c30085ed228e29a454d91cf23aa036425985b1139b4ea40fa49c7808a47448f285a10c0229a423691dc938300fc02180450f7a17f43d986070c821214560971114d126fe318898d15a61da43f88073008200fc022807505a220841608ff5202a29e428190190bfa406a4c6c6310ed226fc1d6898d050e1bbc15d89c1314625e496982b110e208dc50488991e4a2b2c1208a24938326fc318878913823d0451249c18f0a1e244df86d910324e544fd8f25143d26fe1cc898d8c6226cc438c6d90eee20643f447698ed21dec02080431be6271c1c789868ed34f344df46318ed24cec31847698c621da47929399131d1da63188f2510e118c64e08769155a0e74318898c8ed31da43b6876b130629ca318d93d0c61272e4c387f9131927064e083ad13da4f7c4e589e10ede18c4c6789e493974cec4f649c193da4cec31889cb139a51344b1925f2f0e27024f6c9ed139627344e3944d12c6497c55d8ab493db18c45178391146a28543b6993c93c318c44f089ed0eda633a517c391145e0eb43188a35289a258c92f896b12221db4362932725ea07f43c38a39157b6164b944a2f945e0e5479289ea957718c44e399551e4a2702555c6f1155518c61ce8631132d27964c6839f13c118c631889e507220e6c9ec8a1493cb4cec79289e4956b) (ReplayFast.packedGroup 6 0x4c445c1946b26761e2458e4239a6222e0c5798b73054a2cc411c83a116a61db499d8b1d319e2dfcbd28ad293570a9459889ab16122d4c3b68af316e60a94598823926222e0c1db97d115a62c725a1c6f50a752bce5a99311170608e41d08af316d247445a182a5166213b42d68691121a15d434d948d17022d7e37085a513e52bce1528b3113562bcc7428b4295e70a9459889ab15e62c2677e8b8095e70a94598931117061db499d8b1d13f62bca4d2c59d31590a9615289a484730a945c0938f267608e2152c2a51f2e2d0a152cb5326222e0c43889bf16fe2dcc37386c7096a49745b485ad05e225cc39f890b121a3fcc48886910e120a945794ad395e627ec5a149a985d208ba11cc23916fe2b4c5c089a907362c22569c23910e22dfa4d4d855166221c44d2c391170108e658e823917024c445c1878907564bd44ba839b16120e44598987d29522da40b68ad316a508e611c931117062c743c483ab25ea25dc4bc86e7285e2d0c363942f16864c445c183ab10363e2c4d589a516623acc5b48ff3050a5e2a4d2d31117060eac40d8f8b320e2d4c16f931117061e245848df330562da211ccb1d04722cc44d2838d161126965a98b7316620e445c0931117061e241d5931117064bd44bc89110dce5cbc5a186c7096a0bc43848b6931de2d7c1e7948e84732dcc9888b83163a1e241d592f512ea20b411c89a5170250845a949a5a6222e0c37389ab16a63bf4b978b6905e22d0a11cd31117062c741d586fd16120d6411c8af305960b048d94239963a2c245b993290f821efc9888b8307561e2497a8977115a53841ac83bb12fa230437e89a513522bcc16582c1048208e41e991c5239607cc0a384332e114ca69888b830dfa2bcc16596c8a6231754988532189da657a98cc2e706214c4e3bd83670f8d3c962308f24a6234a244078b8107220e6c598985d16114c363bb880f282501e603c8370a60b0b941b38314831b0bd40c68384a5e32e34cbf8b4a8e171b1c25a870aa5ab4b3413a82770f8d24c6276844d07da531c6a3888f124e176446f846e911f0fb4a1194c68ce31fac3f6875129e9005e32386711262233c4478409002e091a95fc08129394ace4f08730a5631b5497852ab94ea50f2951c2d90fe54a862d785ad1b81379e2d785b11bcd49ce37586e724e54a761ef83fea527022c0b9528ba3020c4417492cca4ef03ecb49527181a25a02936c03701b64b2a92cc14b084a145c2b040098296002292ac80f28313b363ca8ecc8d331a6c34c98c4a45f5b5c23695a082eb03fc0ba4bd3858a0aec5e951dd8c4a1de43b351d58d2216b4a3051d18d2216b4c3751cf8b5a1a443fd87fd121a538a8e0c9c128d251228c0c2e5062145be12f9594a28f058cb6c4bb1877a079a34fc279062109263c48691121a16b43ea84ed0aea1a6c34f87ff049225d248dc7930cee1de43e34691923616b44bd975512da2ec48b787fb0ffa1cdc34886ef0fca451a8b7c5ad12f653925d8c5ad12f61ff44bd896d0b5a1a449f494dd0ff5246e438897b0b5a5d542eb91370fe2570c3fd87fd12361e1c3778bb117d6174409e514797da4d7c60751378dd6657231bc61d06060becbc78636a1570ff4b5c98670a8942a63528806a14b604c42850a3889a57fca0f4e8788263a1a846c39103f93a1e74385ab0b5a376499d81fd027e1e8c82c838d19054166172836706a20c44816c271300d409e36c8819272938feb6380891c7d3a1e2d485ad027a16ac5b285ab0b5a3a1a80dc1230629406626b964aa02b49b4b63409d813a02fa743c399071e318cb8f8d228cf7093433d988a84e70a041398e869e231114273413d8f421be4c0b9741083653641278277027a397c22f947b095e111407593ed010904f6a6c974104ee093c20d87a10df2605c7888545318604f40ae8e431e8212ba807c5e130c61c0a804c4532c3603a492d84a89feb1b5c340872e9fe71f5cc894fed88f602ec76c4fdf806e00ec01e8039214a3fcc24190a29fa3409c807864720593f2e340872a9ef71db47bd946331ad3eee13d83709f6f00dc01e844d0d8e516c7bd4faf924e23c42834fad8b4614627d4c3ab26493e8e96197a09f3f1a04b5b4f9b86ae1f327cbc5a51f271b844f64f918b4a14f27bdc4ed2ff13dde3b684ed2ff223bc46e8037007a1b44a754f738eda27ea7b2c7bf28653d2e07f81729163036c12f8faf11613d0eb4483031112217c50a417d82960544846403f807e05f27a0c03f226d3ce601f9986999700fc6654f2f807e5672796c03f26a928de01f8a369e4f00fcc284f25807e60fa790c03f2eb51a7601f869c9e2b00fca494381807e0e02788c03f29f918f601f863c9e1300fcc1d4efd807e61e276fc03f321d106601f841887ef00fc1fb4ed9807e4c4276ac03f2c293b3601f95d29d9700fc9894ec9807e5f5a760c03f31393afe01f94c49d7300fcbe24eb7807e611a44bc03f112d3ace01f96129d5700fc7a144d9807e1362754c03f2eb90bae01f82ea89c700fc2714ea1807e4dc274ec03f2e613a5e01f9738832f00fc0cb4e89807e4dd22c4c03f0b113a1601f934a9cf300fc94940a7807e029a738c03f2cf5063e01f818e9cdf00fcafc4e6d807e4a2a732c03f2981398601f94e69cbf00fca034e5d807e502272dc03f2805395e01f940a815300fc0544e55807e)))) (q (q (ReplayFast.packedGroup 6 0x4014068904e9daf036407080d31fd53b3e3cb93129d8f014407280849d7b034c8394eb5aa7254d482e4ead84f209fc18a437b887a0dea752c0d901a63fa2100c2010406021274dd1bf22a20f1c8e64e8f858a0b04577437b81e20dea3fac7f509cd3a0e1628e7785822ba2726c3cf0796456a719d677284d244e0a689129c5f03548274e2b80ae10d404245638bbe158a64ec15b1939288602a8a20993b0cfc0a04c5b81aa036c7f3412d81f604b2510ce97006a082c952491382a20514867471b828e05548454533858a0b044c4437b80364a6218bc04f062d0426084814082af03c427341438db66462098c779250d046e098811b1e0e050c0ab8fb90bbe1f047e441578bb617743e08fb2828704c40a18f6f0bba3da20a1c3cd026304c408d8f070fbe1f743af85d71de63bfc77b8efb0286055c06e8e33034a06b43e08ebd1cee4aec7738ac105fe216443281770a1e14cc4a48e9a82ef316c7d741438872050c0bb8a211d3505de0a487c11dcd055e21c81571d3614cc0ae856e82af0dec21c8ef302ee055c21887bd1e05055e02588911cee06b40d1856f1c663af4287871b01fe055a448c04b007220ac422c865112215ba0bbc04b06f63bcc3ef87dd0fb6058c73b80390f7a169c7818465086205dc422437b8f7a1f04781826f1dcd05de37e882082631aec35884a482373ab40bb837b0d761ac42eb811b0bb2129475280571f8a06a476781f7086a38bc489411b9d5a05dc1bd85d71e323b1c7418fc908ca10bc7e9819f035206ac76b8e8f1c56393407e815101ba022c05888472736217443496932aee046c7b7855305f205943df8c9d1fba0dc4561831b1e7604c419f8eb49e333f4c767c7df0d761aa43ed85a70356122a756c17706f63ab47f04ec782ce5b62756c5d70d761ac42ec8fcf1d4b07dc956856e9d2b11942d34e838fbe1f6c2eb85a71d05244e3ee875f0d621aa43ed88210e5e1efc4894e839fa617647e24e2f81e61d7c4a0808504f20c44aa94c9d8ebe09ec952955292274aecaa941778d761ac43ae87530956070c0e485490a1e05dc7c78ea51f061f040d48f631d06153617f98f482ef1aeca3d86b1094a103c2558c9d038607240de875f0a9a05dc3ee87db12260e8c1c88cf492271f743f0982682ef1d743a985490aa207bc3f081771f0e178c76b891324be4d5c1ba81fc82ef143c2d693cd1d4a3b1c7c18e2f02ee06a474141779292219cc7a8873072a05da717c7df0eba1d4c3f087db1a5a2fdc66a8df506ee0cc264ec75d0ea605640b3854886f7175c7dc8c9d06f616bc2d68e95027e38ba74acfb90fbe1aec35887e1068612ac5f281c91d2938be64e875d0ea61aec358854f0a9212ac21c81670ebe15360e480e725d238d42a6437b86f63df435d86b1039212aa1bdcc9d0fba1d7c3a986bb0d621aa43a583a1094a12ac07381c3069e0d540b282751c6a1a74717837b086a103c7d98fbd04163e5494395251e3218bc6e94c9d9f8206f476781c303923df41ba8fb9279a3ab43ef87dd0eba1f8464e909906520c84c618f33293e3da29e6c7df0fc216b41d8c3b119220ed45de43b187620ecc5d44fc18d761ac42554f079f823c1c2ee8fe08a6b1a9c35b848a868f0d1c29a4ef79dfe176477b53c9aed656a426253c5905645669d596c6a29f45641e5914ea33f467c12f91bea27b098c137913c86a70d4c05f522fa94e00d28b7c4ed23a94036019961c802b0aa48b7400d9526140c0068015245d28062118a0090134914817846d246d201e40787910eee61a440381cd1011087e806821ea77f1b1c14686e905821d122e7c6fb0b9e64d29dec7d9051a1ba4bc1985e8d331a64c4b4aeb858a2baa98ec56526394ec659d855316794eb6363891111ba11bcc7c87028c7b205431e53418ede4d02307c6130c1e4ea60b280f50b3d3d06a5687f88e8b1f5c25a844d0e12251498b874524cd08960288f408447285442f884911120894111806129414e66106822ca72303fc2178008a71f1adc35784a8a71b169c27f83e3035a0f7c2455389aed656a4204400180965c8c061800110554e162ef983c909b2364426538381f659429c0c51701f65b829bac1670add4dc61d3948ea517505c13b928a8c8718943219773005e083caa55355805e00a414a52918aa650f42d79290a6a716c44b942f7a81a0bdc20e52418fe24d349208b66a69b4d342d685af16b54d365b885ab16c933163c487850f0e331284ccd230b5634ba2b1c42f0ac53fe607480849fe342647fc80e11fe1426606e80d921314d2e48985e2a663198c6bb532985ae02aa201c3fd3156100a57bc6e70dde2bda988c77126d931fe3b88c7f2f51491e9489754a48316c45ae51cb89aa133c04251b38d561a940288057095d316e8d985ad0b5e316a8d9cc650b6231727d7cc7718da16ac6314f9b8ee21dd463e4f8ba70a491a4f0c1cb13c1308661a83b118413ace150862f04713a1657e83b515c52e0e3738860970331641c68d1496e71e545b94b7f8bba176c9204b73b10e1f124d0c30313412da625a8d4a86571e241954b538f2619dcc884b318cc23e6a4fec9fd283a284217bc03100660bda58ec3ed1f5d2c2664a824117812bce317842d2a592b4e485942693576544188423995e62dcc11c89bf17010a963bd82e72c2108e64d58b69047216a45a982a51662) (q (ReplayFast.packedGroup 6 0xe441ce8b2d07220e7459c839d16560e74bb78b28a8b745dc92583c30bbe176c9119245249e125c91d81d903be078487e851728b553d60698f0c88ab1a2c22a54f1b102346469c8d371a4a5dbc1c88d0ca9cf0d0c69c54e38e26538a7f4c6ab0d661cc2512ca251fd2455a34cc5ad09da1a62a72cd35074e3832a71c71f0d7d0d4e0788352a9bb111c221872ea453108c2149228a9af1bd425754c5888e110c39952b9887e4ae27d5c005085a10847d54aa794e22a9c1f68a6294ab1e241d582d714a94996932895f0d3625d43fe54c180a2015c253535d89da4d72a5dc3c7244552de91d95c9235d52b61c88d109f8b1bd47e254a7889a49a2a52c06f00d60b22a50c5a50a31527636a9422a9371bd4bde84a4a7c71a049f1541d8dd65072a4ad8a31779524e9ac87bd2919115636d8681146e138405e8454a91b1b6cc49548986da0212a3ec4151f3d51e609f9168a8e72f4c5a354698bc620c4348546387560922a30c3a7075a2f12246c6cb0471115622a848c8c170144305545ba0fa43f4898955d22ed115622a97d2906b1b1441a53ef80a604ec0ed80a8854f4fbc15382ab20b54e2621193888d531aa435d848aa807174ca3a40119292004443553cf81fe594250ec0e114393ce60e48f388e8f05343a35019a93e4f3a2b1c1550ac53ece37a90188b9f3ecca01412d828a04b222dc45b0b9d1c6e0a6871aa8631154c5d4f9f8dea5e7a793c81f1f3d17162e28f26956b173455a43e588b60f92960c6cd258150be37494a4858f00ec163410b8ba2042aa12c6f53285047e01c811e85471a6c151474781b21d1aa11c3a9329910663cf84189d431af4750526383fa198c69f4fe19fc2485a74ec4a724c612ac02b8e9ca83b1e1498750cf809e433aa05c6b10d7612baa04c5d3267922460a28890a80f51dcb6d854ea02b40bc85e907d21fa40544a44e9ba39a439419091be8d471a8c74d5263894e498ca01c6b70d5e12aa95ac5d1094d084695a8211022105d60488174a7db480c8f793e5878a488a9efd2a11bf94906920934d16f54f6e1d683a7176d36f66de954132e2380a9ecd2f525f61c129ebc2c1058a2bb2800c29b053e40029e7d41704b20ba41884faf9886198c622441780ae5afc20b8faea79b03d4b5e5331ab961c22854c6c30d9208e23f5c7eb0fda1d24854531b888e15ba989c0d701c6418a974c0db01ba478a752d71d03f9316e62d8ea4a12305340a39090a573110c24252a98472198c5c3529982d215ba943c0d301b23fba917c4df09fd46de5918af904822e1a8aac7770fd145361ef84fea007400c8f9503b83565e1272bc74d0ec61d8472b4c5b81be316a801d19b0c8e476a7f0c701244d3ad605e81f9036938be75a8e2e802b035400a4fc9828e5bc2781c7770fd539367268f02930749148f7870124a11da6ca091f28cb3110c273465185825c82122c2452905182e07485c0898f03bc04e44818cfe02121f1c9830ed240ec8e342f78ca20d42122c2f702c648bc17b8163048a040c09281830baa1bec1f181d532450bde7e4880f048a175420986fb0fba1bf424085fd236e4da4acc8efb0f7a1f0404087a70f6607541dc8183007e169c22993dd08f211f4bff82f70d7d12067e482450baa104c37d87dd0dfa3bdc30581811002075404d93dd098e5ed423d84812b4a56643de87c10a7e1ecc943959705ef26a495c865905ed3f2640b92968c17182c0dc4477858a3f821f1c77b0df6129c2558fc900ae0f8c74e92a8848b453437e860b048a110c30396790ade058c0d94245a29a175437d90032a56114c956824502c6205c2b742458baa453430587dd08261bec801952b08a6129412281e70772200495680cd00a23f048aa84770f7a0a541088033022109160ae82450281455630581b2a007182c2ea87dd03ca400c2538245848a5bb28a6c5d50df6203c8a68163236e4552917c4430c0e15ba8dbc5fd0ade4ab48bdc45d08a6169a8aac60b0369453630581ae9fbb505c088460b8c1617549ba92970f4e3f727f5c1491fd5026e04d80bea29316042d350f1a11606b429a500383ca400c0f450cf809643c2845c6a70d6e121a827c6a70d6e123a4d4c9a925754136b0f818d245d26a64d4830ea0770ab48cb4fc18ec61d847e050399d2e4aea802c10131b1400e0ae95c09ff3309c25a8c2e9fd70c8c00a4f61a29a0f2c8ab4eeb9ec23baa7f4d833144a0f248fa4fe785023c624c1c9830ed13eceb1c938e9f2b3ecc7ca4f8b858a0b0457142f78fba0bdc7c595a52d793f861608ae69fbb020c0388f0903925aea7e9d8630e113e0e116957d1f053f3e19a931b0ecd3f2625384391f153d5e487962d04713c2e0028e391eae3acc7854fc588a612a27e0c1131c753ef6314917a9f73038402581472e025bba7b7c04b1edd3ece1e683cf236d3ebe10980349f2b45241e591549f171bec7c3c4ab094e116c20e4eb581be3ad2717ceb501c638ba7c1c62b0ecd3df614d82389327264c9d597649edf0134024903a9ed34cc46ba4f3380963cca7b1ce2b04560ff279dc5dd0bbe479a5bfcb7f1f153cce02490389d7b038475e4f1980a23fe200dc01b017d3c1e02a80849e07454477fc3cd237d3bee4108ef78f2261b21b0c32306c13bce13c827f061d3b9e3bd836d0f953a96752904d01a2400a76bced71dce037406b8fe69dcf) (ReplayFast.packedGroup 6 0x63a109c21325a9468e3c38cc0a1d747dc8d190ea831f1d8c0c78592932701244c951a38646468a7f5c0d51fd546f6357853f095d093612696bea2f31aac359872aa2e31d3c3ab87c69fc33f848e6509b8e36244c84d426b84c209ac8cd4535800a0f9c29a500d84f60d2a088c08300fe04427b0c27b04590a06b9b8e1905021f2a5bfcb7f22e1190e806864296ff2dfc7b0517196fe45c2342c38f2d011a0e3428683010945b61069762a2d7022c0488fee822338d408850438096012482151638d561acc397515789961bd4ac29630a2871e5c47c50998ea20d42619cc3323dd1ee61e783cd23791eb63dc87ad0ecd3e5635686b50e5d3d868bc85d922d53cb61e783c323990416bf381052c31389e39488209bcf03f4b8b96249b4b05d4b01953686430c84713400385aa4aea000d723000220ac42980032a09314692590fd0a2e48ea520c0ff10951d2e3a587530f951ec63d887a50ecd25c652097548fef33143fb408f811e023449148f98ef6576a3f7c50327011dae664855319751b0666287fa891b1db43b5876f18a1089e113831086ef1b4c246430d84ea64920abcaf916463d045c34017802e332c0ab830d002e1d3435387ef29e10c3600b8ccb002e1d3435387ef061a00141f38143002e1d3435387ef02ae53e49508627003a4fc477c8377078634b4682989f1a250c364108fd682af3cb400bc01702ae63446f3887113da1b84186853d1bd238346d48e031afa2dec1f688f9054a05b4bd48acb1216237414b8a2e861b379c43889ed0dc21b04356990b1ec214f43ed8da5058a06044b8838903660e843ac876505da0bd4186981f0cc24f643c38789198136966f28d791bfe369454294e91a8d31761cc8c5c9bcf27b443886e11bce34e41c78b7a9bcf3d841c78d251a3233f4a738d351bce34327c9c6e7261d3d865bb8b6716ba2d449208b411bcf1b9c3c3930e91f331dc1a9c39916f5055e00b88f9228627b437086ad0d4a1f6c0c0990b036606d41c482cb02ae1d643b282f5061a3e541a98de722d92e0e3bb94da86a7177c7b04157a57e055c0da81b9030a04920abc35302ae00a48ab48f9802e14f4c6888f9170634bc84c8d231a8234542a994491f26341a5c1c8f90a7a0d0c8b192a30ef61fbc43886e11706346c6848d1f156233e25c1cb830aa645b41e783cd078647948ff916f06da05b497081b4970734445c18cf6a54723e44f688710dc252228b1d1630ef61fbc43886e125f5458e6168399165923e629e88f923fa458c3bd87ef10e21b84951838f16c94a8e2d592a30aa60e3c11c944916954a8e6db8d5b277e2f8a8b1c8f922c547f61c78b7091f33e4c1d3853d23fa4a8c2d68691121a23e49b68973071e2d329b6c38f167923e61d3869111f223c448682f9284e0e3c3c385ad04724ec459d93470ee24db49d1d7fd29fd4a8e1d393a327761e1c2d787fb12ee23b4951943928b70e3c5a752a3871e2cfa8fec3a70a7a47f42d68691121a4a8ca2d8973169a4ade1c98c4ca5470e9c348890d0b5a1e1c27794270ff625dc95b92a329fb0e3c58051fda77621c41c6838f23f95226a4491411655522697d9489089a514c37386ef178952265938399184d4bee6958d1719f62cb4373943d096a4bec958545b871a30f29ddc38f16b54e8e1c78238a5471f6495152b798860e4c11c52438aa6512291ec6e7319947f65858b03160245d625a92909e2366047885167a2c6459a8b9c2e506ce532c3cb98c8a2cf30e41cc8b38a2c70e341c78b0ea2af01f404081251cb5450e4388016a2830e641c78c2aa27b2d5c1c78d12802f634400b510586de5222815d1052056176c2ee923ca20b45b48b985d922cd434651b87c489c3138426d80849d6b1c4c75a507b879e3d82828c03b00922bce1348af2a057490c2ef92489e2745dc92585db249d389671283c1077e450a712d1530796451200bc017104245dc1e79592802f414400b93a32056389437a87e131121dec173818132165c7cc2a81b52b5e1ab435e829303c20274ca997b91e261bd404e807d1d6a12a439788990f4a5032815d241073a4eea712d249249e45cc37a86fd079e0f348f692010e5209fc9219499265e038421784c32056389483d5051802e4e8c3f0837303021bd40da81b326664014a95945b1d6a379c882905121a2459c06b90a5812254dc07f90a49d6b1c7c4144de7879e47f4077951e905303c404e4017802e379c1ce8b6716ba2decbb78b50802f4e8c95b882929fa060475a81b32666401426586db0dfa47f48b690d122ce10bca8e872531064df48ba8899227a45048ab84a10646005c8b1551da91a1efc7b051fd879e0f34a8f937d23fa177c8ff54fda49245cc2ef83cf24861ca48f652b78db616a40c0933308a6050c7cf92b724b60f6c93096c31c2e0ffa6f3cdc91c1e379c5bc8dc90f0e1bd422984cb02862ffc1d699490dde20bc4bc823725a622642ca925b25d54f7ea13890d0d214e8ea7c93df29e24e8c6a68d211a5a54746829427121a1a441e194fcaa3b516c4108d211a26154c8b683cd078647fc8999218a9fb4e941df836722ad4f7ea7894f906ee4a8695093df1bbd0ddebdf954528b620849d084ef071e0e341d387870d224754486816d06ee24dca1381b503661a6cc4b8b0d0242048c5a480bb08aa2d5c44b877104714f7e2d593dea9f3))) (q (ReplayFast.packedGroup 6 0xc447e64339816626b430081b5135a02cc2fa881710360ce435c876307123f341b3812101420ef40f449ad81661d5431286a70c4e1d344ec43398166175c3aa874d067226b43e4433981661d5431286a70c4e1d3419c81b11bd718044ecc7c503261c9c9e09442867302cc2eb8339135b180484d489b81e202fa19cc0b301e21d842eb87550ec61d343e281930506011408980a1213617ac0f2423d9f4a0012059c74d0eaa02cc3e48f490a86659a059cf350bae189c315823d02c2599c19c80b3020618cc0d18ed70c22186409287bf06ce589c76d8fd92cc638da059c23d2cce0ce44ec85d70d721d8c313862b071206d46f5881f102e1efc2f6801d1f9a0d9c1b681212c4e02cc401889a81671ae43b18389000a1894029900501524fbcb348a291e163e2471e8f0f135a02cc795489b803a0ef444d8a29135937ae19c89d9047a599c2eb86270c56185c7e683672c4e3b6c4c3c8031d3e37ac00f87550e9a1f1479a8005007a189c31492cb130e240428796dd2de23bd474c92591ddd3f3635c87631cf70e2447b4339847a00141f390f11e6a175c313862b035a068430886190f7e0ce41b381212c4e028418596631cf63b6e2dd90049cf7007c71bc8031f610ce60b092cf024a00a419c8079017d0ce671b83392a56078a71bc803003e0c2c7f84deb9e46097479f423d9e6a175c3aa87610eb61894313862b0e9a3b4476d8e7b1f9a4ffc40d8deb04f63e0cb5082f92c4e38dc0dc81af0bda39c4ad0823d00ae00fa11ec7610eaa15240268005007a189c4f7954d2a5e2b3cc108263047a5ff47484deba7fe206c3b18625254a06e42f695a12a0e555489e950f073237ac11c55a1a982332a7e6c5d71db61efc7494edb9da23cd42eb86270c563b6c7e68e63003e5684b50962706163a7c0d28fb0ab433f3476d93ff103600141f381a521165682549ca931d19568604d806b199656727e6cedb27fe205c40d85d70d721d8c1c48fcd2b3b1d8c918d2a511ef541c47b4fcdad423cc276dc7bf0c3206942eb87bf000a3b6c7e649879e6a001401e89869fe33a7c7d84803900648c27d8c005007a5bc477c4e479e6a001477a8ef11c8e39d24c3d821130e3bd279ac005085210ac7d84f31803a0ef451495269da35a1cb4b4e7b800a01647f88ef51de2391e0068e309c6f001471b8f351e62003473d4987800a00f441b982127363ec476889871c8d3efe0028fc31f6a3a340068e489d2700147e6842b000a3f347df8e93001a3942a93c0051f023a04b2e8ec4a7b7035472c53d39dba38c47598f008c1f18343e2860f0f91226e7ec8e9f113548c677a814b1d31226e00f800507ce59cc01e889b1f62549c9184e9f809a012c74f522180e201ac2734ee58db257c2751cea31dca052474c4ea3828e054c75151a1a7b62f5c1d28d068e3b485c2ef921c8e231c4438e519f8ef61d6417295b48a831504802518b84d6467a7d2c42108563e92826c27d317a08ca4c5c7950a8e1d242a4805716e6262a0c8d04d032200d218bc263062d0b1e1f191c72342462c91090e920ce486406a82c6a00f401c8f153098dde0aca96dc2a7239a466c1569062a00f476c83191d7279244727f5c6ad25b5244e87e91af240647bc7f5907c8f9f401c3e782388e371c6c48942f785ee263220ad617209a0e1c20a973ca4e700d472f93d28e931d243a78548a47f23ecac45233a4e64c943c29308a13700147468ed32cba3f0a841c13f026a0dc2489c9132136052c841522da466567491f842d245948ce2178429086248ca918d6f9309a10ac91851ab890246d28cad19523d2097c8d5519584c609b48ca559d885610cc918559784da613266dccdb19ba11ac66c55958ad2159c04255938cee04c233ecb0f160e16b458244818cfa1202ac7c35f18b128a61d38a28ab1b177c9c85589885e15827c5cf8b302109461dc825080f301ec03c558582b256d2a5cc5d51df652e2aa0c78d0dda55025c8c3ad07562e42a36c3bd24490e062e5845d2bea1bd476a94d70ec20e0435f4fd3a6ae2e122f2cfd30bc94d2ea36934aa63f1f543778287263d45c622391709f971b5c7e543f98ef21a1c1fc556d838e55b2a6bc05100ae535aabfc5cb032955f65fc8df70482335aabbc3ad2f6555c615d8b60aadf0b3c395556d838612aaab1c35f1b3d55861d6988d25a23902aacc61f0dda3fcaaa9c0c12e4122ae30f82d704820d641d488aaaa970eb41d58ba8aa8309041d482d706b222ba5f2cdc317ca1fe465f553d87521bb4a5846438ef2190aa9cc2cb239906560ca8ecaaa6b0eb45fb4f938f0e16c47c955318dce547aa96c9791222617a8b4d1690aa261aaa92c7930cee634a40ec81d32c510ee253843b22f1547e3c385b131b94ed69d293b4aa0b1deca8244118df2104433e9744821307ac08481e88cff1e4c33f824b2d7d09363c9867f0499547616086c7285d100e14683a50ca10f761ee8402aa0b44143e454f982b656d276fc0cb1dbd28a61d68a28a9e34ebc2b054e98ef21f12a73c215062152264a3927ea77f61cc92d8f9e91c310c447053bb8df246d29d8c7590f914e064bb8975312a37ca97dc39916cd3b560ca96171da94b563b8809896632cc4bd652a38f261de4aee52a183c612740f351ff86b20b5c1d497aca3ef03042ca514f83d20c640f247b98f72453a0c7c7610eaa) (q (ReplayFast.packedGroup 6 0x64e00293690a1e13147d340a18142000408fc7c11fad028605080010f821f0cb3381ad0241028605a86250c561d8c05086a7016a00141f386b7023e586c9be411f823e3aac05a4121800a18947f18e511d663c8a08fc11f016a1a9c13f800507ce1adcb0d82c8823f02d4000816928821a9c3a687c10fd21f0c08f81af024217ec3198e1882431a9c357872b0595047e13f92e12f7200847974113800a0f9c3128f531faa3c74c5c8f7c816b000405a87c132cd040e0028625189e626c62040b9800a18947ea8f1d1d66392205ac11f1e0902ce967900503b6560a006cf671e8a1c047b840018002003202ccef9079a3daa006d96700023d243a687550a861f22000c6250002599c02c800d034202cc05a93fe816702cc3df8fd6816700040d1800d80b20004b33800507ce189405c87bf001a02cc76e890f32ca08e2059c0b30172016400683cf1ea502e67eb80b3800201640d6966701661efc31280b48167000402c81ad2cce1ae43b1838902c21d54353874d0f8a1fa4393943f1eb63cfc05c80b3024223da05cc04d000a00f40298057100608f41e78ebb1c62400445840b583ba003418540b38b3e03ac05440598002599c0b080b3000a0f9c31286270c5618a402c81032f960be41b396270172422cb2481a1154e00d40438fb51e3a392479b846d016902e600081a300b301640da80590002599c002862501721efc0c9833903ba59947598112832702e43df80590002064c40c86252cce07741e782cb1e15064e000966700b202e43df819303bb001431293d2832702cc02c80010172599c3df800507ce1adc353848b0c4a3f341b68121154e02a41e7932f1e1502e605980592c6a1d8c353874d0fd20004b338755000a0f9c35b848b0ec21894313862b0b4e2a9c7e6859306ce0484b1380a903ba261a02cc05903263be202ccf350002599c0598005007a189402c80b90f7e064cb248fc31e3a3f540aa82690c5e2a94b784193835a0002089cf1b0bbe3c5a05cc001035a3f5a000c0b90f7e0444089800103021a9c4f6959c81733f5c000c1930a7e00043aa874d0171064e29f87bf0326044c0d2800507ce18940888f568a7f3c140c9c1930002003408981930f7e044429f46338d6e18ac31485a72292535c73c453f834a1894185c3cf1e15064e3aa874d0f8a0004393811f879e3d6a089c1b3000a1d8c31286a70e9a044c3f487bf02224a9408f8ef51cea3c044d08edc823f044c353874d0fd21efc088875b00021d5443882810ec216940d780b31ce6020c95f8763254e3f3c7ec84370e5a00141f3969b1da200f402c883710b60f3c73e8fe5013e3b0a089c00101661d543b087630e9a06bc23f85a70b26044c39393ff0b92389a089c7630e9a1d843aa8593000203c408987bf0b92047c02c849d27b63b8a08fc01d0d721d8c1c4800507ce1d543b0875b0c4a189c315874d2b3a09ec7c196a105f2589c1de830b1452608c7c48f2b1f023b1474088e5009a047a089c7630e9a1d843aa85930ae200043e281931eb60a0c24e8045003e0f3c75d8e591b4a3a6205cc7290501003607b8440800302cc00283e71e6a00048459649001a3efc0028625154e3e7407c8a931f85003684d8001800202cc00283e70d6e1a9c0068fc72c6a1efc08981a5091602e48a44113800a0f9c31281a502223c2c1e78f56801b0004059800507ce1adc31286a70c5618a400681a509162a9c73c8e930b4e02e640c82ca801b3cd400281a51c8e0f3c73e8f511e9a003471c4001800209fc312862b017258d40d7976302261d8c95286b91cf50ce6b548e308173000413f80b30d721d8c312862b01720e240d79763254a31d4089c81925c102e600080b30d721d8c31286a70c560e248aa8c7501435d8c952400186721efc35c876301720e2400081110f7e3f1cc1c959d101e00740ef95f728c20f0cb4c400186721efc08880b90ec21d8c0898339035e028431986b907121efc29f8f351da2567440781e3077a0c6c7768049000a00f441593ab0002544a319ce591cce177c73440b986721efc05c81110d721d8c1c480b32b3a203c798833b310a549a05cc3390f7e1d843b18113035e028408880b903c9044600283e70d4e18ac13d94bc81731d843b18113035e028435c838906721efcc1c8f351da202cc0028625254a56742d28aa71f8202e42e8853f000a00f43aa87610ec61d6c31386290e9a4e3c088940d15ae3f3c5fe8eed15525bc4771453f80b23bc40718ee2867318943aa874d0f8a1ae43b186a70c560e248aa99512b3902ce3b180b3067218cc7a48b7d00fe09f429f83112f9514fe31980b30e9a1d543e48601067214fc73181b88a7f18cc7a480b316fa1d343aa87c90c0209dc12d85d7003e593474f853f047a2a02319c0b30eaa1d34319872727fe207c1404633816629bc0b083392f960d9c0d18e712c9a14fc11e88030c66189c31596272cc6599c2eb81a118b626b43df8fd91f61259e4b389d895033b447d84a6f94de06e44d687bf016617d440d8ed10672175c002803d0eaa1d843ad86250c4e18ac3a68e63003e593429f872d1f5627bc540827b1f065a8417c9627061620dcb7c885b1d1628547574a8186720604ace4a6f81661d5431286a70c4e1d346f549d9800a189452f8a6f07da2a0219cc0b30eaa1d3419c87c91e922df440d827d0ec6) (ReplayFast.packedGroup 6 0x1252087c001021d0c16000830486670004199460f80025bea306c00129b517e600095bc8bef0004add45cf80024b0a29bc0010a6d167e00086be8b2700043b3455b8da61b445a5454985821bbc27687fd12f225d49698911262e5c84a6485750d2a49fc470985e8a871b6cb02440b87ae102a29fc0c1080514d635686b50e55123e1d58ae4891728a49928bae8883628caf78bb28323587c0c8441785ca0d421e2cd4b178a32644fd8d0287030004173961915590d863a893b08687331497943398dde5582185d1570e650bf61d494b084df1f841c042559026207211ec0d11c7d01660a48058807f1ba401f401f8ace007a0eec335132d064e97b8d1d2685063e3b892c082731dec75c41218d8e1d12083c1072719047e3b98636822705544e6411180762bca081c4cd201102e62418fec81671dc449840a98f2e4162050c759082d01661308360807f0e9496c401f8e922dca00ec771111d003614d88fe800b03dc2218e88800300fc00080050336003400e80590c12014c00f805700a2064c4618ed32dd239aa002c6b7001a00141f380590d4e00fc0358071003a000430480a10fea535c0e081b68143007400080590c1200fc006805300e218940d393750a1e3ac474698f505f20c0c9e38f1c80b3000402c80a90166066c01f801d001a015c0288071000200140509374816700fc00e800d00e200043aa8761036e4dd40e09278815300fc00283e72116279400640a19da63e9c7358fb50a1e4f2202cc03f000a0f9c845800d003a015c02980010aca27642f98ea6807f0074006805700aa014c00087630c4a189c0d480a10f821ef4b4f92bb278e39fc4fc89ff13c604e412a8ace803b003402b80530002001411e801d007e069c7e18fa71d621fbc746403f803a00141f3800d0d6e1a9c24780a8803b1d34000801d08d21ae43b1819f071206a401f401d81661ae40008763033e0e240d4801d00b200349108819007d02ce35c80010ec6067c1c481a900b200340598f492576588440c88f68167003402b80530002210c0d5853513b227bc3b181a900b201b403787550f7e07349d98111254d007602c800d1086015c0298001000a0f9c302860d0bf2422c00e4059801a000400283e70d721d8c35380a10fda02a482781a7033a0162054c05300ae210c4b340a18e9a000435c87630d4e067c0d487e900b30e2401fc763001a01bc3158625016500764f789d8801b003401f965900b200fc3de801d014200040b3800d01ea110c04286090d4e00141f386b90c561d34054819b034e1fd49f38e3b14f2413408940a980b200fc3de801d01421d8c95d89dd022500fe00e8ccb0142000402c8167001a03d422180850d4e27b43aa87630e9a1f1c13e803e8143000402c800d01ea110c353801d13da44140ee40598d4e00744f68001001a03d400283e70c4a189c02c80a101523d244fb84451e221fd4a2c81a7033a3f040e28efa81530284000800d01ea1104006800102ca03d42cf801d0615028600680010eaa1d343e293a90f91016600e800d00021d543a685f70c1d007602c800103521d8c95d8ccb003a003405088f710e216949e640a180b200040d487632576122a02cc001001a03d4353874d003a110c3e0910506710076000800d033e06a40d580a0801b02a4c7e8001003a02a450f8059001a1a9c4f68ccb0ec60c4400283e70c4a3dac7ea8f1d31720bf46188c7a815300340548059801a047c00e403f862223da006cccb000200743a6819f035206ac29a800d00b2063c31480010bfe169a006c001035614d40d4800507ce1abc3b186250d4e18ac01f92bb046639fc05c87bd0e5e3c2c1e5800d2caa311a05cc001035206ac01f86a70ec64aec3a687e911ed00fe3e087c30222048200ec7550e9a00fc3e48f49003a150c054cf6b07963d4a00ec03f1e921d343aa87c90a861d8c01f800103524aec0d585350e9a1d543e486051e92590c73f81031996067c47b88070b3a007402c8f39015219f42d6838f185902d662b8c4907da31ea01fc001016a09bc3df83431f863f5401f83c5036e599c05c43c5800a1d8c312862b2ec6069c51a8f1d13423a321a1c7bf06170444089426f9fae02d600080b50356332c3b081a9033e18143df87550d5e1adc3b18111254a23dc403859d003a0164137830b2ada1522185c17724820e4c1a1426f800a18947ed8e4b1d663c7a05ac7550e9a1f1414186a70fd200043b186250c5606a466580b3845e48c2054cf551eda0f147c240598eaa1d6c02c40a18eaa1adc35c862b27ce38ec7e08e6d1f32071c8de40598396071c72b40018ec602d4050853f016a0284000830b0f7a016402a826f00ae3eac002803d008e014c00f8ea3106e216ca3f969f00ae015402987630c4a189cc7e83151cfe278c4fc89ff0ab62b3c7b892771d21016605480a100b102a600085cf014202d43b181a3035a18cc1888a7904f202a4b9580e92b2a02cc2c9426f8e4e09bc1318f288e4f3dc41308f3c8b2702d435c8763071259a405a80a12aca0c2c40a83bd0b260072319c0b50c52173c0d18fcc8b9f02d42e7862990e20b2a2e7c0b50142332cc7e8763062a23da2c9ca291dd50c2e05a87550e9a02843e3872700020c2c02885ce8a7f63f4188448b8e9a1a9c19cc7e903b90c2e05a874d01421a9c3f4876331fa0c440eecccb11ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x318243ec3ab154624f4630828532151c1e37381811ab232ec22694531b2a2f84bc38977115a25e448886c724fe1984a6c8db11d6e2a8c62b427d9b7265f46c6827d1bbe16ec609978909da33d40c08eb719121dd44b38e210cff629420d867f10f909f6bc48cf50b7e185ca23870704fa1dd4644470789621e3c60982c10dd21134276944704fa564464482d7115638843c9829d267222a441f897329c214547a7429d8d8e236c4a1846f0e0e0fb433094e91c35064e2cb8193053a37ec4468955872234aa446c5971b361db42d08d6f111a4cec669488d93f62fd214ec1930b2e0a744468379132e24c42dd813f0a8e0e44c6b896324be2ef41d6841b31c924c61c8899731ae258c92f8d170f0e5252446d33b053b064c14e4397af0e32421bccd2f072e2dc214ec5970b420de42ac876d053a2234651429d8eda51344b589631222497c472954b319e0a746688abd17512396373954b17ca1e1c9794559873a2d3a1bccd731b3e558ca26896b12222fe4362985f09624dda0c9c5a106f215640c9984b11ca0e4468148e5889a1b44a56876d11ca16ec09f8547289a4b5c4b5896302da497cbed81e507421264993893113b2243c60448e5aede1a4e1c88d1e832715641bc85a10d26064c4d6876d2ede22d42dd813f0a8e0e445db83ad08360a740fe48b5872233e20c9c3790ab21a4c22681930f5a4b5c0b6944d12c6497c4b5876d0b521b1445a813f2fb6151c0f283a109320a7449883b3072e04fc2a3841b15e922d6a26896324be25ac3738861089a1b1445a83b3072e2bb245ac6e710c2550a1d9c3b331c61cfc97a47ad872227523a1c3911a111a4e2ac85a113ca0de42ac893313420d7ca26879712d6244446e86c50c2e12c4b9983ed11ca1f343e486610ef21c0c3748c068ab34cec1bcc5970b4616842ac85ed0d260f142d185a10b2e15642f686010d264fe44aa848b06f11cee3b6888c89171db4c6b8963116a497c99c896b12225dbc27686c514520ef440e98cf25ea0a7439f87430e7659140b6857303ce07a4c71848b174e1eb420894d90cfe04d476f473b9742323c0fe985924fd0de651489ad06f20e446464379889a1b9c362888d2c161cec39c897912ea248c98b857b06f227561ce8b2892ab168c2d085970ab217b4349835f12651a4e0c0869332c61d9c414c829073a2c82414d76f14aa20a44b1925f0ff22fac75b8b9a8ecf06043b346938d2627543b698d712c6497c4b589112ede1b9c36293f92bde25545d18ca1075a49fc993866129b232a24aac76d31ae258c92f896912d62444bb784ed0d8a060422689550dce57bc36289ef073a49fc3308b1729b22c7a4f7cba7175e536433088d715c92756198839d16290cc637386c52f0e0eac4bc98cf0e721cf43b7839d16760604ad788611fe60a14c858389172e31343ac876506626294629469386be23e22acc5a10ab21a4c1e2d4ad0eda0e441e246938ab2165c2d193f90b4261240c087670d2632acbb78a551ac63adc62346938eda13b41b986d11eee55dcbb79497289a4b5c99385a912d6258c30b88dd0962655cb99808b07da0fa43498cc719ca610467546938f1227ec349863f13aa270e171991490fb5d1c84197248ecf32e46ab8bdf326621844fd8d930ede3adc62a466fa162447c810934922b5156636285a10bae19bc1de876714521b9c90e915f02aa15643b6976f103a3decc6798d70b5225ac30b891109621c24c7380df2b2e0b044e1455994520ef490e81550dce175c4d68861288e1564ac893af239a21f406f81f48ecf24cc3b389e58722341a3b3d5330eda1d9a4eed005257524ce1c88d148cdf1b142cb85a327f216840c089dd0eda2794bb798d712d62444337888d17463284c2f84b1263919be3b698d712d6244446e896312d21b9c27686c5089a064c85189550b52185c258870932ae5cccc7383eb07da09b433789332736220a4f2c5a113ca606a3b3c767292d27962d089dd0b7e511c30b827d0b7e185c258876d1a020e6c5cf427d899e0b9c88292bb06221f34091827d239527764ee86c50b7e511c30b95910962133c4f28c9f13de2f2a4f2c9e513ee2e9460b876f1a0127de362888d0ede2e5c4f7d52d2f0d27968828e4c93bb356c5f182c10b7e511c30b95910962133c8a88d01079a1dbc8df910518b1276654198e2935b0e4467b49a18b52525a1aec35d04c60caa4cbc76d130f0e44685496785ae2cc49944955a4be187c3c293252e3a25541d082852fe524c60fe890f8df251ecafd841b2b6613e472148f9873a2d62447c88f12e523961b58369239523863c991c0916319dcbd7488f921a25ecbaa48438f2a397c31247678ece3402414c76d295e1f9240ec6e71485204e747980e900f134c9bb4803941e40723fac21b00391fbe5e98e7728e51fb636386d517191ec61608aea8f5b2e9cc528bae8ecf16a4c7b4763924a1242387cbf7058237e2000c0010e1d1c4600087108ec300048cf475b800256123aac00129f1131e00084c68e9b00043d647458002450a396c0010f611c9e00088288da70004a7146bf800223e235cc0012c31041600081048d6f00045c146af80023ad2108c00104211a9e00095b4813b000404e463780023e8a19bc001066d12b600084ac8c670004bee40a580020292315c001255d189e00097348c4b000454d44958002) (ReplayFast.packedGroup 6 0x2560f5829d0aca17a41bc83b1048a165c2d0833111f207ac14e85510aca0de41d882450b2e17f42f4856b0ada168419885d70bf604641a687e10eda640c04a8d67289a25a447685050a120fb46e9877901f260bc3538031005e17e43c996c31bb209649eb82cb200503e66b3944d12d64b4c545818103ce07941d080c117de0b04157823f078902560f5829d0aca0ec412285510bd215b41bc85970bfa15ac2d0833132061db42eb85fb02320d340c086c50fc20dcc3e9878f1ef6635c4b5896912c623b447a863f0a0a1424c8283c5024e60bc292934701f217e41eb9793059647cc88e91e31eb21bfc2b99915012a248a1e2c76d31ae25ac969818106e6079c0f283a101820fa45eb83c505820abc1208d8687d303041d0876d31ae25ac96989631ef61b143e9844d25ae0fa407e9915012a5c7432883c518190d361ce8b248233060412287e106e615446b98cd71b86367ca91876d31ae52444b48df111da1de42848115069a0424c2a81e72a5631b4353835902321ebc337434db1ae25ac96983a117f20b041cd867f321631b2198c5c1069a1cec198434d91ca0d342ac45c18dce17043b698d712c6497c47298cb073a2c5a1d8c37903d6165c02085a10762366c3b38db687630de40f5829d0b2e159402081810b420ec46df88291bb90ec60f5837900820ec4c2443c581961be48d598b51c6a39321d8d76f11190de603985970b4207ac14e85650bf617a41e283b10e8624cc2b2874306f21b142a887d30eda640c1c88a571a0e348c529844d0f1e635c96b949112d2258c0b68d41176223b447a863f024e60bc282852501f20fa4202991528ce025475247438dce1cec4c3848b935a21843a143b1ac66159437385c10eda635c4b1925f0762122c65f43b18f0e5dbc1d892f48b83327c659886119610d363b68a7483d707ac44c8679103e15242f485fb2c0a1cccc9f91ac83d7207c2a4856b03d617042b685e90bf6159420e879701d2182cc9f834d03b6395484c48db83b6557a20ec6f51f0d0d363cb80e90c1664fc72a8751069907ae2a485e90ada15ac2b285fb103e07ac2d085c103021bd4a4c8f871fce45e47ba99370d5a1074c858031322d17062a485e90ada17ec40f87331fd23ecc51b41eb8a9217a42b6856b0aca17ec40f88db03d645e437a84ab01d23c6413c894b26fa1704aea950692971deca8341eba67e0ef427287b70f563f9c35381ea91b715242f4933f0bf6207c39987c3077a1a8a454c39b073a2c12411c3ab075a2e92403c39d16591ce65da83a317911c1e90d920b0a0642e22a4c29d0a7f207c40344b3af7651021f5c39d16750a76039819284fb32ec68983a30fae356465d8be11a2636c422686c7058264320c9c5970b46064c13e829d2f7e34b214ec5a303260a7413e82f79a920e3c5c5429d87d60a7413e81930b4616842eb913d096634145ea91a110fa35942dd894b027e1d3c3b28547080a1e5c29f8d8505ee0d9c1c68c488a7f546c330838d306e3122259c5a3032609f414e83eb227a12cc9ce8f932a160e3caf4841b0a7e1e145c3453f9f26542c09f888f0b520e3c97a897912ea4b4c98b97a902da0794060840315f112ce7c986c7089a2f1c69083ad0b7604fc2a3841b03fa187c3c2926b166d0fae14e827d0326168c6a6997d299a5fb214ec5a304fa064c2d0859727f20a749d283bd0bae44f41f58cad1a0a2f54caa8957051a15244bc816d0b524b4c29f81e887d7168c0c9827d0b42165c9fc829d227a1c1c9d295310d8e11341de85d709660fac30084b9051a628439c8ced071a4c8ca6c8c230f7e4a2a39cd5310d8e11343c482df32aa255c4bc897702de05c4c7188ad0e7218843118f7f1dd23de4a6a8fb71046055491f44b9871e2be21f5c7950b76175c8af921d263a511c0aa84cf2b2257948e6920d01be0fac4e644b38e0e1b1c9d28a4f14962f1c64d82c10ff21e249ec897912ee25d44be866125a62444456931711825364c2f97a903fa12cc25c832e8e0f4e94a98950b1a410d761c78b56853b0ef46a68db91b1a65f467a93b718260a3422686c7058224f4710879318260b0437486c70b7e511c30b959109623d1c49d829c84fb064c2cb85a30b42060413e8dfd1ae20d749998cd486bb37e4bc3897d118225dc456897912224b4c1d587890d8e2a7454c85d717ee1c3c93f985f096210c425c85bf0cfe642c63582d706b253841ae8fc907a519fe14286b50d7a4cb4b90427d8326165c2d193f90b4209f46c48db526761134711818119e21e241d58c0f0dde547c6ed95ef12ee22b433f8c8526fe2a8c11b93231c3919fe3bd82e71d822e2ca4e8e1c84fb060499985a30b42064c2cb93f904fa1c1c0c085d70cfe32b45ea83ab10fa359475b8c4907322d2243ec6e70b62514c35085488cff168c2d081930b2e4fe413e870710fa168c0c088a9075a16ec363844d0bae3adc46d896719da19fcc52841b0c02653cba381db311d259e30f878524d62c8a46dc3ad0582143c36386e70f125e1c9ec897912ee25d44be866125a62444456931711824e7cc2f97a9086212e446d8a0729b20cbc64048db86b25384b6883d2865f0b041208667065e5bcc15748a99d6e2e741cc8af890fb1b1c2268f9319922fb43c4978707560b044bc897727b222b4330887d1bae1e4c37c96bf2a3a08dc14283bb3216)) (q (ReplayFast.packedGroup 6 0x47c48f585150a1a219c9cd8873111a42bc45181ab2039228e07f92e901165a040b9839331e922360d491ee90fb54dc83144a389461ce48314845833642ba414c19f23dd180e30191ee8fe70c2410f47e9908a21e23d0d5d923111e76232846d2aae475a3b3c4230e87128c8ed473b892e476a23dc1d11e5902767af80f108f610f404e86d72ea11ce698995368877134421d470185fe5ff2350c287057a50ba292c77b1d7e39941d085248d271b6440894ce8ad3090415d8287115d0fa636b82cd0ef2080440f84e527c60fa49e594648a574de439944f99b7244dc6d842018b4214ac27c868b0d1a137440f861926a20802295c52b09f21a349a880bd1c9d14ae27c8681103e1684534452981de57aa27cc81f26891296296852b09ee13e427a85290eba159c3ca85690c16159428784a50d561af422987e91472169c92291ef247648dc87e90cf2452038c262803d11a223649cd869304b6019c0a28149217a480c1b697a08d2715a42b38ec718665a54817468586ea3d2a337c6852525194666e83a31a69193637682410c99170682d8323208d1646acf8445086e58022bbc5490c2115ce02993f68a4f5b6ca0385670a8d0f861f08d0d097636a429383b90302203ca7745279b4e0e745a844bb96a212ec1cc8c4e8977149c5ed86ef07c23434538877b05ce0604b8f8823196a2d443c4882f0ffe09044ba8da3262e3b046c785731b3213bc1ce8da72e5e12ea2b9c3e11a1a2d445388efd073a369a293c5a90a4e36642d88d8f07c2343499d8cb503022f6c37787f912f24b4cad798a51b460bf45a8452787c234345388194897750046a944ab87225c6c6d343e1871e2d421e2c22b05990cbe3ca863285674a6c11c40978a7a08e202dc4f51e4a4c0a01fc9bf009e00fc02d933b1949016e027848b012e12ac01f805b065e13a427584ef078a0acc1cc89951dfa2cfa1e2c2e70b22354202dc53d0b4616746b4805b1aa50cbe18d804f09161e1c04b84ab25ea25dc4bc8911007e08fc1598da1065e235c33082e7137e13047b487930c4a13fc01983e132a61972197c9bf168108fe16b823e856726fc620423f8faa1fcc1cc8238809f15dc01f84c1012e12ac373848b28a6113c22886a1247a13bc2d7878725ea25dc47a83732676013c94a852714b629745e58c9f01fe0b04451823f3229013e2458373009e101419786fd05961b9c245945308a2112434a86a1247a16bc2eb878725ea25d498b897711ea25e448892d30566154c99a83c5252215cc07f81f309621c040b984a5095221dca9581e1109202c480942b397961ec4c2f92ed05650cbe99d923d02da1e1c97a8977115a1ad4c85838905aa1be41978bcb193e30ec5518d54865f1b9ca298695247a13bc2d7878725ea25f44608977115a25e448892d30aa60f14948938103e612ec4f48b95182a3114197927e8aef00fc260848b0b5e175c3c3809709564bd44bb88f5115a354494a84052676328c5e785770d6a1be4c858d6d154630fa2bbc48b0f0e4bd44ba931712f224449698b3f0ae6603433097451ad91306c7f859d0d5a27ca04bc03f0956122c438837314ce3bf46b789bf1af21e1c2d887fb12f620c44ba931712ee23d427785770aea355c2288553291e4cd494a85e103e603fc21181730982239c43b403f812e00fc2e0463f8c6a0854a6545c190e20e3c5a3454190e2355a01fc0970b8200fc193c38f167500fe193803f0a82206cc834541871e2d0202dc87d17a100fe24586610f0e12ac97a897711ea0c9c17c85af252a10141c7863f09161e1c2d792f512ee23d499a855312ea4c5c476897925a62cfc8b7817102de24dc2279291291e150425e81f1047250cc57483e7080600fc28380c32dc608fc02d88528c7f19842ce8475138e1a9411c97450cc62d122e0c48b0f0e12ac97a8975262e25dc47a89791222025c19387d511ae2cec27589bf168216bc99a81270ae616744e3917304722c4c30e8771283515ce46b8b4109162cfc49b869524fe2ba22a0c97711ea16bc3c3933509d623b44ba87d50c3a1dc44a982df27450c9e1c694fc812f12ac2458bb70dde28b43c38541184e26fc4388cf719fa340c27585530b5e50f4160897912ee25d44bd92d3122223d498b8831266a4b74193859d0bc64a4467d81f303e2108c7168575012e03fc350869502e60ac493f887315850c9e0938cf70faa271c67f8b2722e618743b88339064e322a2a0c399164d14960b6916e89571fc41d583ad23424cec5d1448b891635944df83b287d31e5c40f87d123ba4fec1ef97c88327064c30843b38766359c1f48bcd075a122c6b288711ac60b049b68cf932160b9cb8f86b50522328459e99530f121b2419c93d9048219848da8d6089170e7459e43e987d2359461e839f16790fa661e8d5f07d24db467c43e994be3bf499d8d5d19422f34b8d83a91ace09246a743c589da16b49a543b38f225c6cafe8cf9072235921d8d3572b850de617294cd1d9e394c98d4349869215020f5d5a303d50a9e15391cc869b1e84b5f43318d6a1ab42d095d70ca616fca1541eb94521ce208cc44722f24ab207cc6f5095502560f5829d0bfa02542d0859726761e742b280f92f3a1b9c498848b0d8a1db4bb798d7116a25ac4b1844d24be04641ce83b316550466bb78bbb071e2bb207cc79d30962554349976f2959) (q (ReplayFast.packedGroup 6 0x439428b91db00ee47c40e0911d0396215483184972a6e4c4c8f1401180ee47c40e0911d001e439407f801123d6143400c91e30396418c43588550e71006603b91f1039a47340e5906301da006402a806480330064095c05d1e41006600790e500ee47c40e0911d01fe00448f5850d10d623540e590630122012c02e841f088a10f421b91d723b600f41eb840b00321914801820504a503b603b85d123e1004603b91f1038207348e681cb20c601740b38375002203d40428f0723360ab42e889ce802301dc8f881c103960dd402e801100ae3c82008c07723e2072c8f19313001e43940e0911d01fe07348e6906300123d7c8ed9007084604ac008886b215e0c844c791be80ef003c872805d00ee47ac0b380ed20c6014407382250d3a02148f191db087e14748eb833d11b221bc0ac40ed80ee47ac00790e500ba03b428e91db00ae10e479040ed818203b403b91eb05060dd6221843f0872401a141c05d1e4203b400790e5223a015c8ed812b10d605664a4958a8257215446a96c72ed6131480e91e3013a475a076c845037a418c0ac91e3262601dc8f58167001e439402e8009028a03ec50091db00ae10e434e80ed203a5b1c42988690256143c94b4159837e47340de906300ee47ac0b385a9001e439402e80f508861a74783808523b6466c28e82ad0652273c45289c480ef056488e819b03ee01da0acc00f21ca145407f850d10ce4e6c4398375203a022c14181730392418c1c79270818b14542ec939080ef06fc8e681bd20c6003c87285150aa216a402e90af01f601dc8f180f5018a0214783857300cb466c15689ce80bb0194007805c81374e9c9c1405da1ca026c88e805d06ae06fc0cd8e9b0e0242ba04dc05d0136018e031915081370174007815921ca026c83181c9239a0c84433885b10e60a0c80e81a7158242ba141d1cd001e43940458684813701741ba901d23de06a48578ac122b22162032c05d06ae3932031c35703de393202ec07f00f6020c8df8e3504f60a0c8cd91f3077e4544032830b013601748ed806308ca47bc24191d70ed20f5c1f888c7119e127a031d1e305060c2c13d918900f6020c03f8e35233647bc12d81a5223a018c0a681ad215d018e070803b009a20ac9d5976b00c501768df828300ca0c2c13d9189007601ec041807f1c6a466c02683bf22a2026c8f180e104b6017400496f10bba177c8f891eb0a5e4a6202ec07b00de020c0a38155029a43948f590af0202395402e409ba37e019404e808300120efc8a8809b1ce647ba0a9c1a12239026e13d82830ed20c2c03d91f304b61bf49ac809b02a654ac88e90632a6e214c4698672813b0024b1486f501390c2e8f98009086210b421391e323ae476cb1483db061501968df83bf22a209ec8c4803b00f6020c03f8e352336013414191f3203a146c032840d23e2078483184290862109c39d91e28853036412d93c4881b46fc1df9151203a036413d9189007601ec041807f1c6a466c026828323e6096c28f91eb081a10b421391d723b60f6c141827b01061eec2ae440d84b646fc14191f300f6020c03f8e352336013413d918900760efc8a8901d01b2147c8f5851b00ca002441b939b23de10a488e81d10346439444890ae80cb4544032814702aa053487291eb215e074419d8101223a401402e850f23b6400c214884d081917be24c91da8a3f055421985db2de1146e1df847b9e5a4542214d01d043e5a0a1dfc00f21ca09ec8c4807b010601fc71a919b111a42bc7a1821f06eb06ac8f74159801e439407f80fb108a4472062d0af083e110c21e843723d6475cc8f91db02a20f5c28884072aea2342030c7950f924984b92400f838a070c831888d215e05648e6800f0376447407e809106ea05cc43a887710ba215456091bf012254dc064805f055a5fec8cd82f92d95003e18d91cd111a42bc0dd911d01fa02441ba83bf018a05cc8df806110ea21dc19f889310aa003c8cd40c586ea0efc0b991bf10ee0cfc42a80c523350d6eaa5982c801347bc00481fb22a1054e06c80d3203a018ea9590628013002487280630163076c796406383de0024872805320c6018c88e80b102a6478c2fd854882a706b480e800921ca4b3c048835b0bd247c450e8153047a1fcc8df435b896240740f7800921ca014c2eb91eb053a05549c2873302f21e7410f40b1a0c6018c88e80d30bae42bc0a68f0c80c7002423d90e4801317bc8f780b123c617ec8f585eb23e214548a881470bae0d6c85780fb2706219443c81f500c600221adc1a3035a200c88e40b186b647bc0d6901d06b617bc8a880e1028e47bc2eb81f510f221ec432939b0a365b5c05891d708ca5b6c8ed851f23e2269c214451fa3de068c2f4911d148247aa28dd1ef011610a60d1911c86b717bc8a880e123de051c2eb8f5d1eb242bc07d835b203a07d4962887910f64eac432885b2ca25a4450a84eb0f1e0b5c3ba883f11d65b1c83180510a921544282842908da22021add0af01f617bc8a880e123de175c7ae8f590c2e47ac2f491f10c060fbcb1788792da2269cb5792c52756146c28f91db05ae1dd421c883f11d614147dc825b06b646fc0b48ec710f9180e30191ee8c2f17bc8a884b123de175c2a886170946180e0d2911c894703841f788792da24eac28b84a323b517be3018829223a03fc8f785ef0bfe) (ReplayFast.packedGroup 6 0xc0c50a401985420c0c1114013a2f264da008c957018d003ead8953680130044831804323c6126400491eb00264394008906300ba44740eb91f10a2a003c8a885db0032407406c806523b5017600890630086478c00791510032407400491eb0026439424c91db0a2e283c2ed849d23e1010e00491eb002643940089063001e454402e911d2b1a0314021405d801247ac217800f22a2177c00c901d01b2004c872801120c6075c8f885150225006600491eb001e454400c91e30bbe017200cc01120c6006400491eb0026439428b85ee80bb00640089063001247ac00990e50a2a47c40eb911d001e128c8a84019801247ac0079151002643940a3805d10ca21e400c801120c6017443588d5013a12648eb84c523b5017600990e5001e45444a493cf02a642ba021c5170e8647c200cd1e301c25bf2004c00f22a2004483180090032478c2ee80628033003c008906300ba08940b18169237e1a8c857801120c607848f884990022418c00990e500ba3d7c8ed851d129263d443682f9060222548c49623046a08b49cc919b04d608141918247200618e424a400980264394008906300ba00248f1822502c605a485791bf0032010c8e68499129207848ed851d23e1006600990e5215e03ec8df886710b65a4a004c00f22a2004c872814701c20064857809b0026439400c90af001e4544070801120c602c40ea91cd078e46fc0b4809f23e2051c004851d23b607d421c87e88163027c8f8801321ca0064857800f22a20384004911d2c5e5abc4d396d123b6143c21c929906b246fa04fc01321ca003c8a880e1028e012c008906300ba075c0f08767223a47341f783c72d5e21fc8df831b06521f0c8cd91f30c621e8200cc00f22a20044831801900c747c40f08f2c80330044831800f22a2006488e81d51e5900660b1800f22a2004c87281470012006480e8a0f02f2143c236914723ad006600990e50022418c007915100ba0394763869d087e476c8eb851d067a229c9e74013801e454400880b120c5004600791510022447400c81d121ca051c0ec91f10026034c00491ef03460694857901d011228748f1844300c64a64287938331ea219c1cc96368033003c23d4013802244740079151002647c40ec8f2c8027003c8a891eb02aa176cc5888792756004488e91ef034a5b1c80e4011801e454404880d3002221dc42a80c28023027c0b680c1001e00640f290e501fe45440a3801300220244069817502e615c41b9955d2a6e5b8c28788530636221c1de88051c9a1dec7af85cf05f2017418483072312164c1c79515233648bc12b409f801e454400c90e500ee00440768efe80ef051c069831b2dc50066008810123de06b480e80632b4e087c11e40138022004c0b680c1001e3d7c8e681e903c60ab48cd86a3069204040944011801e45444d9801121ca42bc0079151029a004c02e97fb05f2006418c8e4c8033003c02e91cd0d460ab40ad919b067e0dc2008c00f22a202440698011104a21e2008d0af001e45440a6809101a607d4b36800f22a242bc0a6800910ba21a404f97fb279e00442a982f906b2143c18d91eb237e05a456b856e802705b4007915101823d747ac8abb10a6214442e886910e6004c11b807721ca078c0a393cf00220e843c78019215e027cbfd932102e9006600c806380c646fa00cc00f22a22aec429886900ee4394008831b01fe051c0b680c103ca4eac42888732736034c02480ed12c20c248c4803b0cde00643e1901d23e60c2c134882a8033003c8a891eb1096476c2ef801880ef004c007915115764eac43c8f5f00ee04ac0ef91f100c646fc0ee824323d605540ac4243820229ccb8283470b25018e007806282b3176cc58412b80ee004c007816d018207a4351834902023d7c094c1dd193a14e432a859280ef004c00791511576214c42e90af029a5fec17c80770d46056cb664077801e454455d90af029a214c42e97fb05f2004c02e8345063246fcb5a91892592246c94f4065884a044a009c00f22a23bfc007915101222aec009919b00ca462442980770636221c07682f92a2a087c0d691ee81db058402e837080ef2144439885310ba003c03b915080cb003c8a88abb10a221cc429885d0122019403bd0af029a03f4bfd838d02e50196007915100ca0c2477f406586364b3c8728323237e05847dd4013a336003c8a88abb10a6224c4348abf231200448728065002603f412190af23160c249674065801e454403283a11e59019600791511576214c434801121ca2144439939b01a6473477f81df23e2003c8a8805d00120cec5d585db0bba47ac8f18443008a19bc078901c8023051ca9d400f801e439403b91f10382072c0e6911d20c64734048801110a221cc342401180ee47c40e581c1223a07348e680112336418c15680910191006624b91e28023015403b91f10396418c0e0911d00ba00648f5801104a619140958443087e10e40764011803247ac02a80110a1e003c872807723e2070488e80ff0396418c0e6804b00ba00cc102994f0416462401d8065049e34cc8ed8f210122110c21f91e323ae5dac1eb943680cb01dc8f881cd239a0174032825681db476c8f191d707ae4e2200cc07723e2070488e800f21ca03fc0e691cd00ba052c00c886b064204a48df831b259a527cca78065a6de07aa00cc011001e)))) (q (q (ReplayFast.packedGroup 6 0x15ca6095a52441088600184130596503c110838f164508ee25a844d277908c625893dc8443104c0ee87792da60e843cd84b9071a0e3c4da8b87161a09041c1817906ae0f34330901922761f2c8cb81f903525654115830e83e312d495841dd8836519a055d7ad306a02aa0bcc78d058224fc32692e50d2e52220add76d1252291a001c075000605e40a98d2d0df6104c2ea85d729721e449fe9551186e344c276877b178e0b0464d83a105962cdc364815b117e07741ab81f103fa1e6469f861d0ee20884330927f12ba0c744a342218f22536412287ca83e30a1c364877b0dd201d4528841319361e442ea86fb0c8a1e34120980d0c9a24f4450866124c6113497287cb1a0a193c122840532b60fda0eec2870d920b043748a4f14960f4c0f881f303ba07f43c682410c9a24f411d88af0cca113c22882e305c23e820eec2870d920b0437481dd046e0ac44ae88330cc2253ca6c985f048a3cea0eed3232f9a091469086611e7616ac2a9900e82b70a1c36482c125a650bc0ad4029a85e2102001c5d502f2175ca5c83a100ea000c0148031873a2b9a014c6c5073600a44b59421185100a637485d725a62444c2f84b11ff24f74060859515fd000e2ea9289044260540bc86c50f22175ca5c83a100ea104c37d800300522754ae2896b12de244446081dc80531dec2ea92890f221f743e08599048608c401880290b9e40e2121c76d13a908c62ea92890f7a53640fe85990f820b04374877b0d8a1e441d084130df61f74c6b92ff12d6198c969891130be12c422d8e9d0182076c06682af24e63a5c58482290621000e28786c50fa62e845dc8bbd0eda5714276896911da08c42a887bd0f821424bfa8115000652aa118c6c5177257144b589110eda2724287877b0462090c5db8d3b048e1b9497f86610cc61f2c5e083f92209091e4e4850f03fa5fd420d8481026a151a121d8e90e161b94bfb422182f21b142ea87910bae52e41d080750df609144ea95c512d625bc48888c103ba2eec36295c50eda0884118c2c515cd08864b488ed29fe0454275855308262e843c7896b1222175437d8221176e34ecc3a8bbd0b5629348f382d504473ab41684221b1d250e43728bc10f3207f20eec77b0d8a175c160972930be19842588ee70f960d5c1b783d303de3cec815935b05a23c6469d853b0b4d05e603a817900e60e74597417980ea01cc69b4175856e16ac69540758baa1bec03a4153956a23dcc3a81830b8a05d40a9954482eb171455a8d211a2634146a48bc7096a1b1c209985f1936251c4a188ed113a50e469f8799166e056ea9e81fc82b3104c6784153871e2be42099875071e2c8c1c7857116ae1e3c1c7855317160b041c78b490dd20b7c1d2828d096a63a44a389451286253445688b7113a20c41be95170bce034c1e68da5065904b65ea84b5181d04ae2e5975682531e1c63040ed94160e444f340e5a2ba067481140c789da1134a2e40b78b5a242c4bc880d0ae9027e14e8610813b0b1400d409b8e3a457a032c5a902790176160801b8596002200cc01b20aa00640d5907c80b3503c0044019803641540728fef00b2419402b906d00aa416c029904700da009481a806320ae006402e93c704624a6c84086471f765f544ff839b15990176013807107fe40d4029904705f2285442f891d00aa416c0319057028a006c82a805720da01bc005862d0c7642041318647084e49b433680090dfa343a00ccfef00320be402e401980a6411c02a905b00c6415c00c93c680bb41ac0299047142a2164467805720da0f5c2108053208e0164832805520b6101c24f805d2101018e1508f428033014c823802500de18b400c809a8037009403780630136018c0299047028e015c836805520b601b4037803b04ba006c835806528fe40d4021885f06f61004839406580aa416c0318053208e3fbc1508f430139006e02a905b04ba00ec0299047028e015c836800b0842006c7f79287054220dc7a1939b206a41f4b4181a32095006e00d903500c651fa00dc05520b6097401d8053208e051c02b906d00da01ac03780710086217c00d840100ca41ca031c06d00d601bc0388063250e3af400d806588fe41f2031c2f900a6411c0329035142a217c4658039028e0164832805720da015482d8027062e420404f90572af241ac05b862d00c60fca05bc02500de08ba04fc2f900a6411c0329035142a217c4448039028e015c836805520b601b4037800b04ba081c515822108024b2c7f7862d20e61084b9d906a80cb0be40299047028e0164832805720da015482d802700e20c2482b8065013e3fbc1508a2b11fe221c210884720d65bac05b409f835a41f2032c0df294a002202cc05500a6411c2e08059013e031c0329034818f031c072c1a920f9031e1e6905481630f2c004405980b2027e17c802500de51fc81a8301013708b482b40598136027c029904700aa416c04d80b111660162058c05720da41cc211805500a617044c090470a3a41fc28b907920b609840a4800b08024b2c82a85f3143612f425b8a231f8a286204fd07300ae41b4029805506ae0d2c823851d20fe416c13081490f2e01641a888b305ca25fc20081cd20a90276a3f90348137015c8368053208e145c83c807100da143c28e8cef20fd0196a7d812c80bb145c02e40638a0601763e190788087) (q (ReplayFast.packedGroup 6 0x52044b589111d2a29b49a88ad92d8a09aa141c30f15422ae402784b100ae0154013807106321694536922107f629f422686d9299e0a0c5628f9b07da517c04c91a724562a34323932315a10c66012806f0efe512c4de822d14262b1410d918e861f013c0368023004e01c418c85c3061e132c18e8ae10db21674a6783fb14fa4da40929898863b013c18784cb14da0c642e18a8d0b522ae42588a7d12ca5132187c30f15b10c6622e804f00d601c4a6b84e70b362ae45228a8d14fa0c1e9b4936a81571e4c32e404f809e02ac183831780d601bc16982f0861f01ac03782d3137a0c2e1628008860f01ac03782d31362002417bc2bb13ad0bce4ed8acd0482289a178c53300110ade4ef83a71391094e02a805304a50a0ea678025004e512c3be85a5202102ae027805100ae1bd4a5292b2809f015ca6085a90506013c3f180ab10422aac15b83a10b964d440ec82f100ae0144c7592b508921af417b8a9514c20bcc9a094b313e10bde17b94df0ae90bde3a084ef0ff64bdc1d942f18b522a844f58a6c84fb09f41ce899884fb257c13e42b7a9820a0c02780ab0fc6208417881c105ee0ada180c2ed27650bde2e594c0856f015c55585a900ae01449a898eb0d7a0e1c84682b705e74d5c1c88a3d25ee28ca178c0570fc6208455598d503060604846816d0b520ab415bc39114b10ab61c89357120e28f2055c815009e1f8c03a404f8506530415b80ab101e013c56c8aaf0b962a5c7cb8a6714ee47441d689d6809f5304141880f009e1ddc55c86e70b962a3c2348a63089a514c2e88a7e809f203c02782ac85c7250cc7442ad8eee0b8c23482ac85c753042e5805100ae01ac0378aa1256a2a341718a6d0b4a0b4429991de85c738cc363985f13bd0ab6a6085a900d60154010805100de1b9c16980bf0a6641748c990172ad663a44a1925f287a4d5cbaa82ad13a24c8c4e7404f901e530425a877708d229b42e8804e81570adc055828310410ade14194c11032205453d8ae100ae2aac5668ab3056e2a1c9a8805715562b34375878514d60bc42e18a9e856f1bac02b805131d6112422e9453153d0a0e2df94c084fb0e744ce4257902e095a131c05700aa098a135c05700aa2b44131c6f92969098699d81fc84bb014402981fb31e5095e1af8a7c84a70d9c20b424b80ae01543789752844b1b7c098410b8aca1e7c37c981729b2111c99182770496630c0ae8085027a19e43db87bd03ba5de42668225250656fca0583e508be17e42fb812d006a0bcc085424ba9b2111c99182770f3e1be4c0b813d302a094c04287bd03ba1f0c29687650eba1d3c287824b099a08940788c9722aa4af42d383110c6e4052129c52d27a1092e3a784a5094d04dea6c932304ee15cc09b91cb121d091616597930011054e2ea815284771c842cf41d5aa5607240ea81ae846355c45f542278baa1bf40a94221a1c647b428a91e482eb164c09682e928ad05662ea8d4502a764c403ac0ab00ea000c1ce8391166902ae03a800305ed00a6001807505ee104c03980290baa1e6400180750722326468f8d111a6a34f43c781750aa664a4a48896912da340c47a883108a64b746c184050962350a014c07329720e8400180750baa104c0148c0f1a9205646ed8e1d1b6a382c3ec8dd50c3e090427585532512657c642901902a637e42d591a90f824a5cacc80aa805301cca5c83a1000601d42ea8413072200a20adc2bb16a900a63e98c99178a347c0fe8d111a6a37540ba855309d609043b688ab186a1e4494480290f824a5cacc825701570b448ce83cb233100a63bd8241235202aca0b949f001f0b541884003801e0e44001400f8006003c122815b0bae175494494b90742200401487790442089c0bc84130f320e3c5c34179858205e4c1a8382844f003c0ad82210582175412284131992054c11342218972000a0adc00300e661fa014c00f00061f642ea84130df601cc3c899230742056c66f8bff1c02372413084ab05be0a34160861d0d861e3c27587710051056e00184b902a6175400782450582056c6e88def1b56154c110415b8476000c14682df02a6175400787d90496542c0ad878f2a8e08c2125c35d000508c6361861d05821becc9183a10f22154c3b882b512a6210444f8945285e5c84c2f8d85018208c211dc1530baa003c122841319925edc113c76b19aa08862d582cb23cd003e03984130baa1bec0078d3b016a0884b6983a100060e3c57c8b8716464aa40bc412d8ef63a5c2c940cf80563a5c8828226816b6294991841b0822092c783813527a1003e2ea82430df64cf411096d307426054287800300ea104c1ee85a7016a04b4a6c87bd0a8e076c0e88135256a12042c880cf281e44648e991d920c210841eb800e825b169c1ee97c327ea094c130825d047604b46058bd5180a1b94cb7423b896212d411d8d70825b0a3437493bd0e1211244a184af113a554a05ac5d50df660542d3822107ba5b4c1d0800300ea104c20d840f04a6097405a959f04c204b411d828d1bea33544958dee84c3337c5ff8e0702b6380211dd3f52f8604b4146823b195a35fc4958d84825b04b45ea89d31809097638782c117fe302c0968bd5180a1134123c66325a902d620985d50df6605411085a700060f748e9841b071a091c05a425384fa3672123d019071e46dc8cb424380a2) (ReplayFast.packedGroup 6 0x27637e809c800300040ba412d800204b2067c001019d027e000809e869300042924347800215da0c9c0010325016e000805a868b0004421429d80020a7219fc0010a9102560008094832300040c840058002001219ec0012a090cee00093a8865b0004aca432b800249ca0cac00103290ca6000957e86430004341431d8002434218cc0012209005e0008016862f0004270430f80021152180c001239502e600080b885ef000476642f3800228da178c0011e490bae0008f20856f000422b42ad80023c52153c0010c790a0e0008f0884fb000476c426b80023b2a131c0011d910976000850084af000475f4139800204e2129c0011d6d092e00088968487000426c422580023aa20cbc00105d5051e00084e281db000475040e580023a5a069c001032d029e0008e88811f00042c44085800239e203bc001014d01c60008e6e80df0004732406d80023982035c0011cbd015e0008e5c80ab000472a405380022502028c0011c89013e0008e42808f00044ad4035800200d2012c0010109008ea1384b5120900863739330803316bc3f8943d0761004636196c480030004008802103f60062010c5bf00010066028805303c900564a1989080030004027808f00da000400c8023024a00440358021036e3e5c05f40018002009400a8a0b071a29443cb8054802b098c0128015144e0eac0008a0b159a4c944bb88ad05e60eea012c263000201bc0238015004a0e6c4ff89e300ae0eaca8689cb13f1015e1318047000200543f8882105e1011e0008797008e0e6c4f38055876e0c02023c00106e603b2000c2530001009e03b90f88003011c0008a29002900060388047009e01ac03780d300021c5c16940018d661ac400a87f1009e015c02a8051004e00043788713077a48448d29227054e191c4e84027802a1fc441080270011034e023801501a629441ce899081a7034c1c889da81a70a341c88a2900ae015452889db144e0b7c3fc897912ee4b4c45680d1296a0bca068c6ef05620f2c1954071808e00840128294808f0044a59804700ae01442e5973c808f0044a59806f00d60b2400a87f1009e015c028973d0b52011c4da89db057664b499d800912f2289c410825d25a654f45664047808e0e744c44047802a015c00894b300a25cf42d4992d04fa25d200cc019009d009e29982f7136100663bf972f08ea1c7c9104011802216fc0c08183002205b400a8027008e006451e40478b52011c5288835120e0ab4524992f03fa092c50b4047874e0e4402385d1150d009e0088181009e126c24980710fb6008401286e1052a167a008c01103de066c0cf8027037e015c028805301ca42dc90f90e9241e419c04480d101f6051428e955b0185009e00a81810fe20eb415b401182da0054027805700a65e540c18181074200442cc8a3d0a8e28ec277880b23aa1b9c51f84d314910046bca818302da013c00880270b46023e2d2807190e24882013c3a1002a013c02b8053003201c42fd8547008e009a00cc391153d0046bca83a1002a00640088071236627b2038c3a107222acc8b78a7a80330e3c4ce40118bae01c400a805100a600648bb90fd01a6051c0fa887927560044b914071802a013c02b80530c0e151c023838f1335011e3c39486804f0e445434015802a095c1218015009e009c0479220804f090c02784cb008e005401387e7097d009e1218a7d009e132c0388aa104d6011c55c8a8d26d216ac2a99249004e16945704071808e013c035807108ba535cbab84e6808f00541218047011f2064570839d1379011e027824304d616a455c806b0042009403884e708a6126c0138ae10fb61694370859f13e60a52013c24315b21b9402784b10d8a0c3c0138ac505065b12013c6c50fa61194372861f0486261402784b100ae0154023802700a2089453e96f708f250847e8896b12da023c48888310e121c0c2f086410cca199c2ab9566861f090c56c86c5009e12c4330870305072514416942114f9097602b80550e46196a121c015102e20541214015802a0974141830f062e2b541ce89b085e301bc03582d105e22b1c5118a0513ae1e341d4835905ae1bb42b489b081db03b418c838d14a10c661cd80ec861f134c02742838b4616f43f5425d802a09742d199072896284c56293c7137a086c7d689bd00d601bc56c82d3058a4612129c79704a50976027801504ba17c42f585bb05062a3212ecae1061e29f400a804f00a2014c12e81e5154205b496b84c914d90c3e0fd8014818f1b340634015a9060052183d4552509090e2ea82428507015c0298c50802b2ae418c8a7d002a0c1c546401594fa0c6455c830f15420a0c570805500de01c418e8015158a3844536932326a21a3a00ac28315c20c6418e866114fa1db402b923b00a643f402a91af00a20064190924b0f8609ac34092030c922b640a48323002a4bfa190c5510ba215ca18ec05700aa5d34a5b8ad086330c841948a1305062b8402784b100d601c42738ad908f21b1453e95c512d60c6448894bf063a1984c7d8ad086530a0c570804f096201ac038876f06320c74568832109ce2b6423c98d70d8a1b944b589110e061984112432185060c64187804f0642169c23c822486431a0418c431d80ae015418e86750cb50c76027806b00e2139c23c847d2b250c66187828315c2013c2588ac50d96))) (q (ReplayFast.packedGroup 6 0x283462c844d07da3e6c27680c70bae08742d48209197a4b8c298809901ba247c4938551085e12c499c88f12f52142c1bf808b2ff6217c4738849259602bc12d8217046a130c12d86fd0586027c68791872bbe45fa104cc4b018e3164104862d1f3625ac366944d06263222104cc590d9a0fb4226892511ba531c23794eb04d203742188381011a0a5cabd8208870331641f686cd11ba53ac226846f01ba2494a6385d70c5a3e6c5068a11145e130c42788e327360dfc47593392f2e0a84b40437f89da0fb428581510a0908763668c5907da11345068a110c3a25cc4e094491a8e242c484890d0cc209a421988dd11da25b423794eb0a1612c406e8151106e22141048ff3145e1b8c643821d2902322210ec2550db21caa104c209052e0872063cc59189631dc06385510aa60dfc63185a90f2a27045588661190e525c644877710321f12063cc4b18ee13b43168f9b018e14c425882a50cc238446438c890db21bd440c872a86ff312c62c8c770c5a3e6c1f6844d0aa2154c631879506fe176470883af191219843bb94d90f8a320c40c8663190d0dfe3168c7718b2154c63187952156312c1f68571246a2ac42d38c87103248e2189cc5907da11342d1958f03f60bdc2d489732892242c2a888dd2fca186217bc6130c2a154425880c6854b31dc25a8c4a82eb1134189406586ba01940ba877b061621c45ef83ad03020a949998b5531e232e43c482f6861705d4032887130ba36da17bc46924de00a20bac06510e231541cc8b5480cb0194090c80f05f90196032835d02ea36b43738239058a1ddc5ee809d050e206c1f085ad02420dfa0bac77706ba05d44df83e106fe0976373844d070602da0bac18105ba2d640ba86c9058a1b743bb835d08d256bc6ad90112c3a113425a83e707b60f7c237860d11be519c4a68db30dca63a20bac6fd06ba0b9c203817507c20c2c5ac82c504ba0bdc1c48d97050a16ac5f186e907ed097629e929b0dba1f6cb978185030e068c12e8aad07020f7c7b243f782425cbc6ad430b8dfa05d41f0840b02da0c2c2d68691121a5cbc1fb440b8b5a1b9c1738389050a1ec4205440786ba019417382391b5a0b1437389bf07c216b4203816d07120a14205c1212e5e00a2203c3e105ce1dec91e8d910f2a189403684e907cb0e848ea42a5a9ee064c152406580ca0b764df83e080cb1bf416e880f00c90b761ae82dd16b20b145f186e9050e0c746ad972f16b20e6462c431d8d8618743eb844d2f0663a216ec35d05ba0c744bc86e712221ddc3d898e906ff11a4014431d8b5a5d54185d33b10450b764df84ba83130a4c0c3838681030dfc02b407589ea0624096407389ae0c62018c33d01020c72001cbb905ba2f140188bbb00e62efc0018bc906162f1cc778819177a16b403a430b85ba2f140188bbb00e62efc0018bc926be07f43c2832506150b760188bbb05ba0c2ec0a8bbc85bb0c2c5e382dd00e62efc0018bc90b5a2ee41f2881c861701cc5df8003179216b4373830b05b90f960188bbb00062f241d0947914510c2eb978bb9176e25cc558844d096a242c9d68bc085bb01cc5df8003179216b43738b9306162f1c16e85a5176e2ee4558844d096a2f049d680b6861701cc5df8003179216b40188bbb0ede2a442e887890f0a07f409e8ba085bb01cc5df8003179216b437e803117762b9c16582c50ba247b2018c003179201cc5df8031178a50f44ba9317105a0b745de9427176e3e5c5e3942117710b760c182dd134a2f1a16ec00300e600c4a4282dc80630b7440c8031178d0b765738073177e000c5e485af00ea0e745e3407580062f24a228ae7013a2f1428c90270e6a16740fe8bb9177a1bac16e407380622f1c40d8fad15ce0b2c1858bc48007000ca0c9255102a01d2001c073178a000ca414073854e2f0440a83e5177a01cc5df8bbb0b561bec5dc855328922edc36d84cb26b24d142a18103059d0f962e6933f07ca2f12200c6f928ad0fe601f8d7c87ef53242bc844d00510fce45e98e8851f0f847018acb1af90a2e36384b530be251498b82c10dd2113409094010af20a2c14784f109e66452189c6c70dce514c2d684b523a21a449239281062625c21f8d2570d210c4e48688df02aa10cc2af81f30af211c418988fc85bb13b430f878526ae4c3c4bb8975145a28c46138df3262e0b6c16e94c9269e15d21f5c27120190f1e3d186be864f00fc6c542fd8dfa01963d8801a80530f1c5e582c10052356c37e82cb00122cec1938cf7075a0fac6ac86e7103601944bc92d31222390446b82370cc24eec17e8d5480cb0f840148d5b17960eb41e386e72bde5d54992943d193e3554032848a805300a46ac880f078e1bf402e8bca87df3a0c00d4029878e1f8c1f786fd00510fbe1e386fd0ba60f969448003901e000a1eec18300b50f1e2a083eb1ab10bf617e933b193d0efe3bd83bb85ce0ec602b990a874b1e1c19c4383889a12d49d6437b8d1208ac1a04375901e3c0a1aec35d28b6342a1aec37510e20dd41bd835d1b3d0dee5ec8d9b05821ba41ba89bf0eee0f842348d5131d2250c92f87f906f50df67f5833b2e150dee99d8cb286eb15646ce435d9b362f64160880f003504de20d85b906b204dc2a343598b72042e20d810a86971bbcc9341938bda180430285fd013d05d629e929b0bda180430285fd0325) (q (ReplayFast.packedGroup 6 0x34a4c1b90050f9a20541738311042a0454ae682b5010601ec21283c5019e109c43887e10d5e0fec1c295f50b4e005c0e681c9002e0f2c920817d06fe0aec1ce91bb21c6465c110832319910dfe1d785af2a9105f61f08dbd248210bc110817d06fe40a20bec5150aaa436c822817d1ff910be1ce8dc887f72ab40cd83fa8853135c2688024884b09d4138831081e310a422182e7030210bc21280f103f206ba217c16304a615ba214c7e10c1217ec26e990b030206d435686b50e4d109e13f869e884b0c6495d43df85ce0c441ef81c91c9a108e13c932e87bf642c14886b505ce0c441ef82cb2ec60d947e543df94f2642c1498291155a048c1db83df068a05021efc2e706220f7c5568e4d0352244a1b2c0f72bd50d8e1b18365004900e602580392821108685d8303231910761798732882f0e84ca7441592d225dca37441391d623b492f896928dd0ad640f82b50f990f2e8f683cb240110360b28fba881706040da4407832620821fbc3f7001110060d1801687f7068c0c38345002d0fde1e5920487bf0edca0b416182c25f2a1ecc6db30e10ebe5fc85ab17dd0e0604e8b0085ab019c6c042b5903e14fc0b2820305e6134c29540139f5a004a00ec1eb28d9004e2ff80950bd24cfc2a88201003a165c0098dfd1b723634a248f271c35004e5e18201103e15442b6856b0bd217ec2ff8095003a165c00982b507024bf2009d33f0aa2551c3c382d506ba00a4a008909121a23d44bd85230a42049c2028aab09f20e849b082f300250b563c395470aa20ebc1c082d516922f54377882f075a652411b897911324b4c8fb841c85ab1544aa383af0f0e1bd416a872b002646b4202993f25ba226447988f527d24c5c4bb89732a6a1ffa1c0d33f1f961a0416686b504f20e0478c8ecf32160ef408443afa5fa1ccc16ac6610cf210741d78fe70dd61e2c7f49938856b37042458d952892374200ec3d90bfe02542fd85e90ad6154440f82011786165c79382b51b8237442458d9516c613b43b883ed003a1b3428288ef11ba0a84a7542b58faa15442d895470f0e0d746b88def16de0ad4298801d05aa198410a821b0e6645e46358fb3014e0c421ecc5ff012a17a499f85fb0aa2207c1008bc31b7236346ef859709d63c9c70d829d171e14c4330853532162b721d7cdf51c2651246c243958836042cba3421d83f616ec10e4059859601621c9c57f008d0e0e16587ef00110e06116938b00660fec3e8437f963a531a018c77b0061084e3a8821280eb1f7c03a40cf8066033a118d3d704610d7e3ca852686270dcc9da409f9786027a185c03308010bde2ee874681671b34059405180a2256216dc75f0ec10846019821085b3174420a42c38c8a48ca15ec7d70d3106e60d7914903710a7670d802f1bf9097e36d848684b715944c5417d84be0aa4bb2899310a205f49cd819b1106431a12ac60f2b4d044e070842f022508d6acc8282843b0a743094219888618249ba421784da037c41e42098c46188449741918886222a0b9c6612fdd047e2e8841b2ef202d206ec2e70691031e3ca996c813f159404f40af89fa00d203fc18d032100be033802f294201fc98040ad89961bd436d956f26b101fe1cd978c805f019c0178f97013100be03385a1015e02b41659793043618b48c282332c0e08d401791bb00fe049417f90ac815b02b459c806716be2e3c3f1808d2e860912057c0ad1872019c0578c770b4207ec26485bf2b1e1852057cb9f190e2c3c15e85d7059600245af8820815b019c056838d1f2e3222056c37332c102664108244811b15c404680991a2a0e5462c409998b215c4057408d843a36e2033c0c7011a08240468b8109da026406387730c3a1f5c22686cd07da03742eb8173043612446018d47003a247c4938037015a16a42a8843311be23c4237850b06fe12c49c98219042e019c08f89030a26562210bc4b114ae085c14486ff12750866335821682e702349c9808d018e02645c080dd0ee61ddc40d85a31f5a2e340fd866305ee2e242d488e081bb05cc5bd80dd043215c45b2934d2485086633094d91712198c4388b8c82e71b3410d80b3072634e2046c08d02e503765ac8b8f1c222dea046c0c70ae20234057cb5906160e7c6dc408d8d9a0264063825507362e3c046816d015e02cc5bd85a306be19c2057c3ed0d9a1134181850b11de23742378871137e4bc2046c9bb136e0fb4366844d0ee618b4bd48acb18fe242c484821908662374476847308de0dfc06e8837273602bc0468871145e3e3212ac399018d026604c8173818e045e1cc8b4a813305cc06387730c3a1f5c226825509da3edc1f68cbd13824b8c04c853101ba247c49384b5085e4ce447897a90a160dfc045811704b60b0c288851307b220fc16c82db322a2adc4df8ade85870954063817309da27042988773089a026425a842f25c6249c478837f0ac216cc47d425b87da1b0c1cf9681023e211c28994f084ab031c2b8821d073636e20b9c0c702e609546dc883916b109560b98571043b01945c04209843a2d2a0b9c1731b160824063421d8726341a104c8711b1a4c5410d8b4a82e713b406387730c3a1f5c2268cbd13824b8c2988099123e249c21785d9267223c4bd4850b06fe022c08b8209120221dc2b0851326f605ca10bc25528a1082606e88e70985031e3168c4b1422) (ReplayFast.packedGroup 6 0x1b9c37e8093137e1ddc06b88d70cc202ac034811f02520e3ca6c8cdb03fa0e64bc38c7112f20b9c7f9832f1bc504a61d280d7015601a446b866129b2047c4df8777074a11ac2348d76823f0e9406b80ab00d2235c373877708d60b14c748399071e11a408f81fd06fe3eba08fd85911ad01a64df877700d2034c1d68129023e25f2094c6e72bde468c97a411f91ae19841d68833126a08dc9dd4069813a1fc44df877708d60eb430e82c50d921b9c1a18cc512f225dc4be926b11ba01a447688c1023e0e641c7821503fa034c63882e727aa0c441ab87c107a607bc23484c1080200fc6f1818f07c1034e16286e731d2043a055c3a508d602ac069411f8eee0a8c087c469007d034e1c782608157035c46b866129b21e5c06b88d70cc20eb405580d325ea1e1c9dd92bd29964502069c3ad0d9225e437c86a081571e5c06b88d70cc21ddc3ed83ad0d921adc17680d312f24b4c35089350d4a1ad411b89ed071202ac2c2810f29d9034e06b88d70cc21fc44df83ad2eaa16a49dd9843049a4af4b58824f29960e640bb826b0332117406940d78fe226fc3bb83a508d60eb436489471286233492f889d071e0e6497a9755126a1cdc3c385a9046e035c130813d069a198431a8215299605dc2608c2a81af0eb44a1889d126a08dc92f92f50f0e1cdc37395ef074a0e641c78947119a027436480d7075a250c92f92f50f061b9caf783a507320e3c235834303fa0eec60f40d7a7764c8c33087bf1832323c31a82e729cd024e1d2846b075a1b24373838f0252024cc2f894324be2274af78441126a33b43c3823726463322049c3a5071e04a404e87f10dfa208423583ad058a1b24258809327b21e243c38ced06463322049c38f025212c404e87f10dfa20842eb8407074a0b2c23583ad058a1b9c04989792bde11046768787023e3322049c669050e1b9c3ea92d3316e5b3c06b80930186214c42b88c311d26094232844b08ce10248ec83fd23a504a637e809d0fe220841d2846b025204dc1304129874a11ac1d682c50d9204a424986610e0a0e649ec89470e6e1e1c466863f18c1124e1a68260825308dc95e833929960e6409443a58d921fc437e834909260e3c1ce8d3f180a0eb4143809d080e125446b8661074a384cc50844d055a37ba1d2d3bb29b208dc1d28dd0892b0d243f886fd09260e3c1ce8d3f013a20846028287075a1b2437387d5128a250c92f92f50e7e5bfc933844d1bdd124e1a482c50d921b9c3f886fd092602d4bc38789075625e49ec92d312221984c4884b1073a35fc24a89352a7a027411b8e13080e02ac3c986a10ca65e1224ac3491809124e1c78349073a4cec69f4349871e0d2499d8493137e0b143738d3131d2250c488925f287a346cc778d27089a02da249c3490eee11a499d8cfe86931b9c05a9787075625e44ba8911262e62441a4877709250d261a489bf0dce12d469883e109823784a8f97a91b8a05b412943498eee26fc234803f19fe35d4014932b0f2a0b9c1a48d6a89275e1c4bc8911073226fc16286e718de63a42348c4289231154c7242e38dca5c741714483901e0272240c43d1a7911ee36e847b2db6564a23fc6eb0f0a4c3c032447d8f7e4bba23dc6770cba588c97740a18142195a008c66325c62484008447180ca3452237c1812b5d117ec51800288b73e2c0044457871e309a22ac3a7075a000a227d01f23f511161658813001110f602e8002886318741cc8c78885f13040324429885218040044429885e07ec214881f26ed10be2fe80088853064c0044425a16a42cc2ec90b8846308c4004441b8f4618ca201c7ad22790fee1ab83cd1c490f1671283c322a5056e0ad8bde856f0adc2c7420992224b4c201985f31c6035c1044039804a0dc420f82f900710ebe11c802f16e1086e10d80b2873f03341954271841609c4816953f045d0e4e1c3818d0d6a0a4c20c814085b70b6c4ee40b5802a33941c98ce7016a330c1cf8ce90de62044a04439f816a330c00a8ce5073e2f0c66c439f8726339c05a8cc331de333c00a8ce50b5a2064813944519c6329ca0e8cb68727056467480b5198600546728bc30726336205ac39f19ce02d40ac839319d10e7e00a887119c902d666c80b5199e0054672839f166633a21cfc01519ca0e7c7d68ce6873f5dbc65b40b5b056336200ac01502b233a200ac239002a0e7c1c78c94802b0054673839d04710056b978ca7137e08e466c84b50dce02d400a439f8dce0e7c66c839319ce08e405a82c5128663a45af8ca6873f30744df8ce7073e08e205ad25f016a0eb45d640b58dce5d5499292f30b52338c3c38cc3302a333c2d68cd9023e135405a4393872232541d78ccf031611741c9927b198632dc2d787870aa626e420a94710bc2339447a84b1252a10142e59936875f16b41d783a124ca32da1d7c391192a615411c839f18390e4e3b68cb6864716e4191421d8aca0872191c41b06b2129c2a381c3068d0ad638687190b3d03be03d80ef1fd6642a077c2b506fe0b9c213873500f61f840c083892b5e1ab435a86bd05260b2429a8fcb01de45b418887c30e9a4ddc19181b486ff1e541df43238726041a15ac2e7254a060429481ae84430f3c88b417d879e461a03dc07b01e30dbc0918aac819f1deca668723131901ee214868d05ce109ca46842906da2ab4078877b0d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bea08bc0010032008c0ac811705f200847cb82d4822f1df423481170042509c484890b089a119436e82f909de16ac3eb850f24ba1f6c0c782210aa61dd49b9830b29e60f9c67987970c850886010844d284e242c6db818f85f212d49d686e30dca2d4c1cc8b88804721c4011409d805e31f2011c00100320274153818f044200842a985ab0046311ca24929b18f1008e0118380844326fc4078819064e0a94643418f831e203c0008019004202743bb82a7031e3b9411083ef0047154c2d5802284434a6c2a985ab04422d1c1c7824c8443512411c838f30ba12020c7c0010032008404e85ab0a1e26fc11092972b3221c41308659031e4dd421f8439088e50cc11187c1299e1a9435589e12559088e4d481a908ea27841e5418f854e143c4df8221013a21c4000801905f6063c31282e7137e566492e846f0302642ca7b86ad0f821ef453c8311229a52f2110c00100320a9c2a9822310e2088416597932295088643880010032027415389bf0442615417dc2fd064d088600c8001004216ac04e82a70aa60bec0ef81d903e621c41658221064e0d341b9979306450c9e010855309de16ac28785e1123224544889317280224dc5a583270d3662421a6c9bf05fb4bc41c78b691a0d0bee1e7862923cd088e2878001003200842d582a70aa60bec0d494d110e207e40f7809d09de178c9478917122a23d498b9401126e2d2c1938caf0d2a1a6c16285e50f1e0e3c25e85231a0e049c173985504460c8a17dc9bf24921dfc00b81cd10320b2c90c83c123c90a9e00c925d054e0e3c0ac8470854f2d64407887105fa2d52126d85d1a0502762d2853d2e5e006404e930d18f90276000972f00320084986802e80434974010972f013a4c34636409da4ba2d7ca22880f071a34ba010c09d0042497440c880f1bf62dc46b98df1096a0d74a1c945f11de1a6c087c91131210276438925d08890086010838d0042027492e880f23f9027636e925d299e2c14438809d18d100867c8802124ba4a6c4078d7310e237ec25a8b710daa1df436e8bf90dd2617c4a1889d26760d6c72095252af9008692e8d2f101e0a9c2224019800200843be824d021e11a417d925d06ba143c01f917509d61fc43ea89bf10e2093c1858c691a5600643ba933b12ee53cc669430b90e2093c5c242fb8a1e26fc4388f91049e00fc00c928d284d043e010877d00021e1c2d7850f074e1fec4ba9317021e0004126925d071a0bec4388c68849b0084000850f2e5e00fc92e8871049a0d74c998860849b143cb97803f0f0e16bc2759175049a5004486897b078a0d32126c8710fe249745b6824d1a560b9c99d990b06162fd4a0b8cd30d6a0ce48dc824117090936438925d071e2db2010c24d00021e1c2d7850f24ba0e945af8871007e0d4c1dd8021161631a4218844d263e2e6a010c7870b5e4974a1e84b512ea008498b82c5284e2c121a9c50f16be00fc92e835322ea01921a9c50f16be00fc43887870b5e49741e2897712ea23b498b942706a637b21e2c7fb074261521d2c24d00021e1c1d2845f0a1e49744bb897511da4c5c1e2972f10e200fc1a1942706a50f164ba93170eee16bc287925d021e30b21d2c777049a00043c385af0a1e0e9c3fd8975262e0e94087c4ef2802043a1ddd0a931c22c2a1d2c7870b5e0e9c3fd897711da1ddc287925d074a1b6440c9413299e00fc1a98c66874b0bec3c385af074e1fec4bb88ed0a1e49746f68c692e5e00fc1a9d43906b90bee287925d06ba45d401f838f2e5e2c12126c001049a497417d806524ba0d741a6c5af09de500448684550d210bee28782fa868708e41a48d3c823b03f449c811c849b143c12682fb9f2e00fa126c4eb0aa61e1c2d79175049a1dd422682bd05f64d72126d25d10e22db43fa8dec800326fc1f080012e360d0c1a68871049a143c92e89bf0fc63e5c1fc835316ce37940348bf086a726fc9a98f9312162ddc3b18dfe869b49744df8de9005e380a1a1d71b000226fc1f0877710e20934234834c849b143c4df8c77068600fc5af824c869b26fc1f088710a1e0fe4127838d069a49744df8e0d1bca34d47028a8508fd0d364df835324ba26fc7c992fa868749744df8c7318ca3e4c63b4001ae3626fc1a68b7b0686143c0008389871e34e2000c9bf2e5e631c000430ba53611f4188400185ce26fcb9783f924ba37a422687d716f61ddc3ed990b08de4cec60086b505263384ca994231c121e4c00091b90616368427f434d868626fc287972f07f20f8492e87e30f0e3e4c5b3838f1a4a0b9cc85846f26762fc435a8ccd32a601a419c91b90482378a1a1c9bf0a1e5cbc1fc887107c249746f28e0d0b621e1c4df8e0d24ba3794c4f83a130aa5392130c9bf04c10c8e8f381e120be429487042d387f60f12151c3a50471098694b959a849f1e4c23d424d985e0e3c58342158b060bc20ccc2cb08b5063e43889bf0f2a1e9c3d79599252e0b4c7264173a43a48942ed915e82530574353411f874261ec09f811f30aa07aa08fc13b026a049206bd02d272d034e3f186e70982035c14380690dba1df4234933b023e25e496989112d9e235cc4880d30182198425892b52db604c208fc7f1264a50f48e78cd103ba2f9206bc77708d2130499d8ba91746474403240aba64605cca6c409383fa04dc6904069874a0a1c235861d0d92) (q (ReplayFast.packedGroup 6 0x4bc45c6844d0ba2042c5c486e5048e08e415993ad0f821ef447789192866179c1f3835f03de1414283813f05961dd408a82d3161e2ab41de4023802a00045b28023027e0194c1b82e506ce532c8b9867701ad019600a800116ca2d640118871027e1ddc92e8b7109da0ebc5878245015211a45c6925d16e226fc5bd8b4b06be11342d48198804721c400a80230b4a2d2c592800116ca1e543bb8b5924ba2dc44df8b7b171a01941df8b3900ce2e2405a8afb2f2608e4374828d0639019e00a8b2500022d943ca8b590046169403283bf16720e8c5c6877702f22bea032cb4b171a49745b8844d137e2dec27687d7075e2c3c23d877505ae063c5c4861f0f1a2102011c015164a00045b2879524ba2dc428c8afb2f260b2c1d491c7077a2d7c1df8067012d005600a802300ca0e3c92e847080cb0054000925d00ca495468481211b261a4c95b4023802a008c438925d00ca0e3c6884023802a008c373925d01565cbc1ae8029089a12d408780b681570e641c7842f1851008e00a82dc8043174498340159f2e005200cd2d1261100564388019002a4974010838f1a550086162801500320084000802324ba0e3c68b92551a5e1b9cc7489430ba2497c1cb813d0921008e92e838f19f5008692e89bf071e349200cc01510e2006492e880f0889006600a800124ba26fc00c83b307320dfc61f40198002005492e89bf003236ec1cc837f18c900660008015267621c400c925d004236fc3ca83bf073231a2010d25d0dce0b14c74894324be5e1c1ad80d2803321c492e8dc31bf649744df8de91ae612d436a8cd706b62fe4c2f8943113a54f40558df6802b006499d80148033006401180b3004204e40178023002a0064276879704163504438847b1a9607c414380028417005401081390046006443882890416093c1c6809c841700bc27681f10732321a0f8c6d5089a1f5c16282e319063a1c70a81998aea063c4854139871e005400c8023016600840f88139033107c60598a5714a63a1c001828b033326bc6a54139858a088a059c45523a1008e00a8001137e008c1c7806d073230ba054c7970dba5dccc309433041e082c3df8350804726fc0544021802a00043ed880f004221c41cc8199078e0d9ca67892d0dba45ca010c871101e0b2c11840158032008401186d5002a02cc0f8821b0f2a26bc22687d7049a33cc09c8e1e849b0b1411183bf071e07f2111c4b50daa11343eb86e505c61c241428289050e251498b97a902da52cc001421b8daa11343eb80011bb221c46ee82c505c60a14144990b1a4507c605980230ef6008400c844d09da000440787910d26533c35286dd285216a42ba91c11216244492a8dcd1b9e1b940f840b380461dec92e87db0f2602cc17386250436203c37b837528ea53dc0d184df030e0614510922f0a6e197a10dc02301660b9c3c98019004200543bd83b105ce0dcc813800124ba26fc5458a891bba0b14c85846f050a1ad45f799530dd20a2c8dc831d1b7902ce00c80210046005400080b304360e3c691421b8002006401080230166409c00a877b016a65e410d838f1a95086e22684b530b24b5205ac6dd116102ce3c9877b101e533ca3a86dd0b524704a01838f1a35005600080b3002a13b4c6d890d12f616b48e880b5135e1fc47e940b5a04e1e4c05a401589da636c486897b0b5a2ac499b8014816b0e8405a825729b219841d389c1068502d61d58cc6816713b4c6d890d12f616b43f8877b0dba0974a679357103254945c240238042006427680230fe216b4c6d890d12f602cc10d9463016a4d5c12e830a8167008401185ad003247443f8925d0166088c438825d061611fc61040b389da636c48488ed12164d9446e85ad0fe21dc455883ed01665fe414b88c91406409c4fe4223875602d2011c02300020e64111887124aa317a111c871190d04e6a118c108047008c24183990139008e01186dd101e4552011c0190daa11343eb8399184a093c6419423173d008600c800100425c6c011879502720e644df86d5089a1f5c60d8c6f08f631c4a118b98827326fc3f1862d005e21c41cc8c7300d22e62011c9bf18b900864df887100320004b8d802100460dfc6608dc707565e1c16286e7111e25e42d492d31222642cc488be7096219fa011c9bf0002008c054c38f1a31008e4df8871004602a41c782c50dce0d24bd386610cc6099a054c38f1a69008e4df8871004634d432894a703ba3812011c9bf0daa11341c782c50dce324caf783ab0f1225e49ec88dd0cc20774a1981fd07ce628414c8472804326fc6e58389137e1e544388e0d04a605b4bd4890b11ba0084701828f145e0fb414b40218dba04e200cc9bf003200841c78cfc804300641cc8457000226fc1d987db00420f1c1b3813f09ee45cc05486dd25465f24ac94021804626bc01085ad003200044df83b30443174416587ef08aa0ef48e4406d8ba204fc09e80a8804700044df925507650086cc2801990e200044df83b307320064010802300da0dfc625406d8d923a0c3ca877709da16b406e806d05da30541d58789266e4f644bc866125a65364622953d172901b6037806d022f05b41f2402390e21e5462380dd1b1500864078382803300044df83b307320dfc620400190e2000400c8021022e509c485891102b21fb42328023137e0e645c692f130be) (ReplayFast.packedGroup 6 0x420340c78002031a14ec001053906e600081b8878f0004ba14099800202621e2c00122f50eee0008440876700049ce43b1800265f21d7c0012f110c4e0008312874b000471341578002055a083c001020d0e8e00093a0872f0004c764395800262221c4c001281d0e0e00093f4870300049f8437580024fe21adc00127490d66000882086a7000456f434d8002386a1a5c00115b50d260008cec8687000464d433780023352199c00119910c9e0008bf686470004605431d80022e72185c00117d90bf60008e0a85f7000469042ef800234b2171c0011b810b760008c8485ab00046dc42b380022f82153c00119bd0a960008e0685430004707429980022eca14bc00119e90a3e0008d36851b00046e4428b800235ea13bc00117fd09be0008c1284cf00046eb42658002377a131c0011a9909860008e2084bb00046ed4257800233c2127c001181d09360008d8c848f0004711423180022e3a111c0011a9108860008dfc843700046fc421780023872107c0011845082e0008c888413000463041f1800231aa0ccc0011619063e0008c80831700042d3417d800236220bdc00117a905e60008d7082eb00046564171800231220b7c0011a0904e60008d84825700045a4412180022be208ec00116dd04560008b62822300045bc410f80022cda06ec001170d036e0008b8a81a7000460240b7800231ea05ac0011a7d02ce0008daa815b00046da4087800236c203cc0011b2901c60008c5680cf00045ab40518002344a024c0db2785010e90c92090a0642da003c00111ee0ab40008007156a101a003c7b5000e010c38a8721009213ec30687df08c2167c019802d052901263e087b5102a207c0038369008601443ef82630d7262cc9bc937d002e0124074857f229d0146c5987210e2a1f7c23180670b3e028c9bc914f002e15fc19b833303c501263ef87b50f821ae420d8585002d010e000800701661efc7ca977111ed001e05987c10f7e016425980710316458c7ca837315ae01e4028826b2b5e0e1c0ef81cd0dea3e5437e85710c563fd405f81ad2a565d447b080870e3638bc9168043009202b405b80b51e66001c82140b7a112435486683031bcd02d638d811121b2435c86580b5210902b681b90c120a24312024c71b0096012405691010222440a056c04b016e044488680ad212502de1e79114815b012c2818111042e4422024c04b2a0203fc0bd887510ee20ec318826d213e45fc8c185030239010ea80922d1c5e1c6c02480ad016e012c02140b7a12e441c89491252a1244b2021c0ff02f621d4439885d275e20ec43d80b7213a010c89c40b783ea05f413291e923c2154c2b140ad816e434a024c71b015a012405bd0c921e6423c87790f7016b03f4a884049809241c4824958d20ed0126ab483cf2235001e0258049000e40c48209511207d02b682991072ad2434a038c05903161efc0598f9500b209ac1c381cd04d601c43ef80ac81671c7c000826f11ed02b608281ae8157134407c40a9800261fa052c0012f7d025e177980880db0e541ac932329b204d41a382770601019e38a87210149017602e8067163601b45e18b1680db05645928ae50dde01b458c8067163621841008b1280db00040338b1b16460e44b7f8b1080cf05640368b1700ce605458c4067962a00040338b21164a16b4591806d162e51ac3c2935f163d019e0008b250b5a2c8c41a816d162a1db4033406d80022c945918787012e01b4592409796320c9458a405d80ba2c82036c001164616bc3c381830b9604ac58a8b130eda2b2420a86d103de23d4a619335074264aa033c00115ca1ba459198d725562a444b18b170f0a497c58f834b0ffa629420b8b1080bb000437e805d00ce0564410406780da2c4403396ff1631019e0008b2300ce0e6c57e406780da019c588406d80020e44591406780021bf4033985d1041019e0008b23102e2c940c08253162a5dbc58b405d9642017457240658002100a02cc00111ed00fe93087ca8047008c809829b2015008e150829f22f90086000882100b1005636d86f526b2040c0564001ae36008400a8001169a1ddc92e8015137e0084920800116ba2d6c011887108d22d84032803e8043005492e802100ce21c45b640678046005492e802100da019c596406d8dce1bf492e89bf16ce2d7c99d8b3f1632204c1f94067802a4974033838d1609019e92e972f167e01b4033897880db4974bc3806d1631019e92e89bf16ce1b9c37e8911102663a2010c795004600544df80211346267c1f084ed00ce5cbc1df89af16822cbc5bb844d0d8e01b458d978712f225d498b857b02e205bc1048af080cf26fc033887116ed019e4df83e1160e13b4033933b071a2cba033c9bf07c21dd43bb87d516361e24bc3897729e608fc1c68b75165e2d7c05a4021804600843bb8469005221c400a842f16aa00540ba83a716510086011801500ce025c99d8455267616b48e88021164e0e345804021a676169428c80a9071a2cd423b8020815314647c58020812f1ddc00a8097074e474423480a8812f005404b91d101522d7c588946315fd02a658994631601025e00a83ad091d019e0118795002a5cbc06e89af00da019c1d583a71621019e2d691d10441019612e8ab10471008e4df801516f649745b8800116ca2d6427687770046154423488711696))) (q (ReplayFast.packedGroup 6 0x1ad41488293068a654c44c9855026203bc398937907bd04c636d807b05ce04c47fa872f0f7e26aa098c6db05ce109c08182c881a30564006839d2676034402e83a907562bea068c00d012a0b9c0ac8041026e0e74c85828505220a4c02e9953068a226492081310d8225e44bb92d3115a04d459f8ae9168a122c12080d124e904d64ba882d12ee22b44bc92d3026e0e7497b8b6b15de507c12080d18e7a0342098c0af16f62e245a58afb0ab62d94aac8ad2812b003499d8159008204dc1cd839d161e2c1433e8b9124ca2c0a020c00d008204d400681fb012a207c0774095873a02540a88244812b00340c095af03f6025409a813b32160a4c01a80f12676094c0a081b50d5a0e7402e8af72bde25d4416948104720dec0988ec702ab16fc0f24135801a0e6c1ce933b161e2c0c02e8e85026a1db4c678201161505461e38b5882770614bbb41318d0e0fd409841378652003209acb0116062b8c7b98afc825f0d1c3e08614825b0d9c0f54127895a0de2006c39d072204b4597982b07220e740968b2f024e2cd4032876d02b22ce4362800d2ede1f94aa1896324be5e1c02e8137092104b61ce8391024e2cd40ac85d706b210f2093c391073a01940939543025a2f0c597412d80ca0e440939543302a0e441ce8159167200342d6845524c9049e1c8839d02b22ce4bb78b2d024e2cbc0968597103e07ec8bb412d87220e740ac8b392ede2cb40938b2f0b2e07bc40f85b4824f05641c8839d16721e1c3b685af1592104c1e197cf29860f9c3e883768187022411e80c30732528a092d24f20fa4944004918f235e48dc154862f180e2fec2d785ad17d249f45f9411fa0f6548208dc779040213943e882cd0d024fec21f87c707d251dc18241138b5a16bc17141058f62056a075cfeb059e14d2071cb27073a05ba06fc7cb000e1f1206ad00525760b6c0ae981e815f2dc41ce822080ef1de4340898c80eb653c1c383850d6a0a4c17a82ed083101860308203252d01860fd80a326ea111c0af81a9228e069c10c848500ee07bc77b8061039602bc03a87c1083a202424580291b1635e4564817c815f1bf41ac80af001101d603a835927d901d621c844722c663aa030c07702be3bdc9ba8439088e06a48a381a70432066c03080d5293612141ac807507ee20245428d8a81ab4dd422382190dfa0d644c14061a28e1f0420e800900c202be1e08fe080c3202424280611af2046c12a40a3ab320b22049d241073205da03bc1c9039a08d203ac58d22e24dd2030c809043e2d1a00dc3890035011e3f081810252079201dc03b03de1744789403b808e45dc01d812700c203cc2e8898a80c300ec0a5850f0012018419d92450bb2038c92781cb0382073483e913124460aac45d817e80c300ec09393eb240607349f240478076049c3ca850f0f9a1f143a8877b0a961d243bc926122ee072c0e081cd008e052c0259251246e41f48988009086600f406a80ff04da50d2023c1650296049c0299441086e0c6c1aa9223025e4b24433886b10e6011c928923720fa463c134831e808f449c83780910d0900ee023807521fa04d409d91770076480c09294bb21fa143c0ef81d100c2024a01dc07522ee492c0aa804721fa04fc09a850f1f765b2ca208863231e46bc00492510076013406f95971e26077ca16404780ea1e5487e813f026a1dec3e2924b22ee0554051804700ee03ac004907d015e44c41e4922303be3c4ca7a40afa1fa01d43ca877b01461f1409a8077001245dc0e883c92445028e8bb924b0a1e5824089924480eb43f409d8135027e071c0dd81c5038601d4287924b249e44c4911907d248a1764bb58853023e4ebc85e81512b1101d63ca850f01ea011c09280750e9e1de42a286530127492c89890bd01fa48dcc4c842b2dc101d63e4833b0f89011e3bd833d289e1f22011c5bb03fe096a006c391100d001e01187df00ea024c2c0857f020a166c0d780070b921abc1e540078126172401187df00ea024c2bf81050f821ed43d4800706ce02bc38d859b0b0206bca9586b90c4a011c3df83cb014600341f040af8fbe171c3aa400d8fbe0c14174862506da0d9c17c8e2f077a07ac96680af22ca451489a800d227d02bec0285df079e470a051c7150e42131a039c4d100e5024e00380230f6a1ea41b387df0306065c319875504d6079c1de881502a501d60238023000e1ea43e08093102a172c2c58075002d024e04980478046001c1b6836f0f820cfc2db80470c2200ac121889b030606d2047c7df015e04b2023c5b7044900e6242824b2539008e01180390d7a1ab4003836d0f7e060c0d4859b0b96065c952820d008e52f405196db2e79008e01c86bd000e0db41b387df0f521ed43e087bf25f25c64b8a8755011e060c0fd82eb0b1e17340e59379061a0d640f58f9509b61abc0db830900460b1a01cc03931a105162c382f08073172c00387a9042a18140a287a9000e0db410a823b00724ee211dc7df01e60b441e5871504750b4640a82d0828b1f7c369809280731efc3da87a9000e1d943ef821503524a941b384f50eaa18143e083d3102a166c0ca836d06de0d9c0fc806507c264dc1de81eb282e3d8c21287070072176428192068073484c8e290e7232a038c0a2803887c302a4597839d051d02a61c880a887a71814049c15306b1000600080928797) (q (ReplayFast.packedGroup 6 0x11211ed47d008908eea6e8044846b5314022422da9260112111d49b0089087ea4680448287050c022421d9f66011210dcf9f0089085e33d8044842709cc0224205859a0112101d70b008907feb86804483eb0bcc02241f1a68a01120ebd4250089073e70b8044837b637c02241bbb0ee01120dbd87300890696be08044828f051c02241a18c4e01120ced3950089065e899804483274d7c02241878dfa0e220c2c7d1008905f64fa804482ef22640224173a7c201120b7c4e50089059e340804482cb1bf41ac41618cf201120afc81f0089056e392804482ab1c8c02241538e3e01120a8c7190089053e3898044829b1c34022414b8dea011209ec6db008904b636b8044824b1a3402241218d16011208cc6fd24a5041e394804481f7135c02240f789a20112075c4cb008903a6269804481b71cbc02240d98e560112069c7330089033e00680c2818f642c07781f901d5030e09080b130aa0edc14c83b904de0e8405882e7018e0c2c0618181321601ecad799530d6a1af444c8323019e01ec3c38fa912ee23d4a8d86610a6a207c13b85af252a0aca067c4050209031e1bf80b081870034090800d0186615405840c3801a056406183a1008a0edc14c960b12ea4c5c4bc8911018e0b9c010801b0242064c46b82ad0cc20c9c0c0990b03f6094c09d95af05661ad4149830b32a64d4c8da817b0646092caf680d2818f003418e83990241030e0ac973f04dd02c61cc831c815f22a40f840a18eb20282056c367019d02ae3ac8212814f10ec05540a5902e0ec204ec6e7264a25e448892d305621a5c15780c10dfa1e0416140998f1208fa046c5a1099209f41984045801a0112024c7790cee0d04bcc86a52e8901160a98021011a012410d8099102e0294123824f29a625d498b8045015a25cc0be8565032607ec7704099843a0112046c04902a6091c1cb85a9008a1594046933b027a57a40528223042e1014a8d8661071a60dc16e408d808a012410d8153048e0e5c2d482570f12023416e82d703f601b410b861f1f5225dc6f980ac811b054c123825700920e5c02285a90ef607ec04f806d099e135410b8319018e19847a0824e80936054022c0450302023402487f10bae0082024c04904ae02641db804481330bf404c825d0f0e16fc0fd81e90182093cc5186ef12f24b4c2ca80da80930124046c153048d01263f8802104ba1e3c0228049043616c412783b50dde1ffc4bc92d3030207ec18d80db05960e242ca8429018206cc802815480930114b7f87f100410116111838f01b500de0d298710315002e00581a32445002e005808d22be0f348fc827f2a06488c0d290252176002c046915f079a47e413f803721da074c0e78045244a41a407b82f7242d00de046915f2446069481280d9217605341e691f9006e0be400580fb142a216c43d81f50092030c834408d833e488a01bc08d033600da046d15f079a47e40b080368093075c07480a702e500de02c90bb0016587c01b804923f20f3417f915f033a002c006974f2efe0662024c00b006e587c006827f045a10840cc95292efd00de15c8aad2a724de4077400b80120274812829f011a3cb48af801f243a07e40059225006e070c0de90ed224614540a58883270e05fa01bc23d20d1002e8128037003e48740b280090382072c0e39123001641a48b590ed0c36052c15f92db0092107c71a409d9e5a457c0d59222811b02c48fc402f86ea02bc14e808d09da00bc04e848d19d2301c8ff8e14820b053cc7540f586ee1f92079c1fb020d014e185826500a6082417383330f121bbc1dd897925a60604ad7811532a654f444c826680a70e6408a40298dea134408c8b7e803f07ec01482190f82007c079801f0f8200a422180f500aa0c643d787bb000a13941be805309ee5e2c7de405380fe0162014c01f0f8200a42b387c300a61ccc079d87b024900a608280f30916056400f816703de5664014815f01c604b40069371049904b6006828a81e7007c0b3959902be1f040ac9375087e007c0798151025a459a079c0f30f82007c0b3959926ea10fc0ad815fb0aa4cec1b8415b82a200341d38223051e0bec8ba805082a348349119217035611b481241358766000c1d6826281e71f0c3e0873301e65d2405341058f821f0c09a87330db603cc0538daf087e041209bd2df00b104d60ac8125801a0082052c24701330eb412740818632016200fc7c1003e15440e6808102b20d9c1de4093814a0bba040c3a103de642c1dc819526f20df404c8009088a2ff42d69468803f1f0400f816700de5104004406fa676016200fc1f90572059c0e681c5003e018402c83b70772065420696cb012642fc87f91b123220a6c7a1401f839a07140b387af0f7606fc3e181c9003e0cb471a827b00b20ee4ad7808100de1d9417a854f2f32194c19593e703560492098c30331e9041e009833e820b40ec24440ed91a2081441340a3a52e028a06fc0e7131503462db82b72fbd01063bc80df00821f2204ac08529150106340835880730d8c1a8400d801a4cec1ce815900ba010401c8359026e091422282cb0f1200245fe8325020900e60208137001a025406881310db601ec07887e10e8a0d9ca688a79007256bc12980ed020e453424340398fc21d140c381a303420c3c01c92b9306d04c6006809501a21b6c03d82e73216) (ReplayFast.packedGroup 6 0x6c14e83b70017561c8e34003844e006c0b281fb0002027cc1580650502008400682c500160c6c3cb838f00221f840c080a5076e0bb496f8003013a561c8a291130d5a01a48e180e12d5e190c8ee90df021a4532008c00b044e006c0b281fb0002027cc15806505021b9c00680e305f60bbc4bc897709d61e1c2d8891111ea4c2c3308059011a45a4c1b400b844e006c0b285bf001a006c113806505020594c1581fb0002027c008838f068e1e9c3d9806d0756011c0058058808f25e496986e7014a011c06080b080db0e3c03640118dce5e1c07b4001844e006c0b2982b00ca0a04373829d001a12c400898911286497cbc3800101a203de19b9367066503461c780d10005038e177936705f50346258822700ca0a0437398911286497c0b28607001a01a4c51838101a24a8a000c4b10dce62444a1925f2f0e0e3c28780e307424c94001806901ee4cec00040f783ba0d22071c0e300db0d0c05280de8023006c11381650bea181c25881fb3056019414086e7053a003408e84ed01ee04543ca84c900da1354267804f01ba00441518779049e040407c8199011a0c64512410187420eac071805c81f31dd43c287d525e625dca79838d00ba4cec08740f7b05604747c984c9009d006e006801a8043003411385d7004103b61c6820881d313b42d683f080cb0034032807180e20e640334065814a019204ec09d08a9000e0678002814b0294c2a40e383f604fc87d40498822519c33b8fdd0091013e006804f02b20932063c2e1138502be03d80c6813b0eb4067404f801a04ac04e804f0516038c0ba80af325e16a42d6819502f102be4bc92d302f603a407181750f1254f419c8237015d03a602787f10041038e0718171073204aa071c12b2e3e0272027c12b009e02761c780e2809f013c99d8174809f013c24581fb0b7601b409c80e902f60eac12082c1013903a602782730915013e1d5982b02f2013c0c080e905be038a027d82b02f216c4c97897925a607ec1d585bf02560e3c071817b0dde16541cc80c102e207a4052804e81d305b40c0857d01c502be0bb813881170034021c043015d013e0c081fb0b7e0794ad780f3011606cc080804e816300342ca80b081cf003410583990461037e006805d0732083a062c77b045207fa040c0810f91022e07480f881030a6c3e54023877a07ac011406b86c21f3418a816722da09aa02dd9510495015e09e8015833a0052025d81f06a1010e1cc811c807b1dec0e74023807a079c0f680e70f2a008c0d481ab03ee015c02185470e92012caa78d2903165b4c0b281b7043e09fc7154043ada6079c0f680e7065a010c01e80230352015c0b2879500b6062c1168ef30729015e073850f1316007c02b40238c0a008a021d6d3007a175c0f380430ace0bac0d5879500d61ecc3de816500b6062c04083a504f20a6411e855c80b7016c76a80588103175c10f818a80d700f40f380430352007c2878057a1da47e42a690ba808754643a485470bae00f40f38795065e010c0c581ab03da07dc0fc80df009634a40408437086a1224c9185d702ca0a62025c1f52da6059201ed21f03ce07ec01e40438e92546402b838a807b03dc3ca81e703da5b4c28780e7021243a489081f703ea033408c835f241200f481181a7216e55ccc7a804305fe007c8fa403d807a43a407f804b0a1e022c06292150932483c2a784c507ae03b403540c581160314b6b9219108e007c43491f5029205fa08cc21f043606940a1823d0a52103c930855c8213059491140f782b2079c874982901ee145428e9219241e10e49ba40f7821203dc146839d16b903de2d680f704c904266dd82e301ef0e749a6404d809a012c86e40d582b20ef2068c36b06d20c040b280f701f6015200bc5d50b7e005a005c0a50ef6098c08783430dce0d6c36482c50f1257bc9ec89790cc22444c4884b103f60344004915f1f1e4ddc0058119079a47e43d78a650ad6182c09481e281a312c43308263053a16fc0fd809f05f60d6c1a1982b068e04bc177856d01aa0b4c2d88109327e43aa04fc5bb013d0296006808d844e0a24010801b053a0a7c0fd80a5076e642c078813b081605042df8293052206040fd81e5011a54aa052c22700420a24052829f03f6006c14e9587021e0ef400182fb00d20b943cb83670f0e0ce411b940511721ee406885b105dd0a7e00d829d004202942dd85650f2a07ec1df8611021e0ef40018069306e23143448300814b02940104289844e00341448020848b08c40888067023a474409540a5814a0912144c38f05120174006801b06ce089c14e9587030e07ecbd54289844e0dcc18d83bc84a30a2436798a0807f0f6cb61803e808b094402240c7818e0112010c6fd004104160828044805300a402240f381e60112029c053008901ce039804480ef01dc022425f84be0112077c0ef0089046e08d804480371bf400d4015802a011203dc07b00890a7637e83ca85370ad4022429987b20112138c271008902b605680448027004c022403180620112140c6fd078d09f67fa8044848b1bf4122420184020112053c0a7008909ce5e1804484db64dc02240f981f20112135c711008909a67f5804484cf4efc022425da2f2011212dc3210089095e5a1804484ab63ac022424f8dfa0a02125cf950089091e369804484870c5c022423f8d5e)))) (q (q (ReplayFast.packedGroup 6 0x1174bd885cb043a50ec3ab87650e9e052c3ef80a7095e095c1b1940d06ca085c13881330049015e04e8010801f00d4000805702be007c3df812502ce1ef40ad8155001e003408e838f05de2ab498c97750346066c08f400f8002059c031995100b605840af801f001a015c3df831105ca003c02e810f04724c44033400f871e07f405a80510f0a1dc400782bc80c7015c3df82e90622000402d800d00ae059c95e80630742560c06940638002083402b82e90066016c0af801f001a1efc090812502ce05540a88691121a018c39686bb07fe01943548487035a26a2032c01f0b5a013c024838f12e60142031c00102be007c02d816102ce1d7414d844901d20144043806704a202ca02dc00100ae057c00f87a50f7e04940b382e70c4a0c4427499512eea045cb0f40578002057c00f87bf02c2059c0aa814d0cc2022c2d6800d0706015c375878526ae25e496993650c962544202805b00b20e64006823702ae0bb41db955e80b7066405b86cf013a0c74935859508924baa02bc00d008f063c006839901b900fe0008143035606da01ac00d00230044031402f8002090c23c8123036100460008035030a0814034802f0146060404f8011282e0a1c0bb806d2a82015c129990b00f652a492d86b50d7a041201ac03f00d200d41ab8047000201ec98c8181321656bc8b6805a808f0e3c0464035807e02ac03486cf008e02943b8838f011a36841948001005e0234173809909d6028c05780a90162019400581813216000cad7809f01c20a4c00f9953006a154c0bb83d500da508c12097ad08a2031c88840478f2a00fc034838f077e023201fc057073201a2017c0d12e3e039a011c1fb0046073400081c901b5008e0fd818b008e00fc017819f035600040fc81f702e6086c0db81c30ca638ac01183eb0409011e000803f035607e40fb81f5043e000410d81b704ce38ac3c98212807f06ac00081f903ee072c02385d1029603ac22981b70952194c715941524b610d412d81bb04fe00fa03ac48d01e9018e00680d0808f07ec0c5402f8352067c0d5800103f6007c0fc81f7267607d40799855070a01fc01780f70142072c0e380630016607c9be821f008e013a031c3850ea256bc1b9850f00ea09640c583d508ca5f641198fdf0112430c7ff9095221e018c88540899ede03e484390331fee429c85080ff0112081cc8a40f981f2402c0988ffa81f303f4949887510ee21a442489492e0e40f2050d33b01e6067c1c287590ea21f84050875b03860b62079c1c9039a07ec00080db82e6062a017c00103ee07e40fa819f03f6007c0f79855070a0e1c35686b5005e16a42e8800b303e4df410f80db009e12c418388a8805f067c1c2875100fe6154ad780cf03f607dc050839303165f641bb802f091a1f944b1925f0ff20e7402e40a1833e0e1c35a83850eb206340c4800103ee07e40fa95af035607ec0f680a1073e03ca07bc09d01c1034e1ad80d3011903ce133818a80930564024401182b20042023c159008d039e0ac80e680470564011404182b20102029c15900a500be0ac802e81c705645d840e182b20eba069c159062503460ac83a2816305641ba40af82b20d4a055c159069902a60ac834a814b056416a40a382b20a5a04fc15904dd02660ac8264811b0564131406d82b20982034c159046101960ac822080af0564105401d82b20072026c18b249d007e0068159054209dc1d680a9051e0134152932512f24b4c088953d003d01360ac82a1000205dc11b811106721e2400fc2a72e3e0e5200dc13f1d9e059c8b9400987a238a2002c00102960024002845d0b965d5c0c192ad0ade4dd40b1815d03ce0754c79400580360024022818b009e002c94b959902b200140248135009a619c00f83ed23f6474c90483d122c207240e68282809b4a5c000814b030a09f48a382191cb501260878245074e08c200fc38f0169006e00480a280274cbc0b940098002004c0af81fb037900163e080010f86001406980090002004c94b937c801300043e1800501a6097400d825f009e54a44044005803600040b787bb0f5e05a400f87c308860644002856f0012175c0a3836906da09d413d9251246e45dc3aa8637009a5404216909130a5006e3d7800102d210fc2b782010236619a008c231057609ba005c00100361f840c0800330aa033c02480570022002c3a887590156028c31b818b046a0f8c9ba92e680931ef43d987a700366154001800102961f84acc9297014618dc10f818b009207dc9ba82190d3a08ec4f08222809306040d9401b8006011400d804e808b0004051822c80370604001801b0f7a0124022839480930004a5980a300f6092a022c001076e01141d080478002011a00dc3b7000201141d0801b015e015c02780478116039c00693df00a5000e000815f0005008600080568037000c00080af07290046001800b000206041c580a303021f841018269046a04943d587b705d604a4950400b80020edc96f82ed01464a5c72981f50405000e0fd800101e606f2000c00d030e00340018227003601941408001021e0e340cc808d074e0a740054001844e019400d8281001a02740c38227003605940fd800d00ca0a04000809f000660ac08e8011014a06643ba86e7022a4d9c4bb8f93009e13b43ea805d013253cc3bc97d901ba1e4c0244011844e) (q (ReplayFast.packedGroup 5 0x13ec3b280170ef6001c3ef80090afe0c4410a92bd045e08341238177010234cc13640098022001c00f80210012532c00080ad0eae1dec3ef92bd041a025cac18081038a05148154009804200740088757000e002495e80972b0607140e881b480134a5c00887bd003a1d5c011801b2d721d940278007260a406c03082c90ade1f3c2218009089d008600880070042532a011c001024a56647734021b2a208bcacc95cc803b000400887570eca006c00387df047e460400a92bd2b060d440e2801d03be089200ec7570eca007c01580bf252e5014815401bb15e00042cd8011000e13ec0a18a092e26573200bc0170eae50ea00bc001002e00440b380c5030a001c020803d252e10fc8a3925b26ea006c178801d005a50c405f81b92771007604a97c8803713ec27e9477010a166c05c81b0802f000400882050456059c0628185025a001c3ef87970e8a01dc27d84fd087e5f24047808526ea166c05c802f08b100560d692ba8023003400e80250022007c00a80170036044c026401b8aa2007c0c5803a802f000400a804f003a154400d8025003e052c00b87cd004605f406c80fb00aa0082011c6ad026e00862e8801101ee009c9ef8042802f0004090812505d6174400a801d0aa200940c58016802b000400e8551027a00842e880148043000409e801f03e203ac0be812505d62dfa00ec01b00de008400e801b004a007c00880230b5a010a011d24d0216016406f8181018656bc12c91b10482011a010c01d0042015c00d80250022007c089820905c64894011833328c601e2011c3b700450076010805700360094008801f0b521744171802700f20014a34801d2439009e0008053004703b417d40218a1e008c010804e8047009400f801100ae4f7c00d808a803b07640f081df225e009c83c401b8002008c012801f0052006c00080ef0022174404985ad003900a60008029004603bc0128011003e044c01894cd007201cc06a809a80730004a6680ef003e1f3401c81f501aa03ec04d4039824605ac01c86a303be4fca01cc0010f9a05bc00f806b2b020f14b044031800a01441c780668053000401180ef0742034c00d8378804700940118011003e00a40189223037e07340e281c92262493c87e907d0b5e55a402f8da4806300441d083a730aa0bba014c5ad249e072c0e081c7039a41f489890fd244602441d383ad1e96580c06440258002007c008845d2f6250ec2e58757043a0ca402c80250052034c91285af00f200140184029865201640938025865250ec3b2801f01aa00941b38310804b000422e85cb043a50ec3ab8765004a076c21181c904e200a401c40258002) (ReplayFast.packedGroup 4 0x6dc00a805880170004004800b01aa0044003800f043e5eec022845301d604f40b98255003205dc00b925b09421d4c01b803f0342078c9aa81408033000409e941731060814329961a802f000410f814b027a05dcb608103036e4df416480bb0e96020c0d082110529002e0008011000e0114229800f043e03ac004813d0f2e60dc005817304aa005c00c981f066a4df4b60961a8033000410f845301d6052c00c92cf2ada074c0d780bd26fa620caaf40198002114c10f813d069e0d543da836926fa588cb58807d0aba586a00bc00103be065c0258077131a194c0eb400b819664fc9be804b303e236a004d33b000200d409e80070022003c0058009019e1bbc2d4821f05721f840d08291050a114c075814b003e4b1c0bb8103198a1fdc9be82c912f225dc4ba827925a623d44168205263201d407b80532612030412a8405252a01c2004c001043e0ae43f081a1050a052c0b98d3b0302033c060993f26fa05dcc0f933b070a33141d080193119001e003832900b1001ea1d80010ef6004400387df0eae002422e8017029e054c0aa81072b9a04a411d82190ade03c40c185cb01c5005e2e5800100121dec00b826d000213ec3ab8011000e1f7c00d8161082257349ba812926c5006eb6e8d332b99005e0ca80d50013000400887570046))) (q (ReplayFast.packedGroup 3 0xd9c17280d70621003e0008059000a004400a8a45001e087c2e88013047a05cc21380cd01c9004e00085d100250056000800500b2005402780d3032600d400f804901264744226805124d2021a00ac79507b9002e0068056801360540024007846e09040bb818e800b0034004804f000e00d400f800505c601e404e91d0800b00240278007006a007c002800b06b9001601a8007003e044c004818b009e154c00a800524920274a47921903e607640ef81e1225643d46d29074802b00d400f800b813a4f7a004c0010022001c022800f043e002400580cd01964df4164874b303e020c13c81a1052a081401983ff0286) (q (ReplayFast.packedGroup 1 0xd499d83bf019e002410781990f12001c19c4009803e00d4002800f0012002c3ca83bf26760e6408e805d049201c2007c00d000201640028193001e) (ReplayFast.packedGroup 0 0x3001a0004002800f0f2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38159 : (runProg 6 (evenMask 217) (s38159,get4 s38159 0) p38159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h79 h86 h87 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38159 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3244,Z6779,(R u1 Z4 1)⟩,⟨(R u78 Z797 78),Z4298,(R Z7727 u46 46),(R u78 Z797 78)⟩,⟨(R Z1763 u106 106),(R Z5297 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2494,Z5841,Z2494,Z2494⟩⟩,⟨⟨(R u68 Z172 68),Z3475,(R Z7036 u64 64),(R u68 Z172 68)⟩,⟨(R u68 Z1015 68),Z4600,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,Z5410,Z1966,Z1966⟩,⟨(R u124 Z2703 124),Z6134,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3729,Z7293,(R u65 Z415 65)⟩,⟨Z1302,(R Z5076 u86 86),Z1302,Z1302⟩,⟨Z2150,Z5527,Z2150,Z2150⟩,⟨Z2878,Z6342,Z2878,Z2878⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3914,Z7506,(R u79 (R u78 Z628 78) 79)⟩,⟨Z1487,(R Z5181 u86 86),Z1487,Z1487⟩,⟨Z2325,Z5697,Z2325,Z2325⟩,⟨(R u121 Z2981 121),Z6582,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3314 u96 96),(R Z6838 u64 64),(R u65 Z24 65)⟩,⟨Z888,Z4352,(R Z7792 u46 46),Z888⟩,⟨(R u4 Z1822 4),Z5323,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5868,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3539,Z7086,(R u65 Z212 65)⟩,⟨(R u30 Z1093 30),Z4648,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u103 Z2014 103),Z5445,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2735 53),Z6186,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3776,(R Z7366 u46 46),(R u78 Z472 78)⟩,⟨Z1347,(R Z5098 u86 86),Z1347,Z1347⟩,⟨Z2210,Z5557,Z2210,Z2210⟩,⟨Z2900,Z6394,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z683 78),(R Z4162 u86 86),(R Z7601 u46 46),(R u78 Z683 78)⟩,⟨Z1553,(R Z5208 u87 87),Z1553,Z1553⟩,⟨(R u78 Z2389 78),(R Z5768 u106 106),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 Z3040 121),(R Z6628 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3359,Z6911,(R u68 (R u65 Z63 65) 68)⟩,⟨Z935,Z4398,(R Z7836 u64 64),Z935⟩,⟨(R u68 Z1860 68),Z5356,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2610,Z6000,Z2610,Z2610⟩⟩,⟨⟨Z281,Z3619,Z7174,Z281⟩,⟨(R u32 Z1191 32),Z4686,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2053 u39 39),Z5474,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2753,Z6242,Z2753,Z2753⟩⟩,⟨⟨Z543,Z3823,(R Z7419 u46 46),Z543⟩,⟨Z1377,(R Z5131 u86 86),Z1377,Z1377⟩,⟨Z2234,Z5576,Z2234,Z2234⟩,⟨(R u57 Z2921 57),(R Z6448 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4194 u87 87),Z7652,(R u79 Z735 79)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5229 u87 87),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u79 Z2437 79),Z5794,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u124 Z3097 124),(R Z6672 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3418,(R Z6978 u46 46),(R u4 Z153 4)⟩,⟨(R u4 Z978 4),Z4484,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),Z5388,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2666,Z6058,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z352 4),Z3689,Z7233,(R u4 Z352 4)⟩,⟨(R u57 Z1250 57),Z4732,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2072,Z5493,Z2072,Z2072⟩,⟨(R u117 Z2787 117),Z6301,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3868,(R Z7464 u46 46),(R u68 Z586 68)⟩,⟨(R Z1418 u60 60),(R Z5161 u86 86),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2267 u60 60),Z5675,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z2942 121),Z6498,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4254,Z7676,(R u79 Z751 79)⟩,⟨(R u65 Z1700 65),(R (R Z5275 u87 87) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5817,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6708 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3259,Z6794,(R u1 Z10 1)⟩,⟨(R u1 Z817 1),Z4306,(R Z7772 u46 46),(R u1 Z817 1)⟩,⟨(R Z1788 u39 39),(R Z5303 u87 87),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2498,Z5846,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z176 1),Z3493,Z7045,(R u1 Z176 1)⟩,⟨(R u53 Z1032 53),Z4617,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1972,Z5417,Z1972,Z1972⟩,⟨(R u124 Z2707 124),Z6146,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3737,Z7308,(R u65 Z424 65)⟩,⟨Z1328,(R Z5082 u86 86),Z1328,Z1328⟩,⟨(R Z2159 u46 46),(R Z5542 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2883 u64 64),Z6350,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4124 u86 86) u87 87),(R Z7511 u64 64),(R u78 Z634 78)⟩,⟨(R Z1498 u94 94),(R Z5186 u86 86),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2334,Z5703,Z2334,Z2334⟩,⟨(R u57 Z3012 57),Z6594,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3321,(R Z6874 u46 46),(R u65 Z28 65)⟩,⟨Z899,Z4366,(R Z7799 u46 46),Z899⟩,⟨(R u4 Z1831 4),(R Z5330 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5958,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z225,Z3572,Z7110,Z225⟩,⟨Z1135,Z4655,Z1135,Z1135⟩,⟨(R u103 Z2026 103),Z5449,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2739 117),Z6206,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3784,Z7386,(R Z514 u15 15)⟩,⟨Z1358,(R (R Z5105 u86 86) u106 106),Z1358,Z1358⟩,⟨Z2216,Z5561,Z2216,Z2216⟩,⟨Z2905,Z6406,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z691 78),(R Z4167 u86 86),Z7624,(R u78 Z691 78)⟩,⟨(R u32 Z1558 32),(R Z5214 u87 87),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2401,(R Z5773 u106 106),Z2401,Z2401⟩,⟨(R u124 Z3085 124),Z6642,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3376,Z6930,(R u4 (R u1 Z89 1) 4)⟩,⟨Z945,Z4408,(R Z7843 u46 46),Z945⟩,⟨Z1871,Z5361,Z1871,Z1871⟩,⟨Z2632,(R Z6014 u46 46),Z2632,Z2632⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3633,Z7186,(R (R Z307 u15 15) u39 39)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z4701,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u103 Z2058 103),Z5479,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2757 53),Z6262,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3829,Z7428,(R u4 Z554 4)⟩,⟨Z1387,(R Z5136 u86 86),Z1387,Z1387⟩,⟨Z2238,Z5582,Z2238,Z2238⟩,⟨(R u121 Z2930 121),Z6462,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4200 u87 87),Z7657,(R u79 Z739 79)⟩,⟨(R u32 Z1614 32),(R Z5234 u87 87),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u103 Z2441 103),Z5800,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u124 Z3101 124),Z6680,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3425,(R Z7008 u64 64),(R u68 Z159 68)⟩,⟨(R u4 Z986 4),Z4506,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1928,Z5393,Z1928,Z1928⟩,⟨Z2678,Z6082,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z366 68),Z3696,(R Z7261 u46 46),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R Z5061 u86 86) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z5498,Z2083,Z2083⟩,⟨(R u53 Z2810 53),Z6313,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3876,Z7477,(R u68 Z592 68)⟩,⟨(R u124 Z1429 124),(R Z5166 u86 86),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 Z2278 124),Z5680,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z2946,Z6512,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z755 79),Z4265,Z7680,(R u79 Z755 79)⟩,⟨Z1717,(R Z5279 u87 87),Z1717,Z1717⟩,⟨Z2481,Z5822,Z2481,Z2481⟩,⟨(R Z3206 u94 94),Z6719,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3292,Z6818,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4311,(R Z7781 u64 64),(R u65 Z849 65)⟩,⟨(R u103 Z1797 103),(R Z5309 u87 87),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2502,Z5853,Z2502,Z2502⟩⟩,⟨⟨(R u1 Z186 1),Z3500,(R Z7052 u64 64),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),Z4626,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,Z5423,Z1976,Z1976⟩,⟨(R u53 Z2721 53),Z6162,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3756,Z7327,(R u65 Z431 65)⟩,⟨(R Z1336 u94 94),(R Z5088 u86 86),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2194,(R Z5547 u106 106),Z2194,Z2194⟩,⟨Z2892,Z6370,Z2892,Z2892⟩⟩,⟨⟨(R u79 Z639 79),(R Z4136 u86 86),(R Z7565 u64 64),(R u79 Z639 79)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5193 u87 87),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2346,(R Z5755 u106 106),Z2346,Z2346⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6602,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3337,Z6884,(R u65 Z32 65)⟩,⟨Z914,Z4375,Z7806,Z914⟩,⟨(R u4 Z1837 4),Z5334,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2580,Z5970,Z2580,Z2580⟩⟩,⟨⟨(R Z250 u14 14),Z3581,(R Z7127 u64 64),(R Z250 u14 14)⟩,⟨Z1151,Z4666,Z1151,Z1151⟩,⟨Z2030,(R Z5464 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2743 117),(R Z6218 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z519 u15 15),Z3793,(R (R Z7394 u46 46) u64 64),(R Z519 u15 15)⟩,⟨Z1367,(R Z5109 u86 86),Z1367,Z1367⟩,⟨Z2222,Z5566,Z2222,Z2222⟩,⟨Z2909,Z6426,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z700 78),(R Z4176 u86 86),(R Z7631 u64 64),(R u78 Z700 78)⟩,⟨Z1566,(R Z5218 u87 87),Z1566,Z1566⟩,⟨Z2413,(R Z5781 u106 106),Z2413,Z2413⟩,⟨(R u124 Z3089 124),Z6654,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3384,(R Z6942 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z964 u87 87),Z4416,(R (R Z7851 u46 46) u64 64),(R Z964 u87 87)⟩,⟨(R u53 Z1891 53),(R Z5376 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2649,(R Z6026 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z335 4),Z3644,(R Z7198 u46 46),(R u4 Z335 4)⟩,⟨(R (R Z1233 u87 87) u96 96),Z4708,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u103 Z2062 103),Z5483,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2761 53),Z6274,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3833,(R Z7433 u64 64),(R u4 Z561 4)⟩,⟨Z1391,(R (R Z5150 u86 86) u106 106),Z1391,Z1391⟩,⟨Z2242,(R Z5664 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2934 121),Z6474,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4236 u87 87),Z7662,(R u79 Z743 79)⟩,⟨(R u32 Z1623 32),(R Z5251 u87 87),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z5805,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3105,(R Z6690 u46 46),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3441,Z7025,(R u68 Z163 68)⟩,⟨(R u68 Z999 68),(R Z4564 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1948 u46 46),Z5398,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2691 u60 60),(R Z6098 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u68 Z373 68),Z3713,(R Z7274 u46 46),(R u68 Z373 68)⟩,⟨(R u121 Z1277 121),(R (R Z5066 u86 86) u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2100 57),Z5504,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2833 117),Z6326,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z619,Z3880,(R Z7482 u64 64),Z619⟩,⟨(R Z1441 u96 96),(R Z5171 u86 86),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2295,Z5685,Z2295,Z2295⟩,⟨(R u57 Z2954 57),Z6526,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4284,(R Z7686 u64 64),(R u32 Z777 32)⟩,⟨Z1735,(R Z5285 u87 87),Z1735,Z1735⟩,⟨Z2485,Z5827,Z2485,Z2485⟩,⟨Z3211,Z6733,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3301 124),Z6824,(R u1 Z18 1)⟩,⟨Z879,Z4324,(R Z7787 u46 46),Z879⟩,⟨Z1805,Z5318,Z1805,Z1805⟩,⟨Z2506,Z5859,Z2506,Z2506⟩⟩,⟨⟨(R u65 Z202 65),Z3531,Z7076,(R u65 Z202 65)⟩,⟨(R u30 Z1084 30),Z4641,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u103 Z2010 103),Z5427,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2726 53),Z6174,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z456,Z3761,(R Z7339 u46 46),Z456⟩,⟨(R Z1340 u94 94),(R Z5094 u86 86),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2200,Z5552,Z2200,Z2200⟩,⟨Z2896,Z6380,Z2896,Z2896⟩⟩,⟨⟨Z645,(R (R Z4152 u86 86) u106 106),Z7575,Z645⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5201 u87 87),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2382,(R Z5761 u106 106),Z2382,Z2382⟩,⟨(R u121 Z3036 121),(R Z6614 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3352,Z6902,(R u4 (R u1 Z37 1) 4)⟩,⟨Z922,Z4386,(R Z7816 u64 64),Z922⟩,⟨(R u68 Z1853 68),Z5339,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2599,Z5982,Z2599,Z2599⟩⟩,⟨⟨(R u78 Z256 78),Z3595,Z7142,(R u78 Z256 78)⟩,⟨Z1182,Z4672,Z1182,Z1182⟩,⟨Z2046,(R Z5469 u106 106),Z2046,Z2046⟩,⟨(R u117 Z2748 117),(R Z6232 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z531 79),Z3799,Z7409,(R u79 Z531 79)⟩,⟨Z1372,(R Z5114 u86 86),Z1372,Z1372⟩,⟨Z2228,Z5571,Z2228,Z2228⟩,⟨(R u57 Z2916 57),Z6438,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4186 u86 86),Z7638,(R (R u78 Z704 78) u94 94)⟩,⟨(R u79 Z1595 79),(R (R Z5225 u87 87) u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u103 Z2432 103),(R Z5788 u106 106),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u124 Z3093 124),Z6664,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3412,(R Z6967 u46 46),(R u4 Z144 4)⟩,⟨(R Z969 u87 87),Z4420,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1907 117),(R Z5381 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2661,Z6042,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z345 4),Z3651,Z7210,(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),Z4720,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,Z5488,Z2067,Z2067⟩,⟨(R u117 Z2781 117),Z6286,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3840,Z7441,(R u68 Z577 68)⟩,⟨(R u32 Z1395 32),(R (R Z5156 u86 86) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2263 u60 60),(R Z5670 u106 106),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u121 Z2938 121),(R Z6489 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4246 u87 87),(R Z7669 u46 46),(R u79 Z747 79)⟩,⟨Z1680,(R (R Z5269 u87 87) u106 106),Z1680,Z1680⟩,⟨Z2459,Z5810,Z2459,Z2459⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6700 u46 46) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3469,(R Z7030 u64 64),(R u68 Z168 68)⟩,⟨(R u68 Z1008 68),(R Z4582 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1961,Z5404,Z1961,Z1961⟩,⟨(R u124 Z2697 124),Z6114,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z387,Z3722,(R Z7286 u64 64),Z387⟩,⟨Z1288,(R (R Z5071 u86 86) u87 87),Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z5523,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6334 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3884,(R Z7487 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R u30 Z1455 30),(R Z5176 u86 86),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2319 u46 46),Z5689,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6577,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4292,(R Z7704 u64 64),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1750,(R Z5291 u87 87),Z1750,Z1750⟩,⟨Z2490,Z5833,Z2490,Z2490⟩,⟨(R Z3233 u64 64),Z6742,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3247,Z6781,(R u1 Z5 1)⟩,⟨(R u78 Z799 78),Z4299,(R (R Z7729 u46 46) u64 64),(R u78 Z799 78)⟩,⟨(R Z1764 u106 106),(R Z5298 u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2495,Z5842,Z2495,Z2495⟩⟩,⟨⟨(R u68 Z173 68),Z3488,Z7038,(R u68 Z173 68)⟩,⟨(R u68 Z1016 68),Z4606,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1968,Z5411,Z1968,Z1968⟩,⟨Z2704,Z6136,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z418 65),Z3732,Z7299,(R u65 Z418 65)⟩,⟨(R u30 Z1305 30),(R (R Z5078 u86 86) u106 106),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2151,Z5528,Z2151,Z2151⟩,⟨(R Z2880 u64 64),Z6344,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z3935 u106 106),Z7507,(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1495 u94 94),(R Z5182 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2326,Z5698,Z2326,Z2326⟩,⟨Z2999,(R Z6588 u46 46),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3317,(R Z6852 u46 46),(R u65 Z25 65)⟩,⟨Z889,Z4356,(R (R Z7793 u46 46) u64 64),Z889⟩,⟨(R u4 Z1825 4),Z5325,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5871,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3540,Z7087,(R u65 Z213 65)⟩,⟨Z1099,Z4650,Z1099,Z1099⟩,⟨(R u103 Z2021 103),Z5446,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2736 53),Z6190,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3778,(R Z7369 u64 64),(R u78 Z478 78)⟩,⟨Z1349,(R Z5100 u86 86),Z1349,Z1349⟩,⟨Z2212,Z5558,Z2212,Z2212⟩,⟨Z2902,(R Z6398 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z685 78),(R Z4163 u86 86),Z7602,(R u78 Z685 78)⟩,⟨(R u32 Z1554 32),(R Z5210 u87 87),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u78 Z2390 78),(R Z5769 u106 106),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 Z3041 121),Z6630,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3372,Z6912,(R u68 (R u65 Z64 65) 68)⟩,⟨Z938,Z4402,(R Z7837 u46 46),Z938⟩,⟨(R u68 Z1862 68),Z5357,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2611,Z6002,Z2611,Z2611⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3620,Z7179,(R (R Z303 u15 15) u39 39)⟩,⟨Z1195,Z4690,Z1195,Z1195⟩,⟨(R Z2055 u39 39),Z5475,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2754 53),Z6246,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z546,Z3826,Z7423,Z546⟩,⟨Z1381,(R Z5132 u86 86),Z1381,Z1381⟩,⟨Z2235,Z5577,Z2235,Z2235⟩,⟨(R u57 Z2922 57),Z6449,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4195 u87 87),Z7654,(R u79 Z736 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5230 u87 87),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u103 Z2438 103),Z5795,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u124 Z3098 124),(R Z6674 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3420,(R Z6981 u64 64),(R u4 Z154 4)⟩,⟨(R u4 Z980 4),Z4488,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),Z5389,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2667,Z6070,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z353 4),Z3690,(R Z7234 u46 46),(R u4 Z353 4)⟩,⟨(R u57 Z1251 57),(R (R Z5057 u86 86) u87 87),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2073,Z5494,Z2073,Z2073⟩,⟨Z2806,Z6302,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z587 68),Z3873,(R Z7470 u46 46),(R u68 Z587 68)⟩,⟨Z1422,(R Z5163 u86 86),Z1422,Z1422⟩,⟨(R Z2268 u60 60),Z5676,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z2943 121),Z6500,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z752 79),Z4256,(R Z7677 u64 64),(R u79 Z752 79)⟩,⟨(R u65 Z1703 65),(R (R Z5276 u87 87) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5818,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3158,(R Z6710 u64 64),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3260,Z6797,(R u1 Z11 1)⟩,⟨(R u65 Z840 65),Z4308,Z7773,(R u65 Z840 65)⟩,⟨Z1789,(R Z5305 u87 87),Z1789,Z1789⟩,⟨Z2499,Z5848,Z2499,Z2499⟩⟩,⟨⟨(R u1 Z180 1),Z3495,Z7048,(R u1 Z180 1)⟩,⟨(R u53 Z1036 53),Z4619,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1973,Z5419,Z1973,Z1973⟩,⟨(R u124 Z2709 124),Z6150,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z427 65),Z3738,Z7311,(R u65 Z427 65)⟩,⟨Z1329,(R Z5084 u86 86),Z1329,Z1329⟩,⟨(R Z2161 u46 46),(R Z5543 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2885 u64 64),Z6354,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4126 u86 86),(R Z7535 u46 46),(R u78 Z635 78)⟩,⟨Z1499,(R Z5188 u86 86),Z1499,Z1499⟩,⟨Z2342,Z5704,Z2342,Z2342⟩,⟨(R u57 Z3013 57),(R Z6597 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3323,(R Z6878 u46 46),(R u65 Z29 65)⟩,⟨Z905,Z4368,(R Z7802 u64 64),Z905⟩,⟨(R u4 Z1833 4),Z5331,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5960,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z228,Z3574,Z7112,Z228⟩,⟨Z1137,Z4658,Z1137,Z1137⟩,⟨(R u103 Z2027 103),Z5450,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2740 117),Z6210,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3787,(R Z7388 u46 46),(R Z515 u15 15)⟩,⟨Z1363,(R Z5106 u86 86),Z1363,Z1363⟩,⟨Z2217,Z5562,Z2217,Z2217⟩,⟨Z2906,Z6414,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z693 78),(R Z4168 u86 86),Z7625,(R u78 Z693 78)⟩,⟨(R u32 Z1560 32),(R Z5215 u87 87),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2402,(R Z5777 u106 106),Z2402,Z2402⟩,⟨(R u124 Z3086 124),Z6646,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3378,(R Z6931 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z947,Z4413,(R (R Z7845 u46 46) u64 64),Z947⟩,⟨(R u53 Z1877 53),Z5362,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2634,Z6018,Z2634,Z2634⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3637,Z7188,(R u103 (R u79 Z316 79) 103)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),Z4702,(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨(R u103 Z2059 103),Z5480,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2758 53),Z6266,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3830,Z7429,(R u4 Z555 4)⟩,⟨Z1388,(R Z5137 u86 86),Z1388,Z1388⟩,⟨Z2239,Z5583,Z2239,Z2239⟩,⟨(R u121 Z2931 121),Z6466,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4206 u87 87),Z7658,(R u79 Z740 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z5248 u87 87) u106 106),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u103 (R u79 Z2442 79) 103),Z5801,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨(R u124 Z3102 124),Z6682,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3427,(R Z7015 u64 64),(R u68 Z160 68)⟩,⟨(R u4 Z987 4),Z4508,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,Z5395,Z1931,Z1931⟩,⟨Z2679,(R Z6086 u46 46),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z367 68),Z3707,Z7262,(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z5063 u86 86) u87 87) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z5499,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2817 53),Z6314,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z595,Z3877,(R Z7478 u64 64),Z595⟩,⟨(R u124 Z1430 124),(R Z5167 u86 86),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u124 Z2285 124),Z5681,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 Z2951 57),(R Z6518 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z756 79),Z4266,(R Z7681 u64 64),(R u79 Z756 79)⟩,⟨Z1723,(R Z5281 u87 87),Z1723,Z1723⟩,⟨Z2482,Z5823,Z2482,Z2482⟩,⟨(R Z3207 u94 94),Z6725,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3293,Z6820,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4312,Z7782,(R u65 Z851 65)⟩,⟨Z1799,(R Z5312 u87 87),Z1799,Z1799⟩,⟨Z2503,Z5855,Z2503,Z2503⟩⟩,⟨⟨(R u1 Z188 1),Z3501,Z7054,(R u1 Z188 1)⟩,⟨(R u117 Z1069 117),Z4628,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2005 103),Z5424,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2722 53),(R Z6166 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z436,Z3758,Z7334,Z436⟩,⟨(R Z1337 u94 94),(R Z5090 u86 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2195,(R Z5549 u106 106),Z2195,Z2195⟩,⟨Z2893,Z6372,Z2893,Z2893⟩⟩,⟨⟨(R u79 Z640 79),(R Z4142 u86 86),Z7572,(R u79 Z640 79)⟩,⟨(R u30 Z1505 30),(R Z5194 u87 87),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2347,(R Z5757 u106 106),Z2347,Z2347⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6606,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3339,Z6892,(R u65 Z33 65)⟩,⟨(R Z915 u86 86),Z4376,Z7810,(R Z915 u86 86)⟩,⟨(R u4 Z1838 4),Z5335,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2581,Z5972,Z2581,Z2581⟩⟩,⟨⟨Z251,Z3585,Z7139,Z251⟩,⟨Z1153,Z4668,Z1153,Z1153⟩,⟨Z2042,(R Z5465 u106 106),Z2042,Z2042⟩,⟨(R u117 Z2744 117),Z6222,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z525 79),Z3794,Z7398,(R u79 Z525 79)⟩,⟨Z1368,(R Z5110 u86 86),Z1368,Z1368⟩,⟨Z2224,Z5567,Z2224,Z2224⟩,⟨Z2910,Z6428,Z2910,Z2910⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4182 u86 86),Z7634,(R (R u78 Z701 78) u94 94)⟩,⟨Z1568,(R Z5220 u87 87),Z1568,Z1568⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z5782 u106 106),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R u124 Z3090 124),Z6656,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3385,Z6944,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z966 u87 87),Z4417,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5377 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2658,(R Z6028 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z339 4),Z3645,Z7200,(R u4 Z339 4)⟩,⟨(R (R Z1234 u86 86) u96 96),Z4714,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u103 Z2064 103),Z5484,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2762 53),(R Z6278 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3835,Z7435,(R u4 Z563 4)⟩,⟨Z1392,(R (R Z5151 u86 86) u106 106),Z1392,Z1392⟩,⟨Z2243,(R Z5665 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2935 121),(R Z6478 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4238 u87 87),(R Z7663 u46 46),(R u79 Z744 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5254 u87 87),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u79 Z2446 79),Z5806,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6692 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3443,(R Z7026 u64 64),(R u68 Z164 68)⟩,⟨(R u68 Z1002 68),(R Z4566 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1949 u46 46),Z5399,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2692 u60 60),(R Z6100 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u68 Z377 68),Z3718,Z7281,(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R (R Z5067 u86 86) u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),Z5505,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2834 117),Z6328,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3881,(R Z7483 u46 46),(R (R Z620 u14 14) u15 15)⟩,⟨Z1447,(R Z5172 u86 86),Z1447,Z1447⟩,⟨Z2310,Z5686,Z2310,Z2310⟩,⟨(R u57 Z2955 57),(R Z6530 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4286,(R Z7687 u64 64),(R u32 Z778 32)⟩,⟨Z1736,(R Z5286 u87 87),Z1736,Z1736⟩,⟨Z2487,Z5828,Z2487,Z2487⟩,⟨Z3230,Z6734,Z3230,Z3230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3302 124),(R Z6825 u46 46),(R u65 Z20 65)⟩,⟨Z882,Z4344,Z7788,Z882⟩,⟨(R u103 Z1808 103),Z5320,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2507,Z5862,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z206 65),Z3534,Z7077,(R u65 Z206 65)⟩,⟨(R u30 Z1087 30),Z4642,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u103 Z2011 103),Z5429,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2728 53),Z6176,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3762,Z7341,(R Z461 u14 14)⟩,⟨Z1341,(R Z5095 u86 86),Z1341,Z1341⟩,⟨Z2202,Z5553,Z2202,Z2202⟩,⟨Z2897,Z6382,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z679 78),(R Z4156 u86 86),(R Z7577 u64 64),(R u78 Z679 78)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5204 u87 87),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u78 Z2383 78),(R Z5764 u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 Z3037 121),Z6618,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3353,Z6904,(R u4 (R u1 Z38 1) 4)⟩,⟨Z924,Z4388,(R (R Z7829 u46 46) u64 64),Z924⟩,⟨(R u68 Z1854 68),(R Z5353 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2602,Z5986,Z2602,Z2602⟩⟩,⟨⟨(R u78 Z263 78),Z3596,(R Z7144 u64 64),(R u78 Z263 78)⟩,⟨(R u32 Z1184 32),Z4674,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2047,(R Z5471 u106 106),Z2047,Z2047⟩,⟨(R u117 Z2749 117),Z6234,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3801,Z7411,(R u79 Z532 79)⟩,⟨Z1373,(R (R Z5128 u86 86) u106 106),Z1373,Z1373⟩,⟨Z2230,Z5572,Z2230,Z2230⟩,⟨(R u57 Z2917 57),Z6440,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4187 u86 86),(R Z7639 u46 46),(R u79 Z732 79)⟩,⟨(R u79 Z1598 79),(R Z5226 u87 87),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u79 Z2434 79),Z5789,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u124 Z3094 124),Z6666,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3413,(R Z6970 u64 64),(R u4 Z145 4)⟩,⟨Z970,(R Z4473 u106 106),Z970,Z970⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5382,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2662,Z6046,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z346 4),Z3671,(R Z7223 u46 46),(R u4 Z346 4)⟩,⟨(R u57 Z1244 57),Z4729,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2068,Z5489,Z2068,Z2068⟩,⟨(R u117 Z2782 117),(R Z6290 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3854,(R Z7443 u64 64),(R u68 Z580 68)⟩,⟨Z1396,(R Z5157 u86 86),Z1396,Z1396⟩,⟨Z2264,(R Z5671 u106 106),Z2264,Z2264⟩,⟨(R u121 Z2939 121),(R Z6490 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4248 u87 87),(R Z7672 u64 64),(R u79 Z748 79)⟩,⟨(R u65 Z1689 65),(R (R Z5270 u87 87) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z5812,Z2461,Z2461⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6702,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3470,(R Z7031 u46 46),(R u68 Z169 68)⟩,⟨(R u68 Z1010 68),(R Z4584 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1963,Z5406,Z1963,Z1963⟩,⟨Z2699,Z6118,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z389 1),Z3725,(R Z7287 u46 46),(R u1 Z389 1)⟩,⟨(R u30 Z1294 30),(R (R Z5072 u86 86) u87 87),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u121 Z2126 121),Z5524,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6336 u46 46),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z624 u14 14),Z3885,(R Z7500 u64 64),(R Z624 u14 14)⟩,⟨Z1459,(R Z5177 u86 86),Z1459,Z1459⟩,⟨(R Z2320 u46 46),Z5691,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6578,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4294,(R Z7708 u46 46),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z1760 u106 106),(R Z5292 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2491,Z5834,Z2491,Z2491⟩,⟨(R Z3234 u64 64),Z6755,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3256,Z6787,(R u1 Z8 1)⟩,⟨Z811,Z4300,(R Z7731 u64 64),Z811⟩,⟨Z1765,(R Z5301 u87 87),Z1765,Z1765⟩,⟨Z2496,Z5843,Z2496,Z2496⟩⟩,⟨⟨(R u68 Z174 68),Z3489,Z7039,(R u68 Z174 68)⟩,⟨Z1023,Z4608,Z1023,Z1023⟩,⟨Z1970,Z5413,Z1970,Z1970⟩,⟨Z2705,Z6138,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z421 65),Z3733,(R Z7303 u46 46),(R u65 Z421 65)⟩,⟨Z1316,(R Z5080 u86 86),Z1316,Z1316⟩,⟨(R Z2157 u46 46),Z5530,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2881 u64 64),(R Z6346 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z3970,(R Z7508 u46 46),(R u78 Z631 78)⟩,⟨(R Z1496 u94 94),(R Z5183 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2328,Z5700,Z2328,Z2328⟩,⟨(R u57 Z3010 57),Z6590,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3318,(R Z6855 u64 64),(R u65 Z26 65)⟩,⟨Z890,Z4362,(R Z7795 u64 64),Z890⟩,⟨(R u4 Z1827 4),Z5326,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5947,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3543,(R Z7091 u46 46),(R u65 Z218 65)⟩,⟨Z1131,Z4651,Z1131,Z1131⟩,⟨(R u103 Z2024 103),Z5447,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2737 117),Z6200,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3780,Z7375,(R Z490 u106 106)⟩,⟨Z1350,(R Z5101 u86 86),Z1350,Z1350⟩,⟨Z2213,Z5559,Z2213,Z2213⟩,⟨Z2903,(R Z6400 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z687 78),(R Z4165 u86 86),(R Z7604 u64 64),(R u78 Z687 78)⟩,⟨(R u32 Z1555 32),(R (R Z5212 u87 87) u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u78 Z2394 78),(R Z5770 u106 106),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u124 Z3083 124),Z6634,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3373,(R Z6913 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z940,Z4404,(R (R Z7839 u46 46) u64 64),Z940⟩,⟨(R u68 Z1863 68),Z5358,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2613,Z6006,Z2613,Z2613⟩⟩,⟨⟨(R Z304 u39 39),Z3629,Z7180,(R Z304 u39 39)⟩,⟨(R u32 Z1197 32),Z4692,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2056,Z5476,Z2056,Z2056⟩,⟨(R u53 Z2755 53),Z6258,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3827,Z7425,(R u4 Z548 4)⟩,⟨Z1384,(R Z5133 u86 86),Z1384,Z1384⟩,⟨Z2236,Z5579,Z2236,Z2236⟩,⟨(R u57 Z2926 57),Z6450,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4196 u87 87),Z7655,(R u79 Z737 79)⟩,⟨(R u32 Z1611 32),(R Z5231 u87 87),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2439,Z5796,Z2439,Z2439⟩,⟨(R u124 Z3099 124),(R Z6676 u46 46),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3422,(R Z6991 u64 64),(R u4 Z156 4)⟩,⟨(R u4 Z982 4),Z4494,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1924,Z5390,Z1924,Z1924⟩,⟨Z2672,Z6074,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z361 68),Z3691,(R Z7237 u64 64),(R u68 Z361 68)⟩,⟨(R u121 Z1265 121),(R (R Z5058 u86 86) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2076,Z5495,Z2076,Z2076⟩,⟨(R u53 Z2807 53),Z6306,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3874,Z7474,(R u68 Z589 68)⟩,⟨Z1423,(R Z5164 u86 86),Z1423,Z1423⟩,⟨(R u124 Z2274 124),Z5678,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z2944 121),Z6502,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z753 79),Z4258,(R Z7678 u46 46),(R u79 Z753 79)⟩,⟨Z1706,(R Z5277 u87 87),Z1706,Z1706⟩,⟨(R (R Z2478 u46 46) u64 64),Z5819,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6712 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3263,(R Z6805 u64 64),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4309,(R Z7775 u64 64),(R u65 Z843 65)⟩,⟨(R Z1790 u39 39),(R Z5306 u87 87),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2500,Z5849,Z2500,Z2500⟩⟩,⟨⟨(R u1 Z181 1),Z3496,(R Z7049 u46 46),(R u1 Z181 1)⟩,⟨(R u53 Z1038 53),Z4620,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,(R Z5421 u106 106),Z1974,Z1974⟩,⟨(R u124 Z2710 124),(R Z6154 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z428 65),Z3739,Z7315,(R u65 Z428 65)⟩,⟨Z1330,(R Z5086 u86 86),Z1330,Z1330⟩,⟨(R Z2162 u46 46),(R Z5544 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2890,Z6358,Z2890,Z2890⟩⟩,⟨⟨(R u79 Z637 79),(R Z4130 u86 86),(R Z7538 u64 64),(R u79 Z637 79)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5189 u86 86),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2344,Z5707,Z2344,Z2344⟩,⟨(R u57 Z3014 57),(R Z6598 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3331,(R Z6879 u46 46),(R u65 Z30 65)⟩,⟨(R Z911 u86 86),Z4373,Z7803,(R Z911 u86 86)⟩,⟨(R u4 Z1834 4),Z5332,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2560,Z5962,Z2560,Z2560⟩⟩,⟨⟨Z244,Z3575,(R Z7114 u46 46),Z244⟩,⟨Z1146,Z4659,Z1146,Z1146⟩,⟨(R u103 Z2028 103),Z5452,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2741 117),Z6212,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z517,Z3789,Z7390,Z517⟩,⟨Z1364,(R Z5107 u86 86),Z1364,Z1364⟩,⟨Z2219,Z5564,Z2219,Z2219⟩,⟨Z2907,Z6418,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z696 78),(R Z4174 u86 86),(R Z7627 u46 46),(R u78 Z696 78)⟩,⟨(R u32 Z1562 32),(R Z5216 u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2404,(R Z5778 u106 106),Z2404,Z2404⟩,⟨(R u124 Z3087 124),(R Z6650 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3380,Z6934,(R u4 (R u1 Z91 1) 4)⟩,⟨Z952,Z4414,(R Z7847 u64 64),Z952⟩,⟨(R u53 Z1879 53),(R Z5373 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2635,Z6020,Z2635,Z2635⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3641,Z7194,(R u103 (R u79 Z322 79) 103)⟩,⟨(R (R Z1231 u86 86) u87 87),Z4704,(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R u103 Z2060 103),Z5481,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2759 53),Z6270,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3831,(R Z7430 u46 46),(R u4 Z557 4)⟩,⟨Z1389,(R (R Z5148 u86 86) u106 106),Z1389,Z1389⟩,⟨Z2240,Z5586,Z2240,Z2240⟩,⟨(R u121 Z2932 121),Z6470,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4214 u87 87) u106 106),(R Z7659 u64 64),(R u79 Z741 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5249 u87 87),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u79 Z2443 79),Z5802,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R u124 Z3103 124),(R Z6686 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3428,(R Z7021 u64 64),(R u68 Z161 68)⟩,⟨(R u4 Z989 4),Z4512,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,Z5396,Z1937,Z1937⟩,⟨Z2689,Z6090,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z371 68),Z3710,(R Z7264 u64 64),(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),(R (R Z5064 u86 86) u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z5501,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2819 53),Z6318,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z599,Z3878,(R Z7479 u46 46),Z599⟩,⟨(R u124 Z1435 124),(R Z5168 u86 86),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2287 124),Z5682,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 Z2952 57),Z6522,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4274 u106 106),(R Z7682 u46 46),(R u79 Z757 79)⟩,⟨Z1729,(R Z5283 u87 87),Z1729,Z1729⟩,⟨Z2483,Z5824,Z2483,Z2483⟩,⟨(R Z3208 u94 94),(R Z6727 u46 46),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3295 124),Z6821,(R u1 Z16 1)⟩,⟨Z864,Z4314,(R Z7783 u46 46),Z864⟩,⟨(R u103 Z1802 103),Z5315,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2504,Z5856,Z2504,Z2504⟩⟩,⟨⟨(R u1 Z192 1),Z3505,Z7059,(R u1 Z192 1)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4632,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u103 Z2007 103),Z5425,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2724 53),(R Z6168 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z440,Z3759,Z7335,Z440⟩,⟨Z1338,(R (R Z5092 u86 86) u106 106),Z1338,Z1338⟩,⟨Z2196,(R Z5550 u106 106),Z2196,Z2196⟩,⟨Z2894,Z6374,Z2894,Z2894⟩⟩,⟨⟨(R u79 Z641 79),(R Z4144 u86 86),Z7573,(R u79 Z641 79)⟩,⟨(R u30 Z1507 30),(R Z5196 u87 87),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2377,(R Z5759 u106 106),Z2377,Z2377⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6608,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,(R Z6900 u64 64),(R u65 Z34 65)⟩,⟨(R Z916 u86 86),(R Z4382 u106 106),(R Z7812 u46 46),(R Z916 u86 86)⟩,⟨(R u68 Z1848 68),Z5336,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2582,Z5974,Z2582,Z2582⟩⟩,⟨⟨(R Z253 u14 14),Z3589,Z7140,(R Z253 u14 14)⟩,⟨Z1154,Z4669,Z1154,Z1154⟩,⟨Z2044,(R Z5466 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2745 117),Z6224,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3795,Z7402,(R u79 Z526 79)⟩,⟨Z1369,(R Z5111 u86 86),Z1369,Z1369⟩,⟨Z2225,Z5568,Z2225,Z2225⟩,⟨Z2911,Z6430,Z2911,Z2911⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4184 u86 86),Z7635,(R (R u78 Z702 78) u94 94)⟩,⟨Z1571,(R Z5221 u87 87),Z1571,Z1571⟩,⟨(R u103 Z2429 103),(R Z5784 u106 106),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u124 Z3091 124),(R Z6658 u46 46),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3386,(R Z6945 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z967,Z4418,Z967,Z967⟩,⟨(R u117 Z1903 117),(R Z5378 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2659,Z6030,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z340 4),Z3647,Z7207,(R u4 Z340 4)⟩,⟨Z1235,Z4716,Z1235,Z1235⟩,⟨(R u103 Z2065 103),Z5486,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2763 53),Z6282,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3837,Z7438,(R u4 Z564 4)⟩,⟨Z1393,(R (R Z5153 u86 86) u106 106),Z1393,Z1393⟩,⟨Z2244,(R Z5667 u106 106),Z2244,Z2244⟩,⟨(R u121 Z2936 121),Z6482,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4239 u87 87),Z7664,(R u79 Z745 79)⟩,⟨Z1659,(R Z5256 u87 87),Z1659,Z1659⟩,⟨(R u103 (R u79 Z2447 79) 103),Z5807,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6694 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3445,(R Z7027 u46 46),(R u68 Z166 68)⟩,⟨(R u68 Z1004 68),(R Z4567 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1954,Z5401,Z1954,Z1954⟩,⟨Z2693,Z6110,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z378 68),Z3719,(R Z7283 u46 46),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R (R Z5068 u86 86) u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),Z5508,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6330,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3882,(R Z7484 u46 46),(R (R Z621 u14 14) u15 15)⟩,⟨(R u30 Z1450 30),(R Z5173 u86 86),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2316 u46 46),Z5687,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 Z2956 57),(R Z6532 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4290,(R Z7701 u46 46),(R (R Z780 u14 14) u15 15)⟩,⟨Z1741,(R Z5288 u87 87),Z1741,Z1741⟩,⟨Z2488,Z5830,Z2488,Z2488⟩,⟨Z3231,Z6736,Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3304,(R Z6828 u64 64),(R u65 Z21 65)⟩,⟨Z885,Z4346,(R Z7790 u64 64),Z885⟩,⟨Z1815,Z5321,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5864,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3536,Z7080,(R u65 Z207 65)⟩,⟨Z1088,Z4643,Z1088,Z1088⟩,⟨(R u103 Z2012 103),Z5430,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2729 53),Z6178,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3763,(R Z7342 u64 64),(R Z462 u14 14)⟩,⟨Z1343,(R Z5096 u86 86),Z1343,Z1343⟩,⟨Z2207,Z5554,Z2207,Z2207⟩,⟨Z2898,(R Z6386 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z680 78),(R Z4160 u86 86),Z7585,(R u78 Z680 78)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5206 u87 87),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u78 Z2384 78),(R Z5766 u106 106),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 Z3038 121),Z6622,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3355,Z6908,(R u4 (R u1 Z39 1) 4)⟩,⟨Z926,Z4392,(R Z7833 u46 46),Z926⟩,⟨(R u68 Z1857 68),Z5354,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2607,Z5994,Z2607,Z2607⟩⟩,⟨⟨(R u78 Z269 78),Z3613,(R (R Z7169 u46 46) u64 64),(R u78 Z269 78)⟩,⟨Z1186,Z4676,Z1186,Z1186⟩,⟨Z2050,(R Z5472 u106 106),Z2050,Z2050⟩,⟨(R u117 Z2751 117),Z6236,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z535,Z3803,Z7412,Z535⟩,⟨Z1374,(R Z5129 u86 86),Z1374,Z1374⟩,⟨Z2232,Z5573,Z2232,Z2232⟩,⟨(R u57 Z2918 57),Z6442,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4188 u86 86),Z7640,(R u79 Z733 79)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5227 u87 87),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u103 Z2435 103),Z5790,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u124 Z3095 124),Z6668,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3415,Z6976,(R u4 Z147 4)⟩,⟨(R u4 Z973 4),(R Z4475 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5383,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2663,Z6050,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z347 4),Z3675,(R Z7226 u64 64),(R u4 Z347 4)⟩,⟨(R u57 Z1245 57),Z4730,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2070,Z5490,Z2070,Z2070⟩,⟨(R u117 Z2784 117),Z6294,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3861,(R Z7457 u46 46),(R u68 Z581 68)⟩,⟨(R u32 Z1399 32),(R Z5158 u86 86),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2265 u60 60),Z5672,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u121 Z2940 121),(R Z6491 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4250 u87 87),Z7673,(R u79 Z749 79)⟩,⟨(R u65 Z1692 65),(R (R Z5271 u87 87) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z5813,Z2463,Z2463⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6704,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3471,(R (R Z7033 u46 46) u64 64),(R u68 Z170 68)⟩,⟨(R u68 Z1012 68),(R Z4588 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1964,Z5407,Z1964,Z1964⟩,⟨(R u124 Z2700 124),Z6122,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u1 Z392 1),Z3726,(R (R Z7289 u46 46) u64 64),(R u1 Z392 1)⟩,⟨(R u30 Z1299 30),(R Z5073 u86 86),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u121 Z2128 121),Z5525,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2859,Z6338,Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3886,Z7503,(R u79 (R u78 Z626 78) 79)⟩,⟨Z1473,(R Z5178 u86 86),Z1473,Z1473⟩,⟨Z2321,Z5692,Z2321,Z2321⟩,⟨(R u121 Z2977 121),Z6580,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z791 79),Z4295,(R Z7719 u46 46),(R u79 Z791 79)⟩,⟨Z1761,(R Z5294 u87 87),Z1761,Z1761⟩,⟨Z2492,Z5837,Z2492,Z2492⟩,⟨(R Z3235 u64 64),(R Z6760 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3258,(R Z6789 u46 46),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z4305,Z7770,(R u1 Z814 1)⟩,⟨(R Z1787 u39 39),(R Z5302 u87 87),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2497,Z5845,Z2497,Z2497⟩⟩,⟨⟨Z175,Z3491,Z7044,Z175⟩,⟨(R u53 Z1027 53),Z4616,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1971,Z5414,Z1971,Z1971⟩,⟨(R u124 Z2706 124),Z6140,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z422 65),Z3735,Z7305,(R u65 Z422 65)⟩,⟨Z1317,(R Z5081 u86 86),Z1317,Z1317⟩,⟨(R Z2158 u46 46),Z5531,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2882,(R Z6348 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4122 u86 86) u87 87),Z7510,(R u78 Z633 78)⟩,⟨(R Z1497 u94 94),(R Z5185 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2332,Z5701,Z2332,Z2332⟩,⟨(R u57 Z3011 57),Z6592,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3319,(R Z6865 u46 46),(R u65 Z27 65)⟩,⟨Z892,Z4364,(R Z7796 u64 64),Z892⟩,⟨(R u4 Z1828 4),Z5328,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5954,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3550,Z7098,(R u65 Z219 65)⟩,⟨Z1134,Z4652,Z1134,Z1134⟩,⟨(R u103 Z2025 103),Z5448,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2738 117),Z6202,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z493,Z3782,(R Z7384 u46 46),Z493⟩,⟨Z1355,(R Z5103 u86 86),Z1355,Z1355⟩,⟨Z2215,Z5560,Z2215,Z2215⟩,⟨Z2904,Z6402,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z689 78),(R Z4166 u86 86),(R Z7611 u64 64),(R u78 Z689 78)⟩,⟨(R u32 Z1557 32),(R Z5213 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2395 u106 106),(R Z5772 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u124 Z3084 124),(R Z6638 u46 46),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨Z88,Z3375,(R Z6916 u64 64),Z88⟩,⟨Z941,Z4406,(R Z7841 u64 64),Z941⟩,⟨(R u68 Z1864 68),Z5359,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2623,Z6010,Z2623,Z2623⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3632,(R Z7184 u46 46),(R (R Z306 u15 15) u39 39)⟩,⟨Z1205,Z4696,Z1205,Z1205⟩,⟨(R u103 Z2057 103),Z5477,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2756 53),Z6260,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3828,Z7426,(R u4 Z551 4)⟩,⟨Z1386,(R Z5134 u86 86),Z1386,Z1386⟩,⟨Z2237,Z5580,Z2237,Z2237⟩,⟨(R u57 Z2929 57),Z6457,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4198 u87 87),(R Z7656 u46 46),(R u79 Z738 79)⟩,⟨(R u32 Z1612 32),(R Z5233 u87 87),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u79 Z2440 79),Z5798,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u124 Z3100 124),Z6678,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3424,(R Z7005 u46 46),(R u4 Z158 4)⟩,⟨(R u4 Z984 4),Z4500,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1925,Z5391,Z1925,Z1925⟩,⟨Z2673,Z6078,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z365 68),Z3692,Z7260,(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R (R Z5059 u86 86) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2082,Z5497,Z2082,Z2082⟩,⟨(R u53 Z2808 53),Z6308,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3875,(R Z7475 u46 46),(R u68 Z590 68)⟩,⟨(R u124 Z1424 124),(R Z5165 u86 86),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u124 Z2276 124),Z5679,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z2945 121),Z6510,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z754 79),Z4260,Z7679,(R u79 Z754 79)⟩,⟨Z1712,(R Z5278 u87 87),Z1712,Z1712⟩,⟨(R (R Z2480 u46 46) u64 64),Z5821,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3205,Z6716,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u124 Z3291 124),(R Z6814 u46 46),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4310,(R Z7778 u46 46),(R u65 Z845 65)⟩,⟨(R u103 Z1796 103),(R Z5308 u87 87),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2501,Z5852,Z2501,Z2501⟩⟩,⟨⟨(R u1 Z182 1),Z3498,Z7051,(R u1 Z182 1)⟩,⟨(R u53 Z1039 53),Z4624,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1975,Z5422,Z1975,Z1975⟩,⟨Z2715,Z6160,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z430 65),Z3750,Z7323,(R u65 Z430 65)⟩,⟨(R Z1335 u94 94),(R Z5087 u86 86),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2189,(R Z5546 u106 106),Z2189,Z2189⟩,⟨Z2891,Z6366,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z638 79),(R Z4134 u86 86),(R (R Z7563 u46 46) u64 64),(R u79 Z638 79)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5192 u86 86),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2345,(R Z5754 u106 106),Z2345,Z2345⟩,⟨(R u57 Z3015 57),(R Z6600 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3335,(R (R Z6880 u46 46) u64 64),(R u65 Z31 65)⟩,⟨(R Z913 u86 86),Z4374,(R Z7804 u46 46),(R Z913 u86 86)⟩,⟨(R u4 Z1836 4),Z5333,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2576,Z5966,Z2576,Z2576⟩⟩,⟨⟨(R Z249 u14 14),Z3577,(R Z7117 u64 64),(R Z249 u14 14)⟩,⟨Z1150,Z4660,Z1150,Z1150⟩,⟨(R u103 Z2029 103),Z5453,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2742 117),Z6214,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3792,(R Z7391 u64 64),(R Z518 u15 15)⟩,⟨Z1366,(R Z5108 u86 86),Z1366,Z1366⟩,⟨Z2220,Z5565,Z2220,Z2220⟩,⟨Z2908,Z6422,Z2908,Z2908⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4175 u86 86),(R (R Z7629 u46 46) u64 64),(R (R u78 Z699 78) u94 94)⟩,⟨Z1564,(R Z5217 u87 87),Z1564,Z1564⟩,⟨Z2407,(R Z5779 u106 106),Z2407,Z2407⟩,⟨(R u124 Z3088 124),(R Z6652 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3382,Z6940,(R u4 (R u1 Z92 1) 4)⟩,⟨Z958,Z4415,(R (R Z7850 u46 46) u64 64),Z958⟩,⟨(R u53 Z1888 53),(R Z5375 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2639,Z6022,Z2639,Z2639⟩⟩,⟨⟨Z334,Z3642,Z7197,Z334⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),Z4706,(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R u103 Z2061 103),Z5482,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2760 53),Z6272,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3832,Z7431,(R u4 Z560 4)⟩,⟨Z1390,(R (R Z5149 u86 86) u106 106),Z1390,Z1390⟩,⟨Z2241,(R Z5663 u106 106),Z2241,Z2241⟩,⟨(R u121 Z2933 121),Z6473,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4220 u87 87),Z7661,(R u79 Z742 79)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5250 u87 87),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u103 Z2444 103),Z5803,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u124 Z3104 124),(R Z6688 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3430,(R Z7023 u46 46),(R u68 Z162 68)⟩,⟨(R u4 Z990 4),(R Z4556 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1945 u46 46),Z5397,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2690 u60 60),Z6094,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z372 68),Z3712,Z7270,(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),(R (R Z5065 u86 86) u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z5502,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2821 53),Z6322,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z618,Z3879,Z7481,Z618⟩,⟨(R u124 Z1436 124),(R Z5170 u86 86),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2290 u106 106),Z5683,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2953 57),Z6524,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z758,(R Z4275 u106 106),(R (R Z7684 u46 46) u64 64),Z758⟩,⟨Z1734,(R Z5284 u87 87),Z1734,Z1734⟩,⟨Z2484,Z5826,Z2484,Z2484⟩,⟨(R Z3209 u94 94),(R Z6730 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u124 Z3296 124),Z6823,(R u1 Z17 1)⟩,⟨Z877,Z4316,(R Z7786 u64 64),Z877⟩,⟨(R u103 Z1803 103),(R Z5317 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2505,Z5858,Z2505,Z2505⟩⟩,⟨⟨(R u1 Z193 1),Z3527,Z7066,(R u1 Z193 1)⟩,⟨Z1082,Z4636,Z1082,Z1082⟩,⟨(R u103 Z2008 103),Z5426,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2725 53),Z6170,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z450,Z3760,Z7338,Z450⟩,⟨(R Z1339 u94 94),(R Z5093 u86 86),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2198,Z5551,Z2198,Z2198⟩,⟨Z2895,Z6378,Z2895,Z2895⟩⟩,⟨⟨Z644,(R (R Z4150 u86 86) u106 106),(R Z7574 u46 46),Z644⟩,⟨(R u30 Z1509 30),(R (R Z5198 u87 87) u106 106),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u78 Z2378 78),(R Z5760 u106 106),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6610,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3351,Z6901,(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R Z4384 u106 106),(R (R Z7814 u46 46) u64 64),Z917⟩,⟨(R u68 Z1851 68),Z5338,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2585,Z5978,Z2585,Z2585⟩⟩,⟨⟨(R Z254 u14 14),Z3591,(R Z7141 u46 46),(R Z254 u14 14)⟩,⟨Z1155,Z4671,Z1155,Z1155⟩,⟨Z2045,(R Z5467 u106 106),Z2045,Z2045⟩,⟨(R u117 Z2747 117),Z6226,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z529,Z3797,(R Z7407 u46 46),Z529⟩,⟨Z1370,(R Z5113 u86 86),Z1370,Z1370⟩,⟨Z2226,Z5570,Z2226,Z2226⟩,⟨(R u57 Z2914 57),(R Z6434 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4185 u86 86),Z7637,(R (R u78 Z703 78) u94 94)⟩,⟨(R u79 Z1591 79),(R Z5223 u87 87),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u79 Z2431 79),(R Z5785 u106 106),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u124 Z3092 124),Z6662,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3390,(R Z6958 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z968 u87 87),Z4419,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1905 117),(R Z5380 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2660,Z6034,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z341 4),Z3649,Z7209,(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),Z4718,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2066 103),Z5487,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2780 117),Z6284,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3839,(R Z7440 u46 46),(R u68 Z574 68)⟩,⟨Z1394,(R (R Z5155 u86 86) u106 106),Z1394,Z1394⟩,⟨Z2255,(R Z5668 u106 106),Z2255,Z2255⟩,⟨(R u121 Z2937 121),Z6486,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4240 u87 87),(R Z7666 u64 64),(R u79 Z746 79)⟩,⟨(R u1 Z1663 1),(R Z5257 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z5809,Z2454,Z2454⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6698 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3446,Z7029,(R u68 Z167 68)⟩,⟨(R u68 Z1006 68),(R Z4576 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1959,Z5402,Z1959,Z1959⟩,⟨(R u124 Z2694 124),Z6112,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3721,Z7285,(R u68 Z379 68)⟩,⟨Z1282,(R (R Z5069 u86 86) u87 87),Z1282,Z1282⟩,⟨(R u121 Z2123 121),(R Z5522 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2843 117),Z6332,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3883,(R (R Z7485 u46 46) u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R u30 Z1453 30),(R Z5174 u86 86),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R Z2318 u46 46),Z5688,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6570,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4291,Z7702,(R u79 (R u78 Z785 78) 79)⟩,⟨Z1744,(R Z5290 u87 87),Z1744,Z1744⟩,⟨Z2489,Z5831,Z2489,Z2489⟩,⟨(R Z3232 u64 64),Z6739,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3307 124),(R Z6835 u46 46),(R u65 Z22 65)⟩,⟨Z887,Z4350,(R Z7791 u46 46),Z887⟩,⟨Z1818,Z5322,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5865,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3538,Z7083,(R u65 Z208 65)⟩,⟨(R u30 Z1090 30),Z4644,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u103 Z2013 103),(R Z5444 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2731 53),Z6182,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z464,Z3775,(R Z7352 u64 64),Z464⟩,⟨Z1346,(R Z5097 u86 86),Z1346,Z1346⟩,⟨Z2208,Z5555,Z2208,Z2208⟩,⟨Z2899,Z6390,Z2899,Z2899⟩⟩,⟨⟨(R u78 Z682 78),(R Z4161 u86 86),(R Z7587 u64 64),(R u78 Z682 78)⟩,⟨(R u30 Z1518 30),(R Z5207 u87 87),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2388,(R Z5767 u106 106),Z2388,Z2388⟩,⟨(R u121 Z3039 121),(R Z6626 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3357,Z6909,(R u68 (R u65 Z62 65) 68)⟩,⟨Z928,Z4396,Z7835,Z928⟩,⟨(R u68 Z1859 68),Z5355,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2608,Z5998,Z2608,Z2608⟩⟩,⟨⟨(R Z277 u86 86),Z3617,(R Z7171 u64 64),(R Z277 u86 86)⟩,⟨(R u32 Z1187 32),Z4685,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2052 u39 39),Z5473,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2752 117),Z6238,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z538 79),Z3806,Z7414,(R u79 Z538 79)⟩,⟨Z1375,(R Z5130 u86 86),Z1375,Z1375⟩,⟨Z2233,Z5575,Z2233,Z2233⟩,⟨(R u57 Z2920 57),(R Z6446 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4190 u87 87),(R Z7642 u64 64),(R u79 Z734 79)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5228 u87 87),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u103 (R u79 Z2436 79) 103),Z5792,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨(R u124 Z3096 124),(R Z6670 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3417,Z6977,(R u4 Z152 4)⟩,⟨(R u4 Z976 4),Z4480,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5386,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2665,Z6054,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z351 4),Z3677,Z7229,(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),Z4731,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2071,Z5492,Z2071,Z2071⟩,⟨(R u117 Z2785 117),Z6298,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3866,(R Z7460 u64 64),(R u68 Z583 68)⟩,⟨(R u32 Z1400 32),(R Z5159 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2266 u60 60),Z5673,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z2941 121),(R Z6492 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4252 u87 87),(R Z7674 u46 46),(R u79 Z750 79)⟩,⟨(R u65 Z1694 65),(R (R Z5273 u87 87) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z5816,Z2472,Z2472⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6706 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3472,(R Z7035 u64 64),(R u68 Z171 68)⟩,⟨(R u68 Z1013 68),Z4596,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1965,Z5408,Z1965,Z1965⟩,⟨(R u124 Z2701 124),Z6126,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3727,(R Z7291 u64 64),(R u1 Z398 1)⟩,⟨(R u30 Z1300 30),(R Z5074 u86 86),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2131 u106 106),Z5526,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2865,Z6340,Z2865,Z2865⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3910,Z7504,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1484,(R Z5179 u86 86),Z1484,Z1484⟩,⟨Z2322,Z5696,Z2322,Z2322⟩,⟨(R u121 Z2979 121),Z6581,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z793 79),Z4296,(R Z7723 u46 46),(R u79 Z793 79)⟩,⟨(R Z1762 u106 106),(R Z5296 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2493,Z5839,Z2493,Z2493⟩,⟨Z3237,Z6770,Z3237,Z3237⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38159 ok38159)
