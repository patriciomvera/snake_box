import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s35155 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195149) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 1135020364855738446) (lf 11476967587) (lf 11476967587)) (node (lf 175926021586976) (lf 927853681478058060) (lf 175926021586976) (lf 175926021586976)) (node (lf 1876195) (lf 140752723623998) (lf 1876195) (lf 1876195))) (node (node (lf 1384601) (lf 3440955) (lf 1384601) (lf 1384601)) (node (lf 1417387) (lf 139646903238776) (lf 1417387) (lf 1417387)) (node (lf 13758980291) (lf 16107110512) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 846773496498749454) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 3539307) (lf 1543675923) (lf 1543675923)) (node (lf 1080961228892078224) (lf 9297978767246163886132) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595533) (lf 1022418280012775438) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488242360368) (lf 1153018271965249562) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550627475) (lf 927840484519739397) (lf 12550627475) (lf 12550627475)) (node (lf 3825655861) (lf 9371873831031705026614) (lf 3825655861) (lf 3825655861)) (node (lf 1126021967331868826) (lf 1022408385884373028) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16577781943) (lf 1153022671488221232) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204359) (lf 3326229) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 16107233392) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 9371972922318135263308) (lf 125907840344261) (lf 125907840344261)) (node (lf 8707908163813707907236) (lf 140751447810128) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10403045515) (lf 3162439) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292645) (lf 7527109346167288709164) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1144034160576233562) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 1153043559927758862) (lf 1859787) (lf 1859787))) (node (node (lf 1243022086067363844) (lf 3449251) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12550824083) (lf 8265069185507607035956) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966672) (lf 1022418280415428628) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9445818464106941382832) (lf 846777895753285664) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12684894349) (lf 12214902838) (lf 12684894349) (lf 12684894349)) (node (lf 101717040857240) (lf 9371954895824997842998) (lf 101717040857240) (lf 101717040857240)) (node (lf 1576312652513886286) (lf 1022424878693253158) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 2072701) (lf 1153049059767681072) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1613957) (lf 3178789) (lf 1613957) (lf 1613957)) (node (lf 12282290339) (lf 1026940570868416602) (lf 12282290339) (lf 12282290339)) (node (lf 15503777987) (lf 8412724217184495861838) (lf 15503777987) (lf 15503777987)) (node (lf 1908841) (lf 6493974566855176880140) (lf 1908841) (lf 1908841))) (node (node (lf 1215980696489771014) (lf 3277145) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 8707709976289488437388) (lf 9298086849239174463532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784527) (lf 1135032458745413732) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177957) (lf 1153025968144105492) (lf 16175177957) (lf 16175177957))) (node (node (lf 1677910037) (lf 3506559) (lf 1677910037) (lf 1677910037)) (node (lf 101716973625493) (lf 9371927873127721943092) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967054487) (lf 103364160151574) (lf 14967054487) (lf 14967054487)) (node (lf 2007267) (lf 1153012775078117412) (lf 2007267) (lf 2007267))) (node (node (lf 14966595727) (lf 12483338298) (lf 14966595727) (lf 14966595727)) (node (lf 103916399665325) (lf 113262180548666) (lf 103916399665325) (lf 103916399665325)) (node (lf 1827023) (lf 140752723509296) (lf 1827023) (lf 1827023)) (node (lf 141304358756543) (lf 1153043562746331192) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 598033) (lf 3244337) (lf 598033) (lf 598033)) (node (lf 11879653543) (lf 1080989263955099748) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 139652607492186) (lf 14564270279) (lf 14564270279)) (node (lf 108807751488355205353373736) (lf 1153043559793541132) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3288473613) (lf 3391845) (lf 3288473613) (lf 3288473613)) (node (lf 1071961176731369614) (lf 9371972904725949218860) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781587041621250719886) (lf 1022421578413490188) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 8560117995003019984918) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877013) (lf 11543830572) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730989123407855638) (lf 102266795671606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769417) (lf 1044959918455324698) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389566565) (lf 1153018272770555942) (lf 8389566565) (lf 8389566565))) (node (node (lf 999903581619536014) (lf 1008918475777507404) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1432213954964701238) (lf 8265123232001670463546) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 123710025179297) (lf 108864268427334) (lf 123710025179297) (lf 123710025179297)) (node (lf 3187075) (lf 8560181070686570725444) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548871) (lf 3326221) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 15033475168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 126457528238156) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1022439174357893188) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 1400995) (lf 6715425585324827770924) (lf 1400995) (lf 1400995)) (node (lf 14698537163) (lf 17046683768) (lf 14698537163) (lf 14698537163)) (node (lf 811051) (lf 846777894545326094) (lf 811051) (lf 811051))) (node (node (lf 5570256915) (lf 3441009) (lf 5570256915) (lf 5570256915)) (node (lf 3959873587) (lf 8043618184630142189620) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573265) (lf 1022425976594284558) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507191877809) (lf 8560117997202043240474) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698111123) (lf 981883683873701940) (lf 14698111123) (lf 14698111123)) (node (lf 8120639543) (lf 126456051843126) (lf 8120639543) (lf 8120639543)) (node (lf 6510305357) (lf 124807187562532) (lf 6510305357) (lf 6510305357)) (node (lf 13872496543863466164280) (lf 140750106263600) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335443) (lf 3277079) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 16912449541) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 1144026463994839116) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273252903) (lf 1044959923018727518) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887652990688889487364) (lf 3293511) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 9297996777246626889772) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 9298185957018279116896) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023323630321834) (lf 1153003977911222292) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 11363716797751741530132) (lf 9298086853637220974644) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6107586627) (lf 1022425976996937748) (lf 6107586627) (lf 6107586627)) (node (lf 958547) (lf 855787294031331360) (lf 958547) (lf 958547))) (node (node (lf 103364831690900) (lf 1035927978779656246) (lf 103364831690900) (lf 103364831690900)) (node (lf 1531963) (lf 1035927977907241014) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 140752723427366) (lf 123710025195727) (lf 123710025195727)) (node (lf 1153060609606975724) (lf 999902483718062136) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 319495) (lf 3309861) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 119855828107354) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 8855473096552094679118) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243913) (lf 7231862344203410636812) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187983) (lf 3391835) (lf 1187983) (lf 1187983)) (node (lf 11879637135) (lf 126455380754476) (lf 11879637135) (lf 11879637135)) (node (lf 114912858300615) (lf 1144040757646000230) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484325) (lf 1153043560330412052) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214797333) (lf 125353386082309) (lf 2214797333) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 1026919679140855860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967005335) (lf 1022431474689376278) (lf 14967005335) (lf 14967005335)) (node (lf 2023635) (lf 846777896021721124) (lf 2023635) (lf 2023635))) (node (node (lf 14966546583) (lf 1008908580172857402) (lf 14966546583) (lf 14966546583)) (node (lf 139100906021037) (lf 8855364999165921312826) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338137) (lf 1022421581366280248) (lf 6510338137) (lf 6510338137)) (node (lf 9445881521099197104318) (lf 140750777450566) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 79791760605869320014184452) (lf 3391797) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 1135032458745249799) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 15033368672) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 8191029986742780477454) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5436219409) (lf 3359079) (lf 5436219409) (lf 5436219409)) (node (lf 3288703017) (lf 9371981911925203976236) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 1022435872064864268) (lf 1712209) (lf 1712209)) (node (lf 1974511) (lf 1153025968278323222) (lf 1974511) (lf 1974511))) (node (node (lf 7969822190145161576596) (lf 1080958476085460997) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107957927) (lf 9297996782744185028662) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987383320) (lf 1022413883174158368) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16980549813) (lf 855787294433984550) (lf 16980549813) (lf 16980549813))) (node (node (lf 6509830161) (lf 112159112495180) (lf 6509830161) (lf 6509830161)) (node (lf 17114325179) (lf 8855446063959214129210) (lf 17114325179) (lf 17114325179)) (node (lf 141302345441489) (lf 118759873077336) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326211) (lf 1153035866970128452) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3260687) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 15301927012) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 139651667968076) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 1022435875957178438) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5033271307) (lf 3522881) (lf 5033271307) (lf 5033271307)) (node (lf 12550758539) (lf 8855247897879028072492) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 9371954915616207143002) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 1153022669206519822) (lf 1941731) (lf 1941731))) (node (node (lf 14161191059) (lf 3359091) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 7600977391653600460852) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353741) (lf 1044959917650018318) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419314385) (lf 1153030366593335322) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805797013) (lf 98964972961844) (lf 10805797013) (lf 10805797013)) (node (lf 66524279119913) (lf 139650191573046) (lf 66524279119913) (lf 66524279119913)) (node (lf 191321466421324) (lf 1022435873675477028) (lf 191321466421324) (lf 191321466421324)) (node (lf 1024123) (lf 8191237171017337569328) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1089541) (lf 3195163) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 17046683653) (lf 1368103) (lf 1368103)) (node (lf 12027628456416746422278) (lf 125358150811726) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407277777095) (lf 5903597691702104670220) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887797121270329483268) (lf 3178833) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103915460010125) (lf 8412634126500250615852) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697804) (lf 9298194964217533874272) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584194637) (lf 1153009475469443092) (lf 7584194637) (lf 7584194637))) (node (node (lf 1252030384766599174) (lf 3441021) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 101716973740197) (lf 126455917625396) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 140752723279892) (lf 1728659) (lf 1728659)) (node (lf 974931) (lf 1153029267484344352) (lf 974931) (lf 974931))) (node (node (lf 10805797015) (lf 100064618807350) (lf 10805797015) (lf 10805797015)) (node (lf 11585104751532957843482) (lf 1144014369366933558) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843423) (lf 124807187660848) (lf 1843423) (lf 1843423)) (node (lf 1139548161054703804) (lf 1153025970560024632) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1368199) (lf 3309863) (lf 1368199) (lf 1368199)) (node (lf 7046766631) (lf 1026943869403299936) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 1144027563506466894) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227529) (lf 140750105968652) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13892706443) (lf 3277149) (lf 13892706443) (lf 13892706443)) (node (lf 16040468623) (lf 139649520484396) (lf 16040468623) (lf 16040468623)) (node (lf 131405666967751) (lf 1022399588180606988) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484269) (lf 1153009475603660822) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972959257) (lf 819749699241558060) (lf 5972959257) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 1035926878395613236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577519767) (lf 1022405086678351898) (lf 16577519767) (lf 16577519767)) (node (lf 1859795) (lf 140750106165284) (lf 1859795) (lf 1859795))) (node (node (lf 12819030159) (lf 1135009369739460666) (lf 12819030159) (lf 12819030159)) (node (lf 16980091061) (lf 119859250413626) (lf 16980091061) (lf 16980091061)) (node (lf 53332690018337) (lf 1044959920468590648) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304358904033) (lf 140753059151976) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1646727) (lf 3359031) (lf 1646727) (lf 1646727)) (node (lf 15637881001) (lf 1080990363332509798) (lf 15637881001) (lf 15637881001)) (node (lf 8560262142083443769540) (lf 131956697071716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461608) (lf 6493974567954688507918) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14026940559) (lf 3178857) (lf 14026940559) (lf 14026940559)) (node (lf 11216124826914660876304) (lf 9372080991117006307372) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523155985) (lf 140754333827084) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718415) (lf 8191291199919214952470) (lf 17114718415) (lf 17114718415))) (node (node (lf 1270046982567772170) (lf 94567060668460) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015642742935) (lf 918834387595395126) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866572952) (lf 1022421579755667488) (lf 123159866572952) (lf 123159866572952)) (node (lf 8121147495) (lf 8191246172719034187814) (lf 8121147495) (lf 8121147495))) (node (node (lf 1843361) (lf 13825515598) (lf 1843361) (lf 1843361)) (node (lf 17114325175) (lf 9298185936127558189114) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976446263456) (lf 127558584074344) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3383707) (lf 1153040265150922822) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 15436144742) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 9371954907919625748556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 140754334302278) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 11068532859376786292772) (lf 100067101294636) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388872717) (lf 9371972930014716657754) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 1153030365788028942) (lf 1958115) (lf 1958115))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 8855355988668131672116) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353681) (lf 1022405086275698708) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107210014928) (lf 1153011675298037792) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12684845205) (lf 837769595174993974) (lf 12684845205) (lf 12684845205)) (node (lf 101717107974313) (lf 981884782378696758) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332690034767) (lf 1022413883576811558) (lf 53332690034767) (lf 53332690034767)) (node (lf 2072827) (lf 8191291214212866113584) (lf 2072827) (lf 2072827)))) (node (node (node (lf 565253) (lf 3211553) (lf 565253) (lf 565253)) (node (lf 88859811120682653817520134) (lf 1008926169741606917) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736546106338197510) (lf 138552290541646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266394278) (lf 1153002877862707212) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13758505101) (lf 3342673) (lf 13758505101) (lf 13758505101)) (node (lf 8707709976289488486564) (lf 113261241024556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784587) (lf 1035953266674679908) (lf 52232238784587) (lf 52232238784587)) (node (lf 7315693613) (lf 8191183112428646236180) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237139) (lf 3383707) (lf 1237139) (lf 1237139)) (node (lf 99517816152213) (lf 139650057355316) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564352199) (lf 1022407285433204758) (lf 14564352199) (lf 14564352199)) (node (lf 679987) (lf 1153035864554209312) (lf 679987) (lf 679987))) (node (node (lf 10805764239) (lf 927843783054671877) (lf 10805764239) (lf 10805764239)) (node (lf 9224227824150620029082) (lf 8265060181606887161914) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 1022431476434206768) (lf 1827035) (lf 1827035)) (node (lf 14093884496544902529086) (lf 8191291218610912624696) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598023) (lf 3391789) (lf 598023) (lf 598023)) (node (lf 3825606697) (lf 1144037459715145824) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 126458467762266) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 1153030365653811212) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731791) (lf 3277151) (lf 2214731791) (lf 2214731791)) (node (lf 16040583311) (lf 9371927868729675431980) (lf 16040583311) (lf 16040583311)) (node (lf 131405666967695) (lf 1022408384273760268) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523751535) (lf 6789194535126662774806) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393367) (lf 927836090298646572) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930775) (lf 1135006070466347060) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108004269683425430) (lf 103364428587034) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2007157) (lf 1153040262869221412) (lf 2007157) (lf 2007157))) (node (node (lf 855771900466610318) (lf 13690830853) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4228341815) (lf 131953878499386) (lf 4228341815) (lf 4228341815)) (node (lf 6510223393) (lf 104466221916222) (lf 6510223393) (lf 6510223393)) (node (lf 1157564759124345056) (lf 1153035866567475262) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1646725) (lf 3277113) (lf 1646725) (lf 1646725)) (node (lf 3020251147) (lf 1144040758115811430) (lf 3020251147) (lf 3020251147)) (node (lf 5302214723) (lf 131956831289446) (lf 5302214723) (lf 5302214723)) (node (lf 1080992018976014504) (lf 1153009475066789902) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11879587985) (lf 3342697) (lf 11879587985) (lf 11879587985)) (node (lf 16174686377) (lf 8043600170231632674868) (lf 16174686377) (lf 16174686377)) (node (lf 101553901283135817486237712) (lf 1022405085873045518) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 1153049058022850582) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269907) (lf 819754097153851444) (lf 1269907) (lf 1269907)) (node (lf 9076626847213796245654) (lf 8265069186607118663734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107586587) (lf 1022435873407041568) (lf 6107586587) (lf 6107586587)) (node (lf 17114783975) (lf 846777896827027504) (lf 17114783975) (lf 17114783975))) (node (node (lf 1335331) (lf 1035941173053407310) (lf 1335331) (lf 1335331)) (node (lf 4228259873) (lf 1144016568390189114) (lf 4228259873) (lf 4228259873)) (node (lf 827491) (lf 1022424880303865918) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 1153043564356943952) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 1144027564110495822) (lf 12013838499) (lf 12013838499)) (node (lf 1441185969377509408) (lf 119860458373196) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892579) (lf 1022425980218163268) (lf 1892579) (lf 1892579))) (node (node (lf 1646745) (lf 3473723) (lf 1646745) (lf 1646745)) (node (lf 11611234467) (lf 139647037456504) (lf 11611234467) (lf 11611234467)) (node (lf 14698520779) (lf 138554572243056) (lf 14698520779) (lf 14698520779)) (node (lf 909411) (lf 7674638246268285353998) (lf 909411) (lf 909411))) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 9371765743541136310324) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 103363623280654) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312604388730732592) (lf 846777895350632474) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627467) (lf 12080685108) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136309) (lf 119858981978166) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126021967331803290) (lf 1022413883442593828) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2023607) (lf 855787295105073200) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1335431) (lf 3162391) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 1089656) (lf 125905692598437) (lf 125905692598437)) (node (lf 918844288368394372) (lf 8855473095452583051340) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003056068993060733092) (lf 140752723771472) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11476885643) (lf 3211591) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292621) (lf 7600896322462261133356) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 9372081016405773746266) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859755) (lf 1153049057485979662) (lf 1859755) (lf 1859755))) (node (node (lf 12147925139) (lf 3473785) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 8412643138097551884340) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906933904) (lf 103364025933844) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818463007429755056) (lf 7674674284960909033504) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12684796045) (lf 12214255623) (lf 12684796045) (lf 12684796045)) (node (lf 833265998702641304) (lf 8486529194683838267446) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1576329145255452762) (lf 1022425978204897318) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 1711436586065756268) (lf 855787295641944120) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1105927) (lf 3195173) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 1035947770123173978) (lf 15503515811) (lf 15503515811)) (node (lf 15503843527) (lf 1008919574282502222) (lf 15503843527) (lf 15503843527)) (node (lf 62129454243941) (lf 7674566187574735667212) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9961593089371192508422) (lf 3293529) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819243179) (lf 119858310889516) (lf 12819243179) (lf 12819243179)) (node (lf 52232104501263) (lf 1144039658134372452) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980517101) (lf 1153030366190682132) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214797335) (lf 3539327) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025301) (lf 8855446060660679245876) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577667271) (lf 124807187447830) (lf 16577667271) (lf 16577667271)) (node (lf 2007251) (lf 6789194542823244169252) (lf 2007251) (lf 2007251))) (node (node (lf 14966841505) (lf 12482723847) (lf 14966841505) (lf 14966841505)) (node (lf 12685107381) (lf 8043708259921224646714) (lf 12685107381) (lf 12685107381)) (node (lf 2089183) (lf 140754334122032) (lf 2089183) (lf 2089183)) (node (lf 9445881521099734106334) (lf 999903583498125374) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 335897) (lf 3260721) (lf 335897) (lf 335897)) (node (lf 12416524455) (lf 125352379449349) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 125359358771296) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404901) (lf 1153049057351761932) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5435957261) (lf 3424613) (lf 5435957261) (lf 5435957261)) (node (lf 1071961176731336846) (lf 8855473077860397006892) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125297806) (lf 1022424876948422668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 1153022669743390742) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416458905) (lf 981879285827190828) (lf 12416458905) (lf 12416458905)) (node (lf 93696104703966975552176150) (lf 8043618185729653817398) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769369) (lf 140752723329050) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389566517) (lf 846777896155938854) (lf 8389566517) (lf 8389566517))) (node (node (lf 999903581216882830) (lf 1026932871938015239) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12819325111) (lf 8855419042361449857082) (lf 12819325111) (lf 12819325111)) (node (lf 141302345490641) (lf 124807858847814) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195139) (lf 1153030369411907652) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155659) (lf 3162383) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 15033171975) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 131955086458956) (lf 13356277955) (lf 13356277955)) (node (lf 64328477483045) (lf 1044959921273897028) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 1006739467) (lf 3375425) (lf 1006739467) (lf 1006739467)) (node (lf 1532075) (lf 6862999537914772619308) (lf 1532075) (lf 1532075)) (node (lf 13893197963) (lf 139654889193596) (lf 13893197963) (lf 13893197963)) (node (lf 614443) (lf 7305739393590442262542) (lf 614443) (lf 614443))) (node (node (lf 10134659219) (lf 3457393) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 8412553066105004310580) (lf 3691405347) (lf 3691405347)) (node (lf 132505178595473) (lf 1022431474152505358) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856721) (lf 1153022670011826202) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627467) (lf 1008905281637974068) (lf 12550627467) (lf 12550627467)) (node (lf 3825639465) (lf 131953610063926) (lf 3825639465) (lf 3825639465)) (node (lf 8389402715) (lf 1022421580024102948) (lf 8389402715) (lf 8389402715)) (node (lf 13872496543863466033208) (lf 7674701315354766327856) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597587) (lf 3293463) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 16912523388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878649892996) (lf 9372081008709192351820) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798918) (lf 140754334498910) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797105876965343236) (lf 3342663) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304007577765) (lf 9371783753541599313964) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697860) (lf 9371972933313251541088) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941613) (lf 6789095454835348815892) (lf 1941613) (lf 1941613))) (node (node (lf 10256632912558071889926) (lf 3375485) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93091568007182266614972436) (lf 119858847760436) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107586579) (lf 1022431474555158548) (lf 6107586579) (lf 6107586579)) (node (lf 958515) (lf 140750106132512) (lf 958515) (lf 958515))) (node (node (lf 103364831690892) (lf 1035927978913873974) (lf 103364831690892) (lf 103364831690892)) (node (lf 34638576050203) (lf 9298194941127789690934) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321435) (lf 140754334040102) (lf 15101321435) (lf 15101321435)) (node (lf 9445872513900345131196) (lf 1044938479991849016) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 581639) (lf 3162407) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 1135026961925505114) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 1035941172046774350) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243881) (lf 7674638245168773726220) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13892722831) (lf 3490139) (lf 13892722831) (lf 13892722831)) (node (lf 16040468647) (lf 131952938975276) (lf 16040468647) (lf 16040468647)) (node (lf 122609573945547) (lf 16845865059) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906676941) (lf 1153049057888632852) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410069) (lf 126452897726469) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 9298185932829023305780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14161600663) (lf 1022435872735952918) (lf 14161600663) (lf 14161600663)) (node (lf 2023603) (lf 7231952429390097743908) (lf 2023603) (lf 2023603))) (node (node (lf 12819062927) (lf 102262634921989) (lf 12819062927) (lf 12819062927)) (node (lf 16980091067) (lf 927843785873408058) (lf 16980091067) (lf 16980091067)) (node (lf 6510338129) (lf 1022424879901212728) (lf 6510338129) (lf 6510338129)) (node (lf 9408965512754617893054) (lf 140751448539216) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1187975) (lf 3424565) (lf 1187975) (lf 1187975)) (node (lf 15637749925) (lf 1135032459483644004) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 138553498501216) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388489) (lf 1153003977508569102) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731956877) (lf 3408231) (lf 9731956877) (lf 9731956877)) (node (lf 3288702993) (lf 9372026947921477763116) (lf 3288702993) (lf 3288702993)) (node (lf 44535523156041) (lf 1022439170599796748) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718439) (lf 1153029266813255702) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 1080958476085460999) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 9371783759039157452854) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900407449987383320) (lf 1022418281220735008) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16443547829) (lf 1044938478783889446) (lf 16443547829) (lf 16443547829))) (node (node (lf 1297089471455625232) (lf 112158239719431) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325179) (lf 1008908579166224442) (lf 17114325179) (lf 17114325179)) (node (lf 123709622460577) (lf 124809066807384) (lf 123709622460577) (lf 123709622460577)) (node (lf 3416479) (lf 1153043563551637572) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 3293455) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 15435874309) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 8265123241897275113548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 1022439174492110918) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812062219) (lf 3547567) (lf 1812062219) (lf 1812062219)) (node (lf 1417261) (lf 810742498980167724) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 8486529214475047567450) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056429) (lf 140750105985038) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 112162266251316) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556881) (lf 140752723230734) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419314353) (lf 1153035864151556122) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805797005) (lf 1135006071204577332) (lf 10805797005) (lf 10805797005)) (node (lf 66524279119897) (lf 8265123229802647207990) (lf 66524279119897) (lf 66524279119897)) (node (lf 1567320846489043020) (lf 1044959919126413348) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 1040507) (lf 1153029268558086192) (lf 1040507) (lf 1040507)))) (node (node (node (lf 106501) (lf 3244315) (lf 106501) (lf 106501)) (node (lf 56628540153895) (lf 17046741118) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 126457662455886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 6493893502061884063756) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11610988683) (lf 3211601) (lf 11610988683) (lf 11610988683)) (node (lf 130303739076749) (lf 918828890037256236) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 9371981940512506298464) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194605) (lf 8191147083631627206676) (lf 7584194605) (lf 7584194605))) (node (node (lf 1253527) (lf 3473789) (lf 1253527) (lf 1253527)) (node (lf 101716973740181) (lf 131953475846196) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569923) (lf 140754333892628) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 8191246169420499304480) (lf 974899) (lf 974899))) (node (node (lf 10805797007) (lf 1135007170716205110) (lf 10805797007) (lf 10805797007)) (node (lf 11585104749883086422042) (lf 9372080996614564446262) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321423) (lf 1022421580829409328) (lf 15101321423) (lf 15101321423)) (node (lf 2089087) (lf 7674737348549831868472) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1630343) (lf 3326247) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 1035951068658057312) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 9372081009808703979598) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227497) (lf 1153025967607234572) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1695887) (lf 3342685) (lf 1695887) (lf 1695887)) (node (lf 11476983951) (lf 8265123224305089069100) (lf 11476983951) (lf 11476983951)) (node (lf 114912858267791) (lf 1022401787203895308) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906480301) (lf 846767999477399574) (lf 15906480301) (lf 15906480301))) (node (node (lf 5973155865) (lf 837764097616855084) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 9371981916323250487348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568621060294) (lf 1022407285701640218) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1859763) (lf 1153025969217847332) (lf 1859763) (lf 1859763))) (node (node (lf 14966513807) (lf 1144016568860000314) (lf 14966513807) (lf 14966513807)) (node (lf 16980091053) (lf 123157785346106) (lf 16980091053) (lf 16980091053)) (node (lf 53332689952801) (lf 140749837197368) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224686305) (lf 1153029269497610302) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1187973) (lf 3408183) (lf 1187973) (lf 1187973)) (node (lf 1400875) (lf 1080990361923141639) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 15301804132) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 6789122473134578204686) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10805715085) (lf 3228009) (lf 10805715085) (lf 10805715085)) (node (lf 11879686313) (lf 6863008549512073887796) (lf 11879686313) (lf 11879686313)) (node (lf 62128917192783) (lf 1022398488803180558) (lf 62128917192783) (lf 62128917192783)) (node (lf 2089199) (lf 1153035863883120662) (lf 2089199) (lf 2089199))) (node (node (lf 1270064574753816586) (lf 1135001673158066220) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 7010591510958326464662) (lf 9371864823832450269238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 1022424878290599968) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 1153030367398641702) (lf 8121147447) (lf 8121147447))) (node (node (lf 15100813465) (lf 13825531982) (lf 15100813465) (lf 15100813465)) (node (lf 2089151) (lf 9371972912422530613306) (lf 2089151) (lf 2089151)) (node (lf 1153045214564909216) (lf 17181409379) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178761) (lf 1153043563685855302) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 16107044869) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940559313576148996) (lf 8486529206778466173004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474179749) (lf 1022435876628267088) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403029131) (lf 3260741) (lf 10403029131) (lf 10403029131)) (node (lf 11068532859376786292748) (lf 8855256905078282829868) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436448781) (lf 1035947769116541018) (lf 5436448781) (lf 5436448781)) (node (lf 2056431) (lf 8191291195521168441358) (lf 2056431) (lf 2056431))) (node (node (lf 1243006692703223812) (lf 3375481) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12282388643) (lf 9371864822732938641460) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609906966728) (lf 1022407285298987028) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9445818464107210014896) (lf 846773497706709024) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12684845197) (lf 837769595309211702) (lf 12684845197) (lf 12684845197)) (node (lf 101717107974297) (lf 9298140897932261146678) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701915) (lf 1022418281623388198) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089211) (lf 1153035865627951152) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1155205) (lf 3244321) (lf 1155205) (lf 1155205)) (node (lf 10847144912192639614982) (lf 1008926169741606919) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893181639) (lf 139651802185806) (lf 13893181639) (lf 13893181639)) (node (lf 8781695141208057757862) (lf 1153003977374351372) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13758734477) (lf 3178841) (lf 13758734477) (lf 13758734477)) (node (lf 8707655931444491223180) (lf 8265069181109560524844) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784583) (lf 9298194966416557129828) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501005) (lf 8560117993903508357140) (lf 8389501005) (lf 8389501005))) (node (node (lf 12282159251) (lf 3408255) (lf 12282159251) (lf 12282159251)) (node (lf 103916265447589) (lf 8265123228703135580212) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564352151) (lf 1022408384944848918) (lf 14564352151) (lf 14564352151)) (node (lf 111830139851395718072385586) (lf 1153040262600785952) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12819112087) (lf 927843783054671879) (lf 12819112087) (lf 12819112087)) (node (lf 9224227824150619963546) (lf 8412634134196832010298) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967070927) (lf 1022435874480783408) (lf 14967070927) (lf 14967070927)) (node (lf 14093884496544902398014) (lf 1153035866164822072) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 204805) (lf 3440941) (lf 204805) (lf 204805)) (node (lf 7046832169) (lf 1035953267547095140) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 131956025983066) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642281) (lf 8191291194421656813580) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473615) (lf 3318163) (lf 3288473615) (lf 3288473615)) (node (lf 855780697633505422) (lf 9298167914032467279916) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 122609439662223) (lf 1022413881831981068) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211023) (lf 1153018271696814102) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877015) (lf 11543085061) (lf 14563877015) (lf 14563877015)) (node (lf 31339772698647) (lf 1144013269855305780) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568620961942) (lf 124807187480602) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 8389599349) (lf 1153049058962374692) (lf 8389599349) (lf 8389599349))) (node (node (lf 999887088542466190) (lf 13690830855) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8523341883) (lf 12483231802) (lf 8523341883) (lf 8523341883)) (node (lf 53332287299617) (lf 124807321976894) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304291786976) (lf 1153040264614051902) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1253521) (lf 3309881) (lf 1253521) (lf 1253521)) (node (lf 3959775267) (lf 1144040758250029158) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 15436021862) (lf 6107553867) (lf 6107553867)) (node (lf 909421) (lf 1153011674090078222) (lf 909421) (lf 909421))) (node (node (lf 14027071633) (lf 3359083) (lf 14027071633) (lf 14027071633)) (node (lf 16174686353) (lf 8264961099116549947444) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461298454544) (lf 1022407284896333838) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992464) (lf 6789122479731647971354) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269899) (lf 819754097288069172) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651826838) (lf 8855364996966898057270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905947) (lf 1022439171941974048) (lf 52232909905947) (lf 52232909905947)) (node (lf 2089207) (lf 7674674293757002055728) (lf 2089207) (lf 2089207))) (node (node (lf 2617548835) (lf 1080977169192976462) (lf 2617548835) (lf 2617548835)) (node (lf 3825606689) (lf 9372080998813587701818) (lf 3825606689) (lf 3825606689)) (node (lf 843875) (lf 1022425979815510078) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 1153049061915164752) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90119) (lf 3260685) (lf 90119) (lf 90119)) (node (lf 11476983971) (lf 14630821978) (lf 11476983971) (lf 11476983971)) (node (lf 175925618933792) (lf 123158993305676) (lf 175925618933792) (lf 175925618933792)) (node (lf 1859779) (lf 1022431477776384068) (lf 1859779) (lf 1859779))) (node (node (lf 1646761) (lf 3522875) (lf 1646761) (lf 1646761)) (node (lf 12550774955) (lf 1144052852273938437) (lf 12550774955) (lf 12550774955)) (node (lf 13758980235) (lf 139654083887216) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 8191147080333092323342) (lf 909355) (lf 909355))) (node (node (lf 5570207763) (lf 3375473) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 7600896326860307644468) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595529) (lf 124807187382286) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 7674674281662374150170) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698373275) (lf 12080021511) (lf 14698373275) (lf 14698373275)) (node (lf 3825655849) (lf 123157516910646) (lf 3825655849) (lf 3825655849)) (node (lf 1126020317460381850) (lf 1022418281489170468) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 66527500640313) (lf 891816092124102704) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597575) (lf 3211543) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 983047) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 1035940072535146572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 1044959922616074328) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7453250302387237781643) (lf 3227975) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 102266124582956) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 8486529217773582450784) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056395) (lf 5903633724897170210836) (lf 2056395) (lf 2056395))) (node (node (lf 12147957909) (lf 3539321) (lf 12147957909) (lf 12147957909)) (node (lf 31339638464533) (lf 8486430114392524308532) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609772716176) (lf 124807187431444) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974965) (lf 8191183119025716002848) (lf 974965) (lf 974965))) (node (node (lf 846764701211852940) (lf 12214919222) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 101717040758936) (lf 9371972910223507357750) (lf 101717040758936) (lf 101717040758936)) (node (lf 12913288357932669026382) (lf 1022431475763118118) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 141304224719037) (lf 936852088934760504) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 122887) (lf 3227941) (lf 122887) (lf 122887)) (node (lf 15503646887) (lf 1080983766396960858) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 9371954909019137376334) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 1153009474932572172) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1216014781417381894) (lf 3342681) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 11879669903) (lf 123156845821996) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465414) (lf 9372081021903331885156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177933) (lf 1153035863748902932) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410071) (lf 1105925) (lf 3825410071) (lf 3825410071)) (node (lf 103915996881045) (lf 8486529193584326639668) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564253847) (lf 1022424877619511318) (lf 14564253847) (lf 14564253847)) (node (lf 2007219) (lf 8560081973902582349860) (lf 2007219) (lf 2007219))) (node (node (lf 10403111055) (lf 12483354682) (lf 10403111055) (lf 10403111055)) (node (lf 139100906021045) (lf 8265069188806141919290) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114587343) (lf 103366441852984) (lf 17114587343) (lf 17114587343)) (node (lf 9445881521099734106302) (lf 140750240579646) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 598041) (lf 3309873) (lf 598041) (lf 598041)) (node (lf 15637749927) (lf 125352379449351) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 126458870415456) (lf 14027399365) (lf 14027399365)) (node (lf 128108608659625) (lf 6789068429939049660430) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3288604689) (lf 3457381) (lf 3288604689) (lf 3288604689)) (node (lf 1071961176328683662) (lf 1035922480349102124) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125265038) (lf 1022425976460066828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114734831) (lf 855787293360242710) (lf 17114734831) (lf 17114734831))) (node (node (lf 14563942553) (lf 1008900883591462956) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730989123407757334) (lf 8264979114614571089974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549291054346862616) (lf 1022407286104293408) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 7852564533) (lf 8560118003799113007142) (lf 7852564533) (lf 7852564533))) (node (node (lf 1318945) (lf 1035940073407561804) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 981886981401952314) (lf 12819325111) (lf 12819325111)) (node (lf 123710025113761) (lf 114361826566224) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260675) (lf 8191291225207982391364) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286731) (lf 3211535) (lf 286731) (lf 286731)) (node (lf 29140078370853) (lf 15033491552) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624713411) (lf 13691191372) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 140752723673156) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812045835) (lf 3408193) (lf 1812045835) (lf 1812045835)) (node (lf 1400971) (lf 7600869300864496861228) (lf 1400971) (lf 1400971)) (node (lf 14698504387) (lf 8412724223781565628506) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 7674674275065304383502) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 3959840803) (lf 8855274923874838855732) (lf 3959840803) (lf 3959840803)) (node (lf 123709085556937) (lf 1022435872199081998) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347153) (lf 140750106083354) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14698111115) (lf 1035926879402246196) (lf 14698111115) (lf 14698111115)) (node (lf 3825639449) (lf 12214796342) (lf 3825639449) (lf 3825639449)) (node (lf 8389353549) (lf 1022424878559035428) (lf 8389353549) (lf 8389353549)) (node (lf 13872496543862660726840) (lf 8191210149419573297200) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1597603) (lf 3326231) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 16912449543) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 119860592590926) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 140753059471464) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017446539126980612) (lf 3457359) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 112161729380396) (lf 103915728511117) (lf 103915728511117)) (node (lf 936861435992506508) (lf 8855473106447699329120) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194661) (lf 1153006176934510612) (lf 7584194661) (lf 7584194661))) (node (node (lf 1252013892092182534) (lf 3391869) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11363716796102272647188) (lf 123157382692916) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794259) (lf 1022435872601735188) (lf 1794259) (lf 1794259)) (node (lf 1007735) (lf 7674701306558673305632) (lf 1007735) (lf 1007735))) (node (node (lf 103364428988556) (lf 1080963975053443126) (lf 103364428988556) (lf 103364428988556)) (node (lf 11585104751532957909034) (lf 9371981917422762115126) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321423) (lf 1022418282294476848) (lf 15101321423) (lf 15101321423)) (node (lf 1153060609606975676) (lf 140750106329144) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1171591) (lf 3211559) (lf 1171591) (lf 1171591)) (node (lf 3288670247) (lf 1144034161180262490) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 9298194954321929224270) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755017) (lf 1153018271025725452) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1171595) (lf 3539291) (lf 1171595) (lf 1171595)) (node (lf 12819243151) (lf 11543707692) (lf 12819243151) (lf 12819243151)) (node (lf 114912858300559) (lf 1022395190134030348) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906676909) (lf 1153006177068728342) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893717) (lf 8926461959) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 9371972909123995729972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14966907031) (lf 1044959918186889238) (lf 14966907031) (lf 14966907031)) (node (lf 2056419) (lf 8560118002699601379364) (lf 2056419) (lf 2056419))) (node (node (lf 14966546575) (lf 102262634921991) (lf 14966546575) (lf 14966546575)) (node (lf 12685058221) (lf 9298086856935755857978) (lf 12685058221) (lf 12685058221)) (node (lf 6510338081) (lf 1022431476971077688) (lf 6510338081) (lf 6510338081)) (node (lf 141304359002353) (lf 140751985410136) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1253511) (lf 3473717) (lf 1253511) (lf 1253511)) (node (lf 12416589993) (lf 1144039658604183652) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 139653010145376) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388457) (lf 6789095451536813932558) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10805715087) (lf 3424615) (lf 10805715087) (lf 10805715087)) (node (lf 7583703085) (lf 1135001672419835948) (lf 7583703085) (lf 7583703085)) (node (lf 53331750412365) (lf 1044959917515800588) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 8191246163922941165590) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738707987) (lf 1080958477629521964) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107859607) (lf 112162400469046) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 103364831240224) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 140750106181670) (lf 2023543) (lf 2023543))) (node (node (lf 1319065) (lf 1135019265344110668) (lf 1319065) (lf 1319065)) (node (lf 1564855) (lf 8855464078357723643962) (lf 1564855) (lf 1564855)) (node (lf 141302345441441) (lf 122058407960670) (lf 141302345441441) (lf 141302345441441)) (node (lf 3514795) (lf 8560226107782356140102) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3326223) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 15436128358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 981896877006602316) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 1044959921408114758) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 2885804043) (lf 3178821) (lf 2885804043) (lf 2885804043)) (node (lf 26941055082509) (lf 9371756731943835041836) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996997) (lf 1026940569861783642) (lf 5167996997) (lf 5167996997)) (node (lf 1941707) (lf 1153025967741452302) (lf 1941707) (lf 1941707))) (node (node (lf 12013756563) (lf 3424627) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 8265060178308352278580) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579089) (lf 140754333843470) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 1153040262198132762) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12684894363) (lf 1144013270325116980) (lf 12684894363) (lf 12684894363)) (node (lf 8120639529) (lf 8486484158687564480566) (lf 8120639529) (lf 8120639529)) (node (lf 191323345518668) (lf 140752723410980) (lf 191323345518668) (lf 191323345518668)) (node (lf 1007707) (lf 8191246178216592326704) (lf 1007707) (lf 1007707)))) (node (node (node (lf 172037) (lf 3277083) (lf 172037) (lf 172037)) (node (lf 10846928731713944436742) (lf 17046683655) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12027736542807803314182) (lf 131955220676686) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608413863) (lf 7674485122781442850828) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758472331) (lf 3244369) (lf 13758472331) (lf 13758472331)) (node (lf 130304812884109) (lf 9298077842039919706156) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027648652) (lf 9298240000213807661152) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8389501029) (lf 1153018271562596372) (lf 8389501029) (lf 8389501029))) (node (node (lf 12282175639) (lf 3539325) (lf 12282175639) (lf 12282175639)) (node (lf 103915996995749) (lf 12080578612) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569875) (lf 1022401787874983958) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 1153030366995988512) (lf 811091) (lf 811091))) (node (node (lf 12819112091) (lf 1144014369970962486) (lf 12819112091) (lf 12819112091)) (node (lf 105016045559963) (lf 7600977394952135344186) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114603743) (lf 1022424879364341808) (lf 17114603743) (lf 17114603743)) (node (lf 69826438225983) (lf 8191246182614638837816) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 139271) (lf 3244331) (lf 139271) (lf 139271)) (node (lf 3825541157) (lf 1080987064931844192) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 123159932829786) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738633) (lf 8191237151226128269324) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 3162463) (lf 1187857) (lf 1187857)) (node (lf 12819193999) (lf 981879284820557868) (lf 12819193999) (lf 12819193999)) (node (lf 131406606508239) (lf 1022405085738827788) (lf 131406606508239) (lf 131406606508239)) (node (lf 1957999) (lf 7305658333195195957270) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 837764097751072812) (lf 10268893333) (lf 10268893333)) (node (lf 1499191) (lf 1080962874669400116) (lf 1499191) (lf 1499191)) (node (lf 999917878626533526) (lf 1022413882771505178) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1728691) (lf 1153030367264423972) (lf 1728691) (lf 1728691))) (node (node (lf 14966841495) (lf 1144016568994218042) (lf 14966841495) (lf 14966841495)) (node (lf 1135011022429913260) (lf 125356808634426) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510288977) (lf 140752723574840) (lf 6510288977) (lf 6510288977)) (node (lf 141304291885296) (lf 1153030369009254462) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1253509) (lf 3424567) (lf 1253509) (lf 1253509)) (node (lf 3020251171) (lf 126452897874022) (lf 3020251171) (lf 3020251171)) (node (lf 5302231115) (lf 138553766936676) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 7674566188674247294990) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879456909) (lf 3260777) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 7600878312461798129716) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 1022399588314824718) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958095) (lf 1153040261929697302) (lf 1958095) (lf 1958095))) (node (node (lf 1270064576834265106) (lf 1144008872278605868) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9076653869361651925158) (lf 113261912113206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087635) (lf 1022425977802244128) (lf 6376087635) (lf 6376087635)) (node (lf 8523800679) (lf 8191291208715307974694) (lf 8523800679) (lf 8523800679))) (node (node (lf 15100813465) (lf 981897977524863054) (lf 15100813465) (lf 15100813465)) (node (lf 4228325425) (lf 9372026955618059157562) (lf 4228325425) (lf 4228325425)) (node (lf 1153045214564843680) (lf 17181728956) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211529) (lf 1153049061244076102) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 16107217008) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 8855464088253328293964) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041039229124) (lf 1022439175163199568) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 11068532857727317475340) (lf 819749698234925100) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5167947789) (lf 9298239996915272777818) (lf 5167947789) (lf 5167947789)) (node (lf 1958091) (lf 1153035863346249742) (lf 1958091) (lf 1958091))) (node (node (lf 10182836929063844724740) (lf 3408249) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388627) (lf 113261777895476) (lf 12282388627) (lf 12282388627)) (node (lf 8265082710607389065360) (lf 1022408384810631188) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8892402629997261095088) (lf 7674638256163890004000) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805747853) (lf 918834388467810358) (lf 10805747853) (lf 10805747853)) (node (lf 833265998702641304) (lf 9371927874227233570870) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825498701903) (lf 103365233893414) (lf 69825498701903) (lf 69825498701903)) (node (lf 2056411) (lf 1153040263674527792) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1220741) (lf 3277089) (lf 1220741) (lf 1220741)) (node (lf 12282306727) (lf 1008926172358901850) (lf 12282306727) (lf 12282306727)) (node (lf 15503794375) (lf 8265123242996786741326) (lf 15503794375) (lf 15503794375)) (node (lf 9076843046387410583718) (lf 6493947545257412608012) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046280383705464964) (lf 3211609) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 8855364991469339918380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 9371981942711529554020) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389500973) (lf 1153022669609173012) (lf 8389500973) (lf 8389500973))) (node (node (lf 1499287) (lf 3441023) (lf 1499287) (lf 1499287)) (node (lf 103916265447573) (lf 981883682867068980) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967054535) (lf 1022413882503069718) (lf 14967054535) (lf 14967054535)) (node (lf 2023669) (lf 1153043561135718432) (lf 2023669) (lf 2023669))) (node (node (lf 14966595735) (lf 927843786880041018) (lf 14966595735) (lf 14966595735)) (node (lf 9224218816401005428890) (lf 8855355991966666555450) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587355) (lf 1022439173015715888) (lf 17114587355) (lf 17114587355)) (node (lf 14093884496544365527102) (lf 1153040264211398712) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 204817) (lf 3457325) (lf 204817) (lf 204817)) (node (lf 7046897705) (lf 1035953265466703879) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 14630715482) (lf 13490512069) (lf 13490512069)) (node (lf 108807456308923179341512744) (lf 1153035863212032012) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957263) (lf 3342687) (lf 5435957263) (lf 5435957263)) (node (lf 1071961176731369638) (lf 9371954890327439704108) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8781650092566125297862) (lf 1022418279878557708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 846777895082197014) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780629) (lf 11543814188) (lf 10805780629) (lf 10805780629)) (node (lf 34638307581975) (lf 9372080995515052818484) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568218308758) (lf 1022424877887946778) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 8121131109) (lf 6789194543922755797030) (lf 8121131109) (lf 8121131109))) (node (node (lf 999903581619568790) (lf 13691314252) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 8523341879) (lf 138550948364346) (lf 8523341879) (lf 8523341879)) (node (lf 123710025179345) (lf 107764756799556) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304157569248) (lf 8560289153779092930622) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1384593) (lf 3359035) (lf 1384593) (lf 1384593)) (node (lf 3959775243) (lf 1135039056553410672) (lf 3959775243) (lf 3959775243)) (node (lf 5302214667) (lf 138553901154406) (lf 5302214667) (lf 5302214667)) (node (lf 893027) (lf 8191102044336818536462) (lf 893027) (lf 893027))) (node (node (lf 14027202705) (lf 3391851) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 8486322028001467220020) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553901350691461164236816) (lf 1022408384407977998) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992432) (lf 1153009475872096282) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1532059) (lf 837768495663366196) (lf 1532059) (lf 1532059)) (node (lf 9076653868811560468630) (lf 927841586850152502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825607806998102042) (lf 1044959918857977888) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783927) (lf 8191183127821809025072) (lf 17114783927) (lf 17114783927))) (node (node (lf 2886000675) (lf 1080977169327194190) (lf 2886000675) (lf 2886000675)) (node (lf 175926021652528) (lf 113263388508236) (lf 175926021652528) (lf 175926021652528)) (node (lf 811075) (lf 1022431477373730878) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 1153043564893814872) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155655) (lf 3293453) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 14630838362) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 125358016593996) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 1022435875822960708) (lf 1859747) (lf 1859747))) (node (node (lf 7379454317793767374980) (lf 3211583) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 1144052852877934716) (lf 11611234443) (lf 11611234443)) (node (lf 13893198019) (lf 16912449656) (lf 13893198019) (lf 13893198019)) (node (lf 811083) (lf 1153018271159943182) (lf 811083) (lf 811083))) (node (node (lf 1812127763) (lf 3408241) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 102266661453876) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353743) (lf 1022424877082640398) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363537) (lf 8191183115727181119514) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12550627475) (lf 12080701492) (lf 12550627475) (lf 12550627475)) (node (lf 3825655833) (lf 125356540198966) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956382669815962) (lf 103365099675684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543863466164312) (lf 936852088397889584) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597579) (lf 3227927) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 1106040) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 9371981929517390020684) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 140752723837016) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3260743) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 8855274919476792344620) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 8855464099248444571744) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 6789077440436839301140) (lf 1663147) (lf 1663147))) (node (node (lf 810731505810817156) (lf 3187075) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11363716797751741530148) (lf 927840487338524724) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1728595) (lf 1022424877485293588) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 1153022670414479392) (lf 958563) (lf 958563))) (node (node (lf 87971266199692) (lf 1026920779524898870) (lf 87971266199692) (lf 87971266199692)) (node (lf 101716906541208) (lf 8855473083357955145782) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101321435) (lf 1044959919260631078) (lf 15101321435) (lf 15101321435)) (node (lf 141304224653501) (lf 972880885953790008) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 188423) (lf 3260709) (lf 188423) (lf 188423)) (node (lf 8486322021408760414342) (lf 119855693889626) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 1026933972792016974) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 6789140486433576091660) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731956875) (lf 3359067) (lf 9731956875) (lf 9731956875)) (node (lf 12819243175) (lf 125355869110316) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465358) (lf 1135033558257041510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177901) (lf 1153040261795479572) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972893719) (lf 1089543) (lf 5972893719) (lf 5972893719)) (node (lf 134702322458773) (lf 8855464075059188760628) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577667223) (lf 1022425977131155478) (lf 16577667223) (lf 16577667223)) (node (lf 2023651) (lf 1153018272636338212) (lf 2023651) (lf 2023651))) (node (node (lf 12819062935) (lf 981886982408585274) (lf 12819062935) (lf 12819062935)) (node (lf 12685107373) (lf 8412643141396086767674) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 124807187726392) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 140750643232836) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 598057) (lf 3375413) (lf 598057) (lf 598057)) (node (lf 11879653541) (lf 125353386246244) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 131956428636256) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 1153002877996924942) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436088337) (lf 3539301) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 9298194935630231552044) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 1022431474018287628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 140750106050582) (lf 16175194319) (lf 16175194319))) (node (node (lf 14564139161) (lf 1035922481355735084) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730988573316399126) (lf 837769594302578742) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549304248486395928) (lf 1022408385615937568) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16980549861) (lf 1153022670817132582) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830169) (lf 1035940073541779532) (lf 6509830169) (lf 6509830169)) (node (lf 1564859) (lf 9371927876426256826426) (lf 1564859) (lf 1564859)) (node (lf 141302345490593) (lf 124808529936464) (lf 141302345490593) (lf 141302345490593)) (node (lf 3293443) (lf 8560226106682844512324) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548875) (lf 3244303) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 15301910628) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161584323) (lf 138552156323916) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 1022431477910601798) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2885787659) (lf 3473729) (lf 2885787659) (lf 2885787659)) (node (lf 12550758563) (lf 98967589650476) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 9298167939321234718810) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 8191183109130111352846) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 3539313) (lf 12013707411) (lf 12013707411)) (node (lf 3959840787) (lf 9371783757939645825076) (lf 3959840787) (lf 3959840787)) (node (lf 132505178579145) (lf 1022439170734014478) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 1153025968546758682) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698373275) (lf 1080962875676033076) (lf 14698373275) (lf 14698373275)) (node (lf 8120639541) (lf 138550679928886) (lf 8120639541) (lf 8120639541)) (node (lf 8389402701) (lf 1022431475628900388) (lf 8389402701) (lf 8389402701)) (node (lf 13872496542763149099064) (lf 1153025970023153712) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 7158066364012550996100) (lf 3162395) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 16912539772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630151028807) (lf 123159127523406) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563297027211302) (lf 140754334580840) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887797121270128132100) (lf 3490127) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304007577741) (lf 8265060173910305767468) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 1035951067651424352) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389533805) (lf 6789122476433113088020) (lf 8389533805) (lf 8389533805))) (node (node (lf 1252030384833748998) (lf 3416479) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 103916265447603) (lf 125356405981236) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728707) (lf 1044959918052671508) (lf 1728707) (lf 1728707)) (node (lf 974947) (lf 1153025968949411872) (lf 974947) (lf 974947))) (node (node (lf 103364831641740) (lf 100063611633671) (lf 103364831641740) (lf 103364831641740)) (node (lf 11585104751532957909018) (lf 1135007169977974838) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114603743) (lf 103365904982064) (lf 17114603743) (lf 17114603743)) (node (lf 1153060609606910140) (lf 7674701319752812838968) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1237127) (lf 3227943) (lf 1237127) (lf 1237127)) (node (lf 3825541159) (lf 1026943869269082208) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 1135020364117508174) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 1153022669072302092) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892706443) (lf 3244381) (lf 13892706443) (lf 13892706443)) (node (lf 16040583345) (lf 138550008840236) (lf 16040583345) (lf 16040583345)) (node (lf 122609573945543) (lf 1022398488668962828) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484301) (lf 6789122477532624715798) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825475609) (lf 810742499986800684) (lf 3825475609) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 8855473082258443518004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577716375) (lf 140754333909014) (lf 16577716375) (lf 16577716375)) (node (lf 2056403) (lf 1153022670682914852) (lf 2056403) (lf 2056403))) (node (node (lf 14966841499) (lf 102263642062906) (lf 14966841499) (lf 14966841499)) (node (lf 139100905971885) (lf 9371873833230728282170) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690018385) (lf 1022435875017654328) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304359002337) (lf 140752388063326) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1384583) (lf 3522869) (lf 1384583) (lf 1384583)) (node (lf 15637815465) (lf 1144039658738401380) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 126459138850916) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110461640) (lf 1153006176531857422) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11879456911) (lf 3457383) (lf 11879456911) (lf 11879456911)) (node (lf 7583703057) (lf 1144008871808794668) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434573) (lf 140752723214348) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958119) (lf 1153030366324899862) (lf 1958119) (lf 1958119))) (node (node (lf 50031738707979) (lf 94566926450732) (lf 50031738707979) (lf 50031738707979)) (node (lf 100617327796375) (lf 8855355989767643299894) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 124807187529760) (lf 15101272217) (lf 15101272217)) (node (lf 8523817079) (lf 1153025969352065062) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319057) (lf 1144026464598868044) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 1026922977675739194) (lf 17114325175) (lf 17114325175)) (node (lf 141302345375905) (lf 127555966140515) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 1153035867104346182) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 15435874311) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953832472922519257092) (lf 8412724216084984234060) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 134705812644037) (lf 140752723689542) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 2885902347) (lf 3195205) (lf 2885902347) (lf 2885902347)) (node (lf 11068262641749675245580) (lf 6863008545114027376684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436448837) (lf 9298185953719744233562) (lf 5436448837) (lf 5436448837)) (node (lf 1941675) (lf 1153029266276384782) (lf 1941675) (lf 1941675))) (node (node (lf 7748434236364146507923) (lf 3539315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 8412634130898297126964) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353737) (lf 1022401787740766228) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419117745) (lf 1153049058291286042) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403094669) (lf 1144013269854748679) (lf 10403094669) (lf 10403094669)) (node (lf 94300641405253634983526424) (lf 8855419040162426601526) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1826911) (lf 140754334023716) (lf 1826911) (lf 1826911)) (node (lf 1007675) (lf 1153030368069730352) (lf 1007675) (lf 1007675)))) (node (node (node (lf 303109) (lf 3178785) (lf 303109) (lf 303109)) (node (lf 10847144904496058220550) (lf 17046757502) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12027736546106405347334) (lf 13825409102) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870068535266394310) (lf 1152999579327774732) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11611021453) (lf 3260753) (lf 11611021453) (lf 11611021453)) (node (lf 6936768500368374268044) (lf 9371864818334892130348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 9372081019704308629600) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 7674674278363839266836) (lf 7315693645) (lf 7315693645))) (node (node (lf 12282159251) (lf 3359103) (lf 12282159251) (lf 12282159251)) (node (lf 103915996995733) (lf 138550545711156) (lf 103915996995733) (lf 103915996995733)) (node (lf 14967054547) (lf 1022405086409916438) (lf 14967054547) (lf 14967054547)) (node (lf 811059) (lf 8191291205416773091360) (lf 811059) (lf 811059))) (node (node (lf 14966595739) (lf 918836587491065914) (lf 14966595739) (lf 14966595739)) (node (lf 9224227824150620029098) (lf 112162668904506) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070927) (lf 1022425978875985968) (lf 14967070927) (lf 14967070927)) (node (lf 14093884496544902529118) (lf 1153030368606601272) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 204807) (lf 3375405) (lf 204807) (lf 204807)) (node (lf 7046766629) (lf 1135030260460388448) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 125358956118106) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738601) (lf 1153029266142167052) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1140973581) (lf 3244383) (lf 1140973581) (lf 1140973581)) (node (lf 12819161231) (lf 9298140892434703007788) (lf 12819161231) (lf 12819161231)) (node (lf 122609573945487) (lf 1022407284762116108) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211047) (lf 1153012774138593302) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780631) (lf 918828891043889196) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930791) (lf 9372026952319524274228) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568621060246) (lf 1022418280818081818) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 9224480056518695862450) (lf 1153035864822644772) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966841487) (lf 927853682484691020) (lf 14966841487) (lf 14966841487)) (node (lf 1564735) (lf 126456320278586) (lf 1564735) (lf 1564735)) (node (lf 6510288929) (lf 140749837393976) (lf 6510288929) (lf 6510288929)) (node (lf 141304291885280) (lf 8191291221909447508030) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1384581) (lf 3178809) (lf 1384581) (lf 1384581)) (node (lf 3959791659) (lf 1135033558995271782) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 139653278580836) (lf 6107537483) (lf 6107537483)) (node (lf 1080992019110232232) (lf 8191075022739054264334) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14026940557) (lf 3309929) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 100067638165556) (lf 16174686381) (lf 16174686381)) (node (lf 101553310987325458780586000) (lf 1022401787338113038) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 1153043560464629782) (lf 1974385) (lf 1974385))) (node (node (lf 1270064576834265098) (lf 1144008872412823596) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9076653869361651925142) (lf 8043708257722201391158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087579) (lf 1022431475360464928) (lf 6376087579) (lf 6376087579)) (node (lf 8523800631) (lf 1153035864956862502) (lf 8523800631) (lf 8523800631))) (node (node (lf 15100813457) (lf 1008919575289135182) (lf 15100813457) (lf 15100813457)) (node (lf 4228325409) (lf 1135009369001230394) (lf 4228325409) (lf 4228325409)) (node (lf 1153045214162190496) (lf 17181925564) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3227913) (lf 1153040265822011472) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 1138823) (lf 1138823)) (node (lf 125906229436579) (lf 16107044871) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 1026932873280389196) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 1044959922079203408) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624254603) (lf 3342661) (lf 13624254603) (lf 13624254603)) (node (lf 11068532859376786243596) (lf 9371765739143089799212) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724082885) (lf 1135026961187274842) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958059) (lf 1153040261392826382) (lf 1958059) (lf 1958059))) (node (node (lf 1243022085866012676) (lf 3424633) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12550824099) (lf 8043708256622689763380) (lf 12550824099) (lf 12550824099)) (node (lf 8855378520966094717072) (lf 1022413882368851988) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818464107209818288) (lf 1153018272367902752) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12684894357) (lf 927841587856785462) (lf 12684894357) (lf 12684894357)) (node (lf 101717040857256) (lf 9298167919530025418806) (lf 101717040857256) (lf 101717040857256)) (node (lf 69825364451407) (lf 124807187578918) (lf 69825364451407) (lf 69825364451407)) (node (lf 2056379) (lf 1153043562209460272) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1351813) (lf 3326241) (lf 1351813) (lf 1351813)) (node (lf 15503532199) (lf 1026940570734198874) (lf 15503532199) (lf 15503532199)) (node (lf 13893165251) (lf 981897976518230094) (lf 13893165251) (lf 13893165251)) (node (lf 9076870067985174806694) (lf 1153006176397639692) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171471) (lf 3227993) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 927836089292013612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61029271347279) (lf 9372026978707803340900) (lf 61029271347279) (lf 61029271347279)) (node (lf 7315497005) (lf 140750106034196) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 3473791) (lf 1253401) (lf 1253401)) (node (lf 134702859493557) (lf 9298140896832749518900) (lf 134702859493557) (lf 134702859493557)) (node (lf 16577716441) (lf 1022418280549646358) (lf 16577716441) (lf 16577716441)) (node (lf 2056437) (lf 1153049058693939232) (lf 2056437) (lf 2056437))) (node (node (lf 12819112079) (lf 12482723845) (lf 12819112079) (lf 12819112079)) (node (lf 9224227823600260169882) (lf 918836586618650682) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587343) (lf 1044959919931719728) (lf 17114587343) (lf 17114587343)) (node (lf 115457101795695841518534718) (lf 8560289150480558047288) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335889) (lf 3522861) (lf 335889) (lf 335889)) (node (lf 11342766245) (lf 1035953267681312868) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 138553095848026) (lf 14027399367) (lf 14027399367)) (node (lf 108807751456828358694338600) (lf 1153040261258608652) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214731789) (lf 3375461) (lf 2214731789) (lf 2214731789)) (node (lf 1071953479747289230) (lf 8855464070661142249516) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8191291231262545068174) (lf 103363489062924) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 7674674279463350894614) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393365) (lf 11543085063) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855654) (lf 7600896327959819272246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 1022435873004388378) (lf 1777753) (lf 1777753)) (node (lf 8121131061) (lf 8560081975002093977638) (lf 8121131061) (lf 8121131061))) (node (node (lf 999903581619568782) (lf 981896878013235276) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 69823216705591) (lf 139650460008506) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345490649) (lf 124807724630084) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162371) (lf 7674737355146901635140) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646737) (lf 3391803) (lf 1646737) (lf 1646737)) (node (lf 10994520700901422022666) (lf 138547525812344) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893214411) (lf 139653412798566) (lf 13893214411) (lf 13893214411)) (node (lf 1007725) (lf 1153012773601722382) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 3457387) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 8855256909476329340980) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573325) (lf 1022413881966198798) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510795824) (lf 8191147086930162090010) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1794203) (lf 918833288956182580) (lf 1794203) (lf 1794203)) (node (lf 1515577) (lf 9298086854736732602422) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868874) (lf 140752723378208) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2023655) (lf 8560118009296671146032) (lf 2023655) (lf 2023655))) (node (node (lf 11208532131) (lf 113258758340686) (lf 11208532131) (lf 11208532131)) (node (lf 175926021652512) (lf 8412643151291691417676) (lf 175926021652512) (lf 175926021652512)) (node (lf 811043) (lf 1044959920871243838) (lf 811043) (lf 811043)) (node (lf 3178765) (lf 1153049062854688862) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p35155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c83d8936915b24344565093a12621f28b7c9350fde0ff2863c791218e1e8a8b6c5390ead45ae1838326a2d3250c86248e5864e2394486886ca2cf09dc87d5165807600fc17b82810575216e471892110b5458e182838106bd45861668dfea2bf092c6d3515d858a0b341df513f80d244fc058515b8dd20a2c1f182e4a2b31b943e251578dc618e23e1c5c30f854556821888aa2a724344724d979b86365c14a8cf08fc301143f040c5808a03128a8c6dd0c55453e45b890310791fde48c87f700d120fe45c81eb111220fa88ed11d00d1447e034911f042945360ac8086a29714f42a281e0a29322ec411c9271045451e0b18e18922724bc489873a8ff31fe4034514583d644b68968826a28722f440cc92910314506229856aa27f44a43fa513b8b1644ea89ec58d0b16278289dc58d180944e6080812c9003317c6358589181d05de0bb8800a26f14640435135809a014416f513386c224f443ac92110e9245649089150e7521a64978868917f246445f5131906e202e493880aa25f22fc896c919107544ae1ed83dd16d144a649488009c5f059470cc0f9010d36ae7178dab0c523862893c0fb010d449605b82bca2472004494882494a3011c412812c9483162c62b4a3f948228fc0434a4f949e2944043512180d2085c88fc8430fe91fe63fc811b1206207283bc06920ee230288ec7f7123222d288dc04d05c9211648c8844a23303c4043511785f6021a88ad00f07f9444e0b38086a22309dc1d8510f85ee443637482e0a217094c10a510982fa405e1e39016a20f0c8418f90b8a20b1e5c1ef90cca20703f4043510191262212477c90d11dd422e3cb83df211524de49b887d0f731e4c3dc8733075943fe821892aa1fb1bf417382dca1f71e5c1ec908aa1f3021418050f78eea1b743db50f58d421d442c250f3879643c60be828b0f3e0f9c1dd50ef84da0e9a876c50109c142f623f84aaa01311a404350078f3e401c1de9009063e0c8485e50eb906e20be493882ea1d341dc03450078f3e1a9c1478291200d21ee46d887aa1cf18d433a47f18fe2215a872c6d90f6d23fe47f868c8f871b943e150e38dd20b72870c77b0f8542ee3cf8755063e0c8485d8586925b1e7c0c285830b021a9c3aa83be8fd71fac49650df89de1bfa86ec5110961436e14586a8a1b3034c27143b982fa0ee286bc28b078e435636980bb05791ef63c987bca1a7110c80150d18dc21ef2818c79f2061433e496892f111943363bb87ba87731e7c18c83e50771432e3cf83eb0f9543263cf83e7077d42c63cf818f2161156e3c1813d06f915562ad87490aa9121e2458487005d431e84a90c58f261dd436e87b88c5f17ec31750c38c061bb4221877f0c7d43061f787c4a17f23f43db48fb8fe223ec34648cb8d1a24ac49c88fa8fdb1fb446548c9925e232285ec48f2177123401750b9890a120401750b785da1bf285ac8ed127942ce3028607005d42c629685b90b0d42be36787aea15b165c2ae50ab925a24bc48347e18fc2202c06150a9a01a2412853c6d320c5429636c90a38f261ee2850c2ed0dfd427e30087670d92187a83ec79f20f94276069828b07ce0b8284dc6010d9a418a84cc783027a0dda84bc0bb0575425683d8936a1271fc449587a2a1230ddc847c7550ab923b649088ec87430e84346508d81760afa845c3090759422635790878f221e8a842c69d0d3615fa841c52d0f0616e409e855c8f6f1e4c3db508189d21bea83fc167074d41f60be83be918f231c83dc939125541e6085812690f301a443c907792061fe283ac40b08890d4e01f825f03fe08aa1a4c3490e8a0d4a839c81902ef24a441c417582ee002c0ba50718222043c3ab506f86260eda801c781200541b629b853f0ead41ae01e815f010d41a60ff8228a0cf098412f82b8a0cb117422f84aaa0c71e7c14286a8a0c3059c237905ca0bf11fc354505585024152159c03b056612a405e505d80a2098c043505b85021b4c82cc4830d51415e22f84cf0a45415637782dea0a7014c2318086a0a33cfc37c8f38a09f0ab4180504d832206541a8504b833a06841a8504988da1c4433b48439252210a00dc0510035411e12f805103fe091a00dc2470036021a450c927114114362868086a08b1e6436487670f55409623680868b531e742d49024831b1bd42734189831206340175043927221f2290c1c506f9146e28d807f0a41410609e81e2a00b40142c3503f887e00ba81ec13d0aad40de3ce9036a077171c81cc7990da20f4c3ed87aea06b05fc3cc9034a06f05fc81ac5b9206714b42c0461d8c021872818c3b907761d1434b87b0a05f209c48c880ea05b1e0c3ab502b85ce0a6a814c79d09061612448c94308021fbe3f78890a04f107c01745b78f3a14b42db9025891215fa811c79d0a5a16dc2448586a0431d8c35e87a2a0371e4c810487f8f26406c3f8892b203221fc3f5893b20431eec3de87250cf61e8a80cc3af0e56406280fc93b203b24bc43f501b8f2621f449b83af0e661eea80cc3b10d021e8a80bc285077540564058927116123f6346893b074324bc47e439f874202041cf50138eb61aec3d150118ebe0e3c3c5500f9116403649c8936a0171fb44a050098b0a1d541de50078b0a40162998535005d400e30186ef048a18fa800c77d0f9519c603d8081060119be33780850ce1) (ReplayFast.packedGroup 6 0x48a60fd8214a44f0aa4114521d86324872912c8191049488e4358328a4430a2c8ff521f84ae43a290ec3e324370a2c1df52198ede1eea90bc24506f948561c09213860a0d82908c285078e0eda907c6d10f5548361058610a4171bb43bf84430c6d482610987650c21481e3b487aa92331df43798918a40b0a0435440b181be02c2901c22506a148061e18313239947fe1e1906ea3fb0c4c8c9906ea3f70e243c551398ed644e28fcc77f0ead471e27f847f0dda471a8fbc76b0c3947d604c802ea3e7089430f51f18efe18e28f7c8dd0f1547b617390d6a3d71fdc40751e9810a02042b851e786120eba8f2c6410c3d478e0b183a4a3c301ec29251df8ef61f2a8cec3c72339477640c87f2a3b708943668624a3b30f143d85007830a401a8ebc4832385475636891d387a61ec28e8c8dd1101473e1898756a39b0a2c1de511da23a13e28e5c38f065140c61e59030a393120c2bf51c7888613728e2c40f0845470e36980bb0961470635e9086a37f19ec3db51bda2a6183a8ddc6410abe1e1a8dcd095210d46de3778636a36b080c11351b3a10e43fc1d741f783ee17da8d8cf391e6b3cd425e8e78a35f228c42a8418a35b105c44f8068a3571b243b387a891d323a448d44218d96108430e51a9922624ea8d3c37f0695430636490c0a34b1fac48e51a382ce15c28d0c2710ce5467e3ae86450f11467614283bca3370f0c1de519984da0e728cbc7f522bb214411a515184a21fda8a3c28b076d44fe18383aea27308941a5511184ba093c490510b8256433641187e8a1831d9c30e508d8d2a1ea2827c6f321c11f2637987c8a07b12242bf50198de24382805c6cf0f514016137867289bf1a7426f4939806644fa497c269074524a63ce9004924f1e4480c49218bf6402a48fc783207924663cd90c0922f1e7c8ae4911808e44e2486c5fb22a11f0e3cd87c2921709b48a349038f2e4442480c037221523fe369908c91f31e4c86648f581ea413a1d8c7970761183e2fc860e8c5717ec3154217806e085a10cc0370431085601b8214883300e420c44178072105a20dc039083502b601980ac815f00cc05740a9806602a2055c033015502c601980b0825b011c0964131808e04c2097c047025d04ae023812a823b00d408e40c1808a0302061c045018508de02482368473012411c4235809208d211dc0490475048601a8120823f00d408f411b806a046a219c04b086510d602584348863012c2184439809610e221bc04b086d1eee3c987ba8c5b17ec3164859925e2162470c92f11c11fee49c87fa91d324e44744871927221c23f2c9030fc9226e481889a908f240c423480592062012479c90311e9218e48188629023240c40848b7920622da453c903114d229648c88f29133246444c484f9232213a413c919104d206e48c881a91272464452486f912621ba42fc89310bd23de48688fe91c7243448548dd9242247a435c92110d5236e49088e29113222446e48d39112234a44fc889113d235644488f8918b222446248b9911222e2455c8891155225e46d88f690cb236c432485191b62142424c8db10911f8e49487e290ab24a444b4831925220c23efc9270fbd212e49388d48ffb249c425473b922e1cea3fdc9110e751a36480868c84ff215413f40698ffa01a23fac7fb00d11fce3fa80688fd31fcc03440178fd2005a3f2c7e5002d1f9e3f380168fc71f8c00b50d18f2643421d6c79707590ebe3cb83ae87671e5c1d950138f22404a3dfc7930f7d15f63ca857c8c2317e430846138bf2184a208c0530821132602984c8a2b31e6c8ac51578c06455a8bfc50122fd424e3629092a02f1e7c80b51098f3e4422887c281221d43863cd90e0a0f300f483c507580a641d284ec6f5213942be3cc90aea0671e74819506f8f3e41ba834c25f20d10ace07b82b2a09309c4824424780a2091a222c05308891f1e3cd87c68f8b1e6c3e247c98f361f223e5c79b0f9540063cd9000845300fc11445838f3a160a2c0c79d0b010efe3cf83be8b0f1e742c3457f8f3a15fa2c2c79d0b091eb63cc87ac8413181c10444138c0a104a31fc6030c7d02f601d80bc824f00f4093461f8c02187a311c6010c4518f6301863c8c77180c31d46398c0618e231bc6030c6d089e01f8226845f00fc117422b807e08aa116c03f045910960208424884701042114429808210a2213c041084d10ae020842a876f1e7c1db43bb8f3e0eea1dec79f077940863c890208c43180431046258c0218923d8c7990f611ebe3cc87ae8f571e643d547a98f321ea2651c791194545f601f917ca2cb1b1c8b250f58f3a43d23efc7df002d46563ab81172319464e3518291051e1d5c8c8c52f0a6200ba8c7cf2b1f96176c7e6518d8d461a8405290b2a3173cac7d683fb1f11402e36e862c915f1e4c37084c70f7e402c45744c9899210462088444a3131ae41098298a30f0c641f2855a99471e543c98ca2a30b014c2aa503d8b6240f28c1c48b019e02928c0c167073945fe373847f09c545f60378023045545a6027805106f9424e37385010e3d2216442889322d121f63c890928f471e443d147f18fe221f28bdc7610d6a421a8bcc64105ce1c6a42ec90d10b945de7a88ebf064a3eb28bac03d007e45ce6928d89064a371a8b8c6e70a0e1392807d00f07fd41ee4178170926f1b9c283871e8f47)) (q (ReplayFast.packedGroup 6 0x12473f804b1d32081c02c836d1d220dbc2a28e9f0c32118c1a346198ed6012473f804b1d32439c1a3436f80963a641b785451d3d0dbe83c8e67009239fc02c836d1d22081c0248e7f130a0c9473d83530c320d1e1b78ea280b3081c0258e990a8a3a7c9b980591d2e4dd43b58617129a3a8a02cc3471cce4dcc0258e990a8a3a7c2a68ea1040e012473f894700b226149bb923b0c120d4c73d832525be3a429bbc04f0ba2173c73c8e9d02ae03ec043905d04be3a441928e7a80b30024003805700b20c8c3b4811d145a2074410889b118a105c2c78564868f4dcc0258e990a8a3a7c10380491cfe41e41a383430ed639ec74893751d2e4ddc75190e784ca439a9bbc7850c1a29929bac40b084d4dce0258e990a8a3a7c2a68ea1009239fc21e846308be11748238ea31d3a3a5c73d85cf0c1a48ee004805700b2159420d8e19913623024a6c0491cfe4b7c748836f8f0a2892103c04b1d32151491d8e7902ae3a7c0248e7f00963a64027836f040e18d4751843d03763a549b991e31d220fd43c28e87129a3862103c0491cfe012c74c8d151a264dc40dd82071d2a091c9b9c26104c63a1c1fa8e9086df012473f804b1d323454689836f26e148ee0258e991a2a344c91d93718a9615443ab523b809239fc9b8836f26e648ec748537387f60fdc74382c71d294dc6130826326df3a1c1fd8e90a6db20e49b5c81902394da61318246a0f3055483c536783fe089a9b2c26104de18f29b1c62504d618729b0c6cb083e18929afc6d3057d4bf63ae92fca6bb013c02681e2a177063c494d0bb12514d6e24185829253063c49483bea1771d5485d49298d4e0a3c1488928a3df0f7447c838923de24f29acc77721454bde97b891aa6af056c2b85355805208aa9a9c81110694d4636183c5240d1c8e8dc87b68e431c8c3478720a69f1b142888718a1971bc42e290caa69b470485590b69e5b3c7479683f51e454d2e8d2878aa177161c24790baa693110c3bf8552a68f11d426250b1a162063c35383bea68b193c3c35343882a183a9a0d1011286428a99fc5a720654cf6475933b8fd6421a97fc6b9071e084c97f533987ba428a99bc6430dae42da99ac5a723914cce2e0813d0aa94cc6188878306ed4cbe3c388e90c554cb6851932b8d0a0eb2994c78911ba2422993c2ed05314c961c7916aa16f1acc85b53238cc61b8c38c53218dca438298fd22b2145244e1c78307122624743c4531d88d210aa98dc3050ff54c663e9900aa62f1b641ed9272a62b0e241ec9167262745541fe531186221d5a987c2ed07f94c3613b83aca617190417386fca6131b643b7864f25e6428a85ec4ff2179469e49f893d22a6237430887890416469a97ac2e725e94c1e3a5834aa5f34be449f5305844a1b3415c48e191c2241a981d25312794c0632792ff8c224bec3c452fd8c9e183a97dc8e1123946f68de8922a41b454c90652f991c61bf297bd00d0f6d4bd610582b8a3e71b348f951fd8f3e47f2979d0a90df54bc65628ac30b162b3a977c32504294bb623f86f5257d4bae218881591562052974c6ef05b912d625a8695095920fe073883f09ed4b9e18f828f07794b96224840902364af420b52e38c5208da970c0e7107607aa002c00501554b7e0ac826306da0e8a429c629046e10dc4558852a0bf109c21186cb20bd4b76411812a8c2b18542528424a5b71a5c35384b0a5b30d0409352d78ed6189296ac8ab10591396204841689bf137c27252d38dd61f2a432c7f510ca0bc2968c5db1ff944861288049006e07ec89082370ffa21043f48651042d4b3e9518840a59b105c44f8808a45f021491752cb81fa1492964c0f70a454b1e095801104694b160bf8580a587200c05552c18d1e1a7425852bf8da6481295ec89f10414aee44583fe9fff1be47ff5121806e192432191208fc3024c3f052b9889e1fda95bc6af256b1d8c843508f8f0604f4847855aa5671e0437782450c714ac634a86a705714abe36892ad8ed21ec21bdc4a109521aa21b9c37b0e960dca955c14d2553040409552a793e2167c50252a58dea138a951c7fd046d49660759258a543040408d529f840608aa94ec61904554a6e30d8678a533047400580a8a52f186c21352958206046a949c8252523206408d528f8aee49f2946c00b01554a2e08092898236205c4118910a50f1ff4420528586b607ec11c527f811649fa941d1291019489608e922502594a06205855ca4ff030c93d880ca4fb041c0b9812d104e20ca93dd129015549e60b9882f0ffd1ee680690430f7149de446888b203a40343dc52758ea61d1c1bc52738f2e49c447b8883127e1ee2938c72f0e6e49be851926da03e0eb2935c4890b76161a81fd191246e154c09c903ea4d30a148ce83c706260c7c15e82bf24cf099c115526584d208a2931c30507020c9a930c143248e041c92fc80f24bb209c09650098082402292dc61b0855496604c80bca4af11fc8e1525598ca162c62c525391ba1e22928c67b2145493e39983aca49b041c095524b81b6036478e524982be0cf41d352478126030a922c0e701ba39c2921c8270255490622b8e1ea47f057c1a8523d90921fd2330c7f5112e198291dc159074948e6644875f167148de8c88556a46b1dd486290b5121948ce3aa8556a463045c017522f81060e92916c775218a467c915c8dd1279) (q (ReplayFast.packedGroup 6 0x534637a84e0a99f186c11554cd8206053408d54cb8d8e1c72004c03911321fdc0048416a9931a7c35384e6a98f00040018172a98b0c9409054c3893a49faa49c0f72925409613790248c631244a2a44d18c62134422254c1894e5152a5fc315005d52f6078851ca24f055c8934e199c32105aa5dc77b22b1473e3cf91ce8f8b1bcc1f987c4a9730e3c8bd91a5233d52de18a8317090d418e8ce9063296b060ca59c181216552c617691c1295f42ac37f54ad8c0a180c3a887470aa64aae22f84448e5f036440780c48e5b491c08392aa85c7202c41180c3001604aa16dc2e30d3e0b6a346c72f0e5a1a32a55cbb120063322a54c28b077526163648984a94f484436887450f61529634b87b0a94724ec80e91e6895b12b425886cb26e95286631866318c9527e3ad8722a5270404949549d88a21024a4dc4bb08614a860a092a0a93343a42b4c8c10ad1525e894944ea92b1e141928b34a927129c05e54918fee203c060548f901e5002a46c49b2917022c06b80aaa91302142b8515da2ba20aaa43c6cb0c3d512e25d944aa90b172ca41c5770b4152060fd8234a8ff00e422890e8a4c3024c06c814324c249f42cc9448a8fb1184043547b8126508aa33c03301ce050c02394670fd14eb69d680aaa8f322ac034547788ca129c2115475892202aaa39d0e9107a07aaa38c5d903d551be08e92dd102d51b614082b8858305942b842b7856e1a5c160546b904a4e8aa34c0ff2745519e411812ca8cb4b5421a54638f0219d2955d02f0255226e20492ab1136106a079c16501e5159e2b392911179518630d86749c3338642b25015a02a13eaa2fc635048d4db69b681eaa8bb208c9d1545b88d2109a00cc021003211948935459914210d2a2bc08b01815156205845d0845514e253851ca8a3038c24c80aaa89f0234055544d829250faa25c44b086151260a1914502594aa61388086a527050494992a8a88f035c24c84c124fd511604580d70185510e360871aa883059c1d2543f8202500aa1ec497082d50ee2048430a0a709ac829543984e20e9a95cc04b257150de22584bb09ed4a668949298a86b1274055543380f601fc2b8543188d603ec28e542f881a1092a16c04b081246b2a15c2810ce10cc6198822aa52b09c433a4343824e0ccc1a18756a4b7129c92d409f82924a5204ec09d013e1aa2a14c61b0849509e26080c2a84b039c06e8e72a52f11a494b536784be4d9aa11c4bd0185508603e8085017a009c21147f9806a1fe2a0fc4090c5210ca079c03b01e6021aa0ec4cd09b21aa2a0dc46b0bd21492a0cd27d02e6017441a88050155505e37a84dca82b1d6c84347b987b609dc3dc50198b7e4062957c77707ba0e0488a90a2a2770f3c9574801a276200462a858f180544ee89d8800a8270b1416886a8a823040c972429f82060c9408e40ad852a02b214bc2970d020a7a208c4630c6a104294dc4692535503e2eb912f83d644bc2b2540d8286041c8a2812aa287053408d91430ac9502e12581fb0431502613882690c3d501e0a0928aa80b148c28e86c50965500e0f590730235409607e9024a803024c06053ff8ed21d9c1154d2987ee376a68ecd1d0c5234a29fec3f91b614fee6d883fb1b8d4fe605090b2a7ef036493053f5809e014493a53f381b2342a9f8c6f91aed4fbe68c814d1af14fb6166918ca7d7191c63753e98c02180c5138a110c8a28629f3c14125514f9652f90c514dd4f8e3a38753037e06e41be51d38da21d048e953d1859a341a612c167169311ac2b84b478c8630925a2c6010c062d145a48647168d4f369e68e0b08a2387a8afd3d122be364a9f0c7130cdd34b60a881491a594f7e1b68246a7bb00fc01d82bea7b7037c9ecc08d01514f5e300860724cd4f560b08570a7a703a406d8d0a96ab07041724b5196aa2d4291fc39f247e0e929e8c25704a236029e7c039006e36329e6c45908aa381288fc1fb223d4f2e91590c4a793037c0738ce6a533206494c53c7806a00e469353c5868232b29e1c6f910c94f069e08dbf049a369a9e0c25b04a236629dfc167277b11842b853bb905204b28d0c71523414ee60418085074d4c263569308a76f17bc3d453b598e6190c63d53b3981a30243228c06a763051c09691490ac92d563218b54a75f035c87453ad82ee07aa57dc38915f54dee300860304e219d404183a6995b1804303937a994f329c652864f1959329e3228647194d4eae8218866a753355c6a983251a2d4e9e2698444a74b18346b953a3828604b244dc89b10514e8602580471a8d4e7e3a387510c0618142ac8557099e11129cece2d1c4e1e146ea538da7364e346bc539b8bb2175c70d53998c02181c135822aa72f18043028426a72b40741d6539388ca10929c8c2fd04e21c6a9c7c35b1a6d4e362ea8d76a47700f491d538b8e8e1d4c1f68376a713364c69783251ba14e1e23280f7094e14929c2c64318fd0ebe49d901d075d4e0e6e883fb1b7d4e061a982dca6ff03dc28e537d8ffa1fa29bdc26904554de66b58d65064a34629bbcd7f1baa0fec6e0537385ee1c6a91dc10d013642ca8f9c6f320014556236871521cf03f4291507787a626163b387b08b8b1bc42e29000929b0f648b391550801251e36c876f214518663b591f280b3011c02c8e6a86df41dc2b243478d1e1a5c170420786a64d9c366861c80b3) (ReplayFast.packedGroup 6 0x82c30f5553aaa62d6c1c08bb0aabb0584093555b80a611040175559a0d20b74aa1c2e504ce550a99bc6ad0c864cdc4709208aaaf0914974555584de0c0290bc781242d32f63238cbcaaa70e3c1c48b02aaa3013c02681e0a6c7515430e846326c5553e07e8300aa9b014488d5363a6c619dc30e43bb82fa0eeaaa5c7710dae191c31688e90f115526359829aaa8f12d42588041217155161d2834eaa8703bc180554182fa54e2a9fc5b301a6077a813c21f204d54f63129363044d54ee0be921caa730c641f283bea1b31bd486c5187862643240c5818721660f9c8c390990f06090419f9191239d54de1ee9358a1930a2c86452fd8c9e1ab48a9885d11c64bf414d84990e054836327875d0d5a4be44a382e7127e483415c553584e2118c33c55338d8e1c7a983c73d260d54c6122878125660dd4320837f0f1154bea9783db07b22e42a97cbdf07ba2d82837c28b20dd032e06584dea09f16bc827552d817607c40d5552b8dd20bdc363871b057219041059522aa531ddc806904321461a1487d55278512090410443b1a2f624ac821900d0ec21ad48d983b10e661a1485155258ede1ddc5c655238d6a1d8430855218c9e47b2928c76f0eb6223444587eb201a4944843551f8d8e144405d88ff0962086c85c551d891e00baa8dc533091a15fa8f6c77323d9546601f8077007a01d41d28348aa2f05f4289c31323391436289850caa2b193ca89d303128d542e3ae8761190d4be636c86ad128e193c97c53ab84264c349d5867e8fe31ab4a8587f12619544636c82ed255d543e36186d1159554361c083d91f45542e1098277264d43f637792b3048a190487e5509a10e24ac82183db0eee43ec34291b8a9ef24ac34294f6aa0f0a0436386a8a66b14b499a52678da64d7c93382bcaa0b1adc35c8aaca6534ca437e5503a456251a8dcd1b9214544de28b9136a61b0c1c98653eb8c9e4faaa80c3830ee61e2281fc5c1207d23f63c988fca3e71abc8f94e1988a6386292dc46b24b5503e0a8940e8acf05342b3542d889250b21a1c15f068547be3b791eea8070524a014853889e214a97fc76525fd464e3cf9192a6831ddc9a05361879a4d82a61c0d7298552c635794b0a4c3041c9305449820e512244dc44d1135527e3b7949ea8cf041ca3354ff8b9a5132a7ec14303d549c63419270a97f0c24a5f53598db24d62a7dc1472499526e226949aa98b052ca625127809e449aa53c3d3294d0a7e0a5829ea8f70374a3d40ad81c202b2a11c0dd2845509e06e9426a83f1154a0f54f5828e04b29c8c6c7272153be0a4811aa4ff035c93f52e384a24b8a977c25525dd467e3b8919ea0ef1b2c83b52d38ef24b4aa30c26b28c1534e23194d2a99f09aca67461588da1852268c46309a14ab61e892aca53b09ac94e433184d20cc294dc26b253546061389180a85311a4a14545f84ca517aa18c5eb2861432e3bd90caa453092c91452fd8d5a4bf296cc15f25b14c8e3609322a44f099c913524b81ba492a922c0e9248944463ba911092431dd4490491182822442486c77512191f0e3bd87c291eb09b447a4059808a01629bac45d26e917161f885c4a9d7119c9cb51db8ed6476a264c45f099141d622e9074a0d300fc83454e98dea034c172534187be4d0484554bf84ee0f7c1d653258cc61f6a47ec5fb11fa431218bc317297d49a685c910703020ef28f9d1b926b10a1e355828718ce1ab435986af18c62b1483b8c6aa3db0e243c4467f8ebe4c92251d2bf09460aea143d4e9050e19fc8f94287a9d20a1c5e986ab18c61adc60280bb02fa49a233fd4e9050e2f4c1e382850f3e1aac5068a090c0219fc63686e50d5247b463586bb180a23fc883821d233a060485c51ed8f9a411233fd4e9050e2f4c1e3867f130a31aa33fc67b29d20a1c5e98285078e53ac634876f2146250c3f7838f0d7630148f683fc850f19fc5968307050e53bc2e18c6c8cff19fca744287a9d20a1c8f9cb2d0cff19fc89d8c6a8cff53a41e68a0d14121ad435d8c6326c23012143d1f30cfe44fc821888b110221ac18394e90d56283450494f518da31a41c7875f06520c9c10594fb18d61ad435d8c63180a0ff41ff80bb05ce03940a482bb0d4e0a1c14184b3083e00bc07f9402a9f70f4c3e687aea9eb0c1ca77467fa9ea53f459683070cfe53bc63654f387a61eba33fd4f529fa2cb4183816b29e63154a7d867ea9fb53a45068a09079a44ec9b08c6b0d6a318a33fd1f30d0219fc44083ac8cff19fc33e8c690ebe15e448a54fb8dca1db43e58c6907e21dcc5c251f387ae0f641ed8b8523e631b2a7cc1ef03da021aa7bd04307594d863b5822511fe4d841438283005e0c5c0918350a9eb301435d8c6b29d20f4c35b898518c553cea74935b180a1aec35b8c6b18c653c61e98984a40f0f3c90354ef87b649bc3b78c68a9db515431b54eb87ae0f741db8319170953a656286bd0d7231ac63194e90f9a31a4636876f130a0f441e58b2d17a60c1c1ed926ea9d32b1435c8c630d7a46ac635526f8cf61a0493754e78f0218fa969c5c325a553962378570a22709b488954e3884a009c05e54e188da1c541378678a90f108ca438426a9bf1b3c3d8546188d2518231ec77f0c79537602381470fed47de11391f70451536e128860d29b307ec10b54d78b821552a6ac431001e030aa69c6350889)))) (q (q (ReplayFast.packedGroup 6 0xf443d556958cc61c6a29ac6e90f3a1b1429a56938d8e0aeaa8ed51b2a3a15fa996d00d20864cb2b48c645124146ee90591bb269118be36e862ea77f155c9df855cad1f193c652568d8e821804834834a96872d0c58a568b85025682b44c0db280156a618d95a8ad0f1f6c3d7568581b207aa43fc3db10fd54ae140952aad071d9c30f4b43968613bc59056818f72215ab3fc6c30f9a1ea2b3ec20b064d59ee2dc9032acf30f9c7d856738d7e59caab3c6252acd1cde80e87370741403e80790c4acef1a9c2c25675807e00f41a856738dc211d493945bd8b7a5602b38c3c5077159be0be83e7202d53b637194ecacc7598c3d6566d832a0782b35c5fd0bfe56f2b34c24507da156a820c3ed2081599e331920aa9db198ca76861caccb034c16d56638fb61b0c3d8566186225722b2fc6e5200159760c790c8ac9f1e4cb27565ba4de5422850c6b32141596646e95308a6743d42998584acaf0fb4a9856558db21abc8dc565387a6495ab28c2130d72184a938c88124e1593e344873b122a4404938c93d26591a263449270ac9b19148cf88e91241592e36c949ea1b71ba486d56498b3e2f12b23c6bd2371461e8c3906eac8b11a49cb564382f2045aa83c6e92a0d59062338570ac7f1d0c2ae563d8aae155429784448dbf17ec23d86deac771f7448c47c78b861f1ab1bc6cf2c6d58e63bd87c4ac6f0f2c3d751598efa0fc48ac55cd879a495a9adc17f26b514d6241902921ea14ce29985352b9a1aa2b1ac6c50a0255ea92bc2f721a9418e280925684370f34189828520c623fc10d9268a0030fc42e19000ac6707643e081da924b24943f783fea8df04040a0946ea813502491f4adf95be19145715631844e0c6c1be562f87960ee2b16c38f2b2558ae1059629850223fa42fd4e508de217a98dc7732635589e188812507360d32902c6d123a64812b12c467085556f6ade812caafb0fcc9694625808200fc3125567aace55f21f5c3eb244106960f281a4ac47056c2ae4afb871e2beab10c77b2c3f170caeac6f32ba947ee3b991faac3b4ee48d15139862244e2b0dc15f024d58660c29200ac2f07c40d455a784ee0c1cad395baaaaf0fb4aab55398cc64aca613c645184d52ce05381aa863324c48e0418b8e8e0c641f29539031645a4a59561582b243bab09c6190e260adab08d4550c39583e1c491ed07fa1904173871cac1b1a843ab560b89fe17c2b04c3c30771581e1eb9146a1fb0fb487e5605879a54b2ab6c5b32ad944e61e691388e6f1a2439b83ac900f0e5c40380aaac071f7c3ff4fdd8df23f72b00d26307fa082c17382baabff215445955fd88b251ca8cdc31323354e5622c87f690f70fb49ca480790f6201a908c31907c64842ab6c4ff2ad957ee570864315d157e61f3953e8fc3037427b87e1116157de1fe840108b20974afac0e7029e51caaf9d0ff238157c623a88f6abdf12ec315487990f20e5aaf6c381065157ae10582e704e60ae2af4c05100a618faab8c6d72ae1579e1779448a6fb034c26f462d8dae191c3b8862ca61f16bcac050cfa382433c98743658d9a1882185c36106ca0c2c024937d046d57960c2933eabc7030caf0d13103d5577e41b81eaabbb050c41f53ad811a037c9d655db820604729b6c10302924db2839d07303d5576645a88990831575e32387710f1157561f987caaba71b6c37e55d1829e116441f55cf90a21f9aa93c31b2a4d57361468289005d572e24490d8ab930fb484c55c18d72454c42e95c10536105405384b4ab8f16c42af85f0ab8b4dd425a55c382d607c4add55c18d72183aadfd16723a247b2a8fc1792a3d479e1ec91e6ab7b1f9441455bb87da56aa0b4c39b024a04d40b455b9841619faadbc7432b6b05fcad9c5ab0b0156c6296875691f705fc99f46df8dbe23eaad7c1f10be10ade1e6876b23b6186411292032272502423482b7016e41aaad6c16b2b5716c49cac13d03b94cae1fe932b111a1a049ca553d805a107ca9e55a9863a00baad3c16b076556962af891ea6570ff4447888d11c6407499586fcab471b6cac855a18dea1224354559f87da0df2acec4270969566e1228374ab331e0412283788533193c14c5535a56654d480155978d9e4ab2acac0e72891239e041885f810219e214cc6b30c22239c46d885f12120a6434286fcab271acc10987338c9e4c04308873311c9564627786fa91c3238437d50d585024352989d3132619563e37791f0ab1b49640d3558b8c8247b2ab9c23106fe0dd29afc0bb2ae64d7aac4c6eb0ef218e28efc6f307e6477aac3c467084555ce1e681f5024a55ca9afc6d30d3e4b049af93dd04421432251c40f2afd1036140840d0da60a0430091db044a128a206c6010d9a476c206957eab0b0bb498a558385da1002ac0c6f307de4002249c4930dfd55f696b957d0c3d55fe8ed86192afb11a4211557b88fe12c2901c76b240555e61f39220a0b31b1482c55778efe455aabac0f501790afe0cb82beaae702ec0d750df8db6437aab8c6470df9409e3b59026a437193c66343e987d2486a980c6ad2601529e1f394a69f4f177c7d3556f90e2246aab6c47f21b1103620686a8aad71a3c34e84aaaad309b41d254a5a94a0ef2813c6cb0c3a409c30f5567843e00baab2c40d084541be1f3906eaac701a445c84f6aac3187c311845d08161b2c211555f8c82) (ReplayFast.packedGroup 6 0x154e36187d30f5d100e0f4913b03d21b4429384030eb21ec2201c403127a23748f6887507be0c243b9838906be0944118836123f6051c22d864106ce250c3f7893b203a21ac0848b2f233e583a084d13f07fa0ffcb278329021203943fc440383d2149c4c241e9a07a07a2195c40b084907a6184877307be24f443a893b203a2374293838922ce0d841af8129046207a41c4877306aa28ac5178acf0aa61d643ae8c75044a18649b091db0d9a1904abf94550f1a103c2af85590e96502498341e983d20cac59b41e9880624ec80e893d11ba21d41ef8773061207a41c4916706be2b3c11889370aa747b43208552926f28bc515875d0b125b9c63a455387121864ac78c75233e31f2195c93b203a24f446e887510d60f7c3b9830907061d7c986950106c20d7c3c5845b04a2051c2b288c3117a206495096d3065507a63d985c70fae100c2cd893d10ea0f7c3b9830906aa0e7c2a9838906c23f040e781c31e163c9c0f489368807317c20188fb18d52b9e0e18b5488071ecc2e387d71276407449e88dd07be0c24201875d206e0e248b3952123da2b9c64e8641192f1b1c374937288071ecc2e387d712861fbc49d901d127a237449f88e30a4e0f7c3b98355206e325c1c4916715ae5bbcb55861905ce0bdc3208403193a1e342ed86d90e015bbe1cf8fac8aa70d542a956ed8dce1382573c75d11ba21d43b9919f06be1e2457382312dc95bae27986fea0b71e7430186ef20b54d1e2769346a6871c74255864126855ba60b581aaadcf4d8460743678092011c1b3530b8c324c2c98255f18d7657c2b72c6412b1d5a2e301968aadc71a7425956e18ed21eb2b6fc5c126915b763af9500ab7b051cade520da41a2cbab6dc2312b1d4d163ae9344adb323749384bff89e613d45ff4b1189ea2c42b6bc59d21a15b063cc96c0adab1d7435b8610a40f1b449034937820e3ec47e081d71d224e8c40fd02f2801154e1cf83891f61149e49b8553103e149c81e83cd166d24de2a9903d0a4e2b3a2a9c937207a171c2938277297e4d0488086d50dba1b844a191050b3630e42a98c5e903f0f7c184877324e2237443a886b07061d7ca808329064e0d841af82512da6207c95056d383f65b522a9cc7d0886154ab68c45b0fed5b361c48360ac230a0437482f705b924de2938937207a31acb088c830db24d0413b83cd159d58462938773061240f45148a2d07be49c447688750dee1ba41c4952906c20d7c445823107fa0ffc173824d02860394b088acf05e22194140886105be213c0698c390dc24d0413d8237085e1934486561187be0e24a94888b07fa0b9c184877324e221d41af82310a4e40f43748277297e4d0488086e1128630e490c85070b2e436406994a18d4e0b7a81ec773207947768ee811c926f149c3b98937166e40f63ad965a926f1d7cb68452787a240f413b93410db224dc293875f07a22cca967c1fb259e086249bc3d1126e40f6293875f2da524de293875f07be0c243b9927111ba21d413b94bf2682440482186dd1286222c882838907fe0d7c11889370ba21e3432083d12c1d24de1ef83090ee649c443a85270eb21d741c4835f04624c54173827726821b8436e86d5207a5844a5086c30fa624dab08cc330cc630c281ec6c30e361c743e98c6318ca30bc28096108a4f0f7c184877324e2237443a886b207a0e0ca808329064e0d841af825103f65b34293891110565b564288849046e467c10b56cd87be0c243b9927110ea40f41c1835f04622374a80886b064e082c32086c32d065b341e98ac7233e55dc56456cd84ee084c9a086dd2aee31ba81ec77307be0c2493888dd10ea40f4b6683cf0a4e2b2c1c491ed06be575c32082312b1e2b22293c77307be0c24b27852724e2237413b94bf2682440436c86dd0dc2250c63c8c35220a47ec2cb855f26915b363b98b33071247b41af95d70c8208c4b07d58f166140f61e8903cab17166c62c8c2d2b16482a81ed6d5297e44044a191052086222c13b93410daa40f414986c307be0c243b9927111ba5b34595960f0a0e166c59656d587a25b4e1e98a8ea07b1dcc1ef83092c9e149c1e894bf2202250c8828597052640f4b6656d18ee60f7c184927111ba21d443583832a020ca43c583610202116c8a156cd963a5b3454756cf88861572b66c2770dc24d02b65c2772d951efe370859f0f7d42362c085830e864232b2dc30907be596ab65c6d926810aae34a869d0e350a8615082ab0d515b26086955cad8f1b8c31d51c78b5a471ab62c17b019a077a30fc6cb0ed6187420f861f043e409c8c88317024605e409c8116890b02d424284b0a4270e0c90955678d821dacab356c3a4de46e2b60c6f5240947e630191f8ad730084b5c56958dc65a52b5fc127010208aa8f9c6d923e55af64358326ad77556c31f56b980da049ab5bc26d20d5584636086632c21488e9118930ad6b15c42ac51f98a5a47e2b59c27726815846b08863aad631b0c3b394ec8aa71dfc2dc852d0aba154c31b96af82665392b4ac6c12d295ab6236851cad570a04982492985160eee1e583ba831f063c2dc8928ad53191c31553bf827a1e0c3a18745277d43963b790e4ad4f180c3378e2c90b7216c8c456a58b2e160ab51d37509554efe9df9098ad43165c3dd569f8d661ac4557569da1b25a6e35382e0ad33410c46f56978ed2)) (q (ReplayFast.packedGroup 6 0x471c63d56f58ed20f8cb2d96f507b6321c61b859f21a2425684a917aadeb596c3b48759190e320461b8bdb0db61634606960902fa2e34a92960507ba591c56656e78db21ef2b2dd65b191154d63b583ed2a6a4d7ab2dc73d2cb616d4aea55efabde1beab2dc7690e7a1f743e25085a10a1f2ab2cc7772cb50f8e3b58c730ed60f8cb7b50598dd241621f1d6e70ed65bd41f696f9158e0f8c35786bb18e2573460343e3adce1dac1f18bd507b61dbcb7a87590e8a5964a0a56f9adce1dac1f18bd507b61dbcb7a87590e8a1af48e09659a18e24c4b2c8c6e87c75bd43a283b907c60cfc84c56f58ed62e1c3b596f52def588463b56f5821255e45ea51bb8eb21d0c8dd56f38912161a10dc6d3043547fe1f391feadbf0f8c1dc833f26bd566e90596df2d5e100a9afc7450e7a566a10dd35f043541ee83d8816ade31b1486d56ef871249441ff4ab18d8a1b1c55856e78ed61da463a56e58dc2167c3db56e183e217d2981c76f26064392b6ecc711902191463c53b5a7d64ed2b69cc83190e193c63a48c7918e15f2b67c6470c863302892c6c722495af61c783fcad4f12f477952a988da4aa2b4ec38f0ebe1e22b46c48919695a2e1768526a05305fc814526b82fe49aab33c76f0f6d594e36187a8814704f43c185c10dea034c1f6904103c2594cb338241047a5a0c91b93330aae028c21d875505c2242c1bb568382ca021c230967d88d6137ab33c3ed0b82423c2ad94e9087e0a34ad4565381a61bd407d80f92d394ce63bb9338ac1f1c7439086c30fad447e125911eac17209c42792c6abe7119c020804d01de444a8ded19f0c8a46f2aafc75f10d62374931955f2db9572e1fc8fb0a3bb053408191dcaaef03d418054098d8a1c7438d85110fad4d0e23f85010955441e36290c90ea6441c86d525dad7a24c2815c6b908fe1404b1a86e72686029c81551798416190484f4861837e0b7a1b1c1010ff10d868bc875b28121bdc08483090ee60f641c4958b2b4255dc87d8873111a24741b0835f07fa47b4126845b06c60ffc0a180e505e22194430800324b955de3ad95a102122b44982957718ed5686af99166a60b0a0417b83cd260955de1c483d90eb60424184877322f624c443a88dd06be47b48cf82310c8255dc63f51798212568491c9178ab7f11dc47b55a1821245e43ae8c8b2b1f31dcab7c3d113095026ab79408ab171d6c8fd891d21f740743f590fb0d02421aab7c75b02120c243b98c8507b20e243579087126221d446e835f2bae47b411896e518fd502608491792ade322c0849239240e5022ab7c10924721f5489d9408a59f092c967553d8c025a9a9bec7532d191b7e3ca86dea1b71e7c86d532b8d9654f298ac79d2b4141663ce9058a3f31e748fc462f8eea18ba3e3c77b0f8d48163cc920483171a8c0c552098b76572a198c6b92411080e1018330a5eb012488551a78eba469a8bcc10926fa322c97a810906aa0e249958ad128124c54adf86e90d8645e2995c3d3240e5bba33cc07d0cf14bd608492f50fa631b408490350b123182980c6c325594bd608483d907121dcc1849409190a0f4c368828129e231dc327930125ea4caa472c6b92412084c47255018d8a1c6a9bec10918220424645959726fa594c08483890d9e2ce456883d92a024eac63b537d82120e243b9937caa1f1b1437480bb05ee0a0415d84b528c2532aa80c109061254029bed37d07a641dcb14820b190a4c0463b52fb8d72191490492fb233d540656895bf22ce1904440968310d659f459c54f382921fe2a04c10926fb3214ac28ad0881b1ba417b840ca11b05fc2d5908ca6e711ac28e53218da253ca983c23f2b1d489628084dca1bf13a4258503d87a25b82312c6c90c4901ee03d851c996b034c0c64cb18db613cc37d4997812649f23f3c8970fcd16be3e885ae86c71dcc0248047132e0e0c1b14ca98b5a582a64ec1410d052b5e0bf81da8b5f16bc990468382024892293c6b121bd100e3bf96ce8213100c1ef87730212428c36a90c5220a251c2938ad70d06154c647c59718f2288450e80d30efe110c905863f09be139c23682650486142424580870ade40fa341cad70d060f7c3b9810921461b8436a90c5220a251c1848389191e32a463296670efe110c9058c630c7e19043ae8231193a47b2654c7730b363164b33877f0886315c31f875d0462562c64ed56f06bd323e62d859b18cd2b5e1ef8109128e1dcc85186e108062b5c293855318692b5e3418109220a0f7c3b990a30dc21cee616859b185d1a0e81a8403a07a4c1c20183df0ee604248518683218a44144a387b306121e5c3eb8cb5071240f464e8ad715b632c46479167262a440417385752d2a1cec3ae8ca895af0f7c2cd8ad722ce410c2e692ba996b0f7c3b9810921461b8481e85b71871327665a859b1939100e201903d260f042488283df0ee6428c37090c5128e2d562cb8c7d190630e449bc50708864df2201d03d07be1dcc08490a30dc24314882894708061e36635859b18bd100e3ce8c7d190630e4363968a83d30bdca654109927640748b3840303d2149c4c281090eba2b1a084c10903d2149c3d88985127a24ec80e91670806237456395212a1d042649e887507be0c243b9838906be0d8449d901d22ce100c0f4836712861fbc46e886b0eb21da48f691fb151e116c12881470211) (q (ReplayFast.packedGroup 6 0x2f0a647c6e117d70f6c8dc4b55aa064d124f8c645265d1ed61ee93cb23d91e362ce8bc28ed71b643b78933126224ac47188dd201a1bf43c483f5128d1cee5e9810917091bee327959087631dac2cb86fb0e761e345068a0907620f5c1ed90bb17a50ec63c686fb067e1dbc39d876918d60a1c3b5859707c61d643a1961917a646e41d886e102d65bcc617478d8f1a1dac2ce873b0e8a59743da8bc107b632ba3dad1cd0e751e363b5859d0e761da43a1926b18711cee37d876b0ed21e34858893111ba1bec19f876b0b2e0f8c3ac87430e76166c2cf8c2f277e2fac5c2924f18c91cee37d833f0ed6165c1f187590e8631542ce873b277e2fac5c1924f18b11bee5aa833f0ed60f8c3ac89f1191e0f743da86b5212a13a428391870c9e1becb7d8906a30f2e2c50e8a210145425606986b52cb610b40298443212a191499e890ca12b28540518b88991f27c437a83e316aa1ad419f876b0b2e1dbc3ac9095021245ec1d89251218e46e4498816b0db2237464785072a7e46ec5c4509593e20cfc1f18745212a597490484e90a0e4c245ec509596aa4724abc967693e30f8c5aa86b5067e1dbc3ac95b713e232bca989579178127c63b583dd07b627c48c34caf87c61ad419f876f0eb204248bd90c7237224c437088dd195d2d5619f876b0ede1da43a28b5518721b842cf8c5f2cba2f7408483db171e428c1f6813d242e24f484a8c7c96ab1da45178a2b067e1dac3b783e30eb212dc0518b8f02120f741c48bdd2a2a0a2c1f38b5529d208c4b2651c98ed6165c3b48743239254d462f859f2ada30e2a9ac3e30d6a1dac2cb874323920cfc3b787592ada54d408483db230e45ec8dc90c712621b84ad98c32aa6b55b43b585970e864724a9a83e717a2167c5e055358ed6165c3a191c92ada27c48c383dd2a6a48845e0553587c61ad419f876f0eb254c637091b893e30fb44f851879706167c5ba49f18ed61d1439e916913e2167c502918717a127c65e089f1230d32be619957316e91dae19f8caf07c61dac37086b5293d1dae19f876b0ede54c4495900d07ba1eeaa98ccaf216345ec1f1476b867e32bc1f186b52c9632bc1f1917b067e42c43b7876b0eb21d14498892b11ba40343dd90f707ae54d4b518b752a6230cab51c6c508fe034c28096a329a154d65c5953518f15a460f881deab672374ab9c7590e8a595a657c33f0ede1da465787bb21ee0f6c1ee8c7d17ba5b7c5c74cafa16255cc19f87b307c61da44a187ef195e19043228c7d0dc6502417392b3171e566e1ee838907f932be49e88dd127e23bc19f876f0ed21d648f68789171e0dfc19f83e30ed21d1439e8caeaae70cfc1f1876b0ed21d643a2873d2da6320c8729303127e0dfc1c488ef171e32be1f68caf06e92f365e6810916fd47363a1926aa16342c4ab991cd0ed258245c750b1867e55cc8e6876f0ed21d643a28b8f17ba0f6c3dd893d11ba0fb4858953118f955ce19f83e30e8656cc62195732b3556ce8e696912b6616345b655b3ac1256cab48d5b3239a58245c155b387c60cfcb3b8c438ede310a9afc3db2a5e27044e280a31781473619f8109239a56cc9af9677976e16345e8535fab660cfc1f1876f0ed21d641ee83890f765454400893d02fa0f0c8cd81f111ba144c0d586970d3e0a449af91ed017a55d432085190e3956ce19f91cd02121d14b2e87432b372edc2c795b517a5473619f81090ede0f8c3b487590e8a1cf45ee83dd07124864a8a893d1276320c43a88dd119247b48cf864118fa455c118835f0e7259740848bdd181e317c23b857d02d60f0c8e655738e8a59729afd35f1816163462d535f8ed2320a8a7d14f09f5493e32291eca16343dc84a893c830b0614b3b919aa12b2374476833f07c61d1439e96912ae6467a621d17b125640346214caf84620914b488c7c98870f6c3dd458187ba23e219fd6f507c60cfca96917b1256410c806957917b616042cd89368b035bd41f1917b125655e45ed900d0e861604935833f2a5a171c3a185c12b360f6c523d0c519351606b7a83e3067e54b48bd892b201a160461f859d148e43422c0c74302fe16e42c04beb8b82566a49bc3db1f850cfe1f196f5212a0cfc5ed89372c122e3249bcbeb249e1d0c3bb83dd11f21efc8628597126e310cacd8cae926f42c461b893718f52fae5f5833f2af22f925f5c33f2c3256dc5f5524fac420cfcabc8bf8867f5884ad98c892dea0f8c1ed917b125640348218fc30b2e0cfa7e1c7bd0f761a14927433fadea0f8c35a87592a122e34b7a83e307b60ec435a8759218e0fb462e8c7b0aee4d7c19f8fc2aa7f0fb4a9f80d321b2079435384012d5f0b9c17055b398d25bd41f187432a5a0f6c1d8816b2b6554b6b108c888807100cb57920aaa3f02ec288952d25b6547a403c0df03ce201ab2dc5b309bd471e2cf90d0a163596c64086d92162471c5ed96ff2a4a1dd4b6f8c7aadff0f8c3b48c870d6a1d648dc51c7acb60f8c3b48c870d6a1d648e395091719471e858965b07c61da464386b50eb2431ca9a8c7aa163596c8e38c5d07ae42c41ed8bdaa1631d148584a47948e29241ed8be5230e0f745cc53bf87da4efab7ec74320515bee3f5917aa38f471cb7a96f98b1631a2b7ac769190d471e3b48c872cb6471c1eb83db24422f6a8e3d1c70b1a30328e3c7592cb65bd41f186b5218e) (ReplayFast.packedGroup 6 0x84c5784c9983123262465c6a10d22232a0c4c6070c0a0622068c60118ee322464293370faa474c65e80d106fe180c356875d21ea31fc36b8771265156ce348874103421ec29c2c6010c0619bc9c28c8481a31804301866f01a154d66ca8dd5064a34c2a55c6010c0601fc03e8672830b180c3028184a66f54f465ec603197943d61768ad081a31a4464280d1295654d43a087b10c02180c1e893368313062487a5591a70635f29c2c6031c5a32f69c286010c0632f2a9ac6010c061f547168d952a6a38343068cbd997a330aa9ad39708ca01fc0428e230602370637c8dc0a957474c3ea80d1027652ac9fa810b007a3754a9a95911bea35fc15683f71c0207440e3918cab2306c40dc918d055a37d2a9acdd526ee37040dd83f51c0152ae3a386a30ea61a441bb9275058e0ae40d182ba82771d4c3a0834f0c02180c7168d951baa34c41928b5281a31d1c3a986012b220d4c1bc813b0c0e1804ac8822d007e4fd485980b3007e4fd485986070c02564411691d306a608ac04293d706aa180c3029535231a1f5406884451c5a37546d48e1716a60e3c31494aaaa6b0284a9a55918c02181cac895b304ce08a48e987d51be9578e3a38753059a0b241ba55c182164632ad9c7530e8256441a686a30c021a4430395b304520af615e819d2b6156ce3a995910e8e097c1ba8379037656c69fd8d6eab23321430086032b2256941e68e2d1b820bb4afd55a58c02181c153959984ce08a29c5c6990d460fb49c581b905c14fc66be93f11ad10dc61b882e095d7084c575559187a21f52abec6a10c021a4430284652ae712c421453f982264fe2aa2c46f0ce554fe6e48db307f635c2a9ac6990d4608f416f5531a866548e235852296b711b48e64b5396b62d343228b52aa131a5c34f871aa3fb031cb3a91fca4a711ac89b8570a23311ac88c50b5a4a624c2317d0f7216a18baa81c6bd28294cde59c8c7f15a2321499b8c76a9ef17642eb8ff6a05b56a4816547d8e7a1d0c5f453cbaca6147a9dfce9d09863fba7f9cff91fe612f475053b18de211fc27350ed8dce014c026847f21d91de637096668dd71bac3bc95e889971b9c34a84cb0e31458e230846b09b91dae357875b0ed65052829c03f20a542163bb83dd22c52fa602780530ab927ee4fe89fb005d24b65f48597125a0f9c5f4d08517ea23ec5f4859d0b6e2f22842c3f30b2e14b43bd9084a6af022caf153458936130493f533d828e49f2997c3f91f894a961ad8238a4db014ca3e524f8da21ec247ec3db26191afe36e82770d7e23f2912c7632c8d485e23f92a49243431485a8920a3cb21ac93845878e56421a245c79d2c1a161a067c48b019e139a465c0b5096521f62fc86b5119645ea3dfc87d07651a3634687bea39b180c3008674a393031c1e89662a3771d84a84518784ee0f6c3d1c7a3230e1cac9365187a1461c943d1515787be4d624a0c7752dc9233617385268fdb1fb44a088cd220224da88bc46726ad0c7e1358228851f0c7c14783bea17758843eb5097883e12ca84ac29519a940ae3d391e50df932be04d802e8e731e74ad847318dee1f6a394c7390e621ca43c7c3db0ed349bcb6194f7210d1bee0ee80a103c1183e063803f007a0d3a21ec0c700ee00fc01e80752a890ade36682b687c711fc91243b1820e4ec209ac6d3212d031e39e81352baa031a19fc7390af904d62e180c78762031c60883e30ed2322c09a833f079a45ec49991532c56548a19fc3b115a21bec1d880c718220f8c3b48c8b026a0cfc3ac843d190a1e3c3078bdf22f624cc8a9885d06c22e4481583b118761da46458759067e04d43c79095195e318284ac3e307621da4645917b12561ad43a286df2cd231fa657c3b1018e5bf4608460f8eb20cfc1d881350ed2183c645478f84ee2f7c307c3c307722e448f691a5238110f61d8876919160cfc3ac860f04ee2f7c1e1922107ae10f2307c7590ed20f8c1d8813505da1bec0638c1119161ad48bd893322a62174471860f2a921bf43818415014e1b6c27484af08fe30ea37dc3b1018e30443628c8505da0ec43b48c8b018e30443628c8507c61bec5ef917b1266238c13b86b5026a1d6438184e92b811bee34b91fe887b0ee45c88389219d031e063891d0fd632ba063c43d07c60ec451b8a33026a0cfc3ac91ed195e2e4449991532daa082c37d87870f1e1dc41bf8c7f0e8a1cf4a9380c72b311bee1d886fb067e04d43ac91ed17221d0cad24caf87621da46459013067d1bee1d887692176322a21ec3b10ed2322c21e90ba8b531b6c37d443d87621da4645833f190a0f8c35a843d18761b6c37d89070fd6404a21ec3b10ed2322c3a185a90b1a31820c2c463088904d61f1843d067e0ec409a8185212a163465750958c8a31fa0c2c3e3067e19141d88c7f0c820ec419f874318c2061484a50bb8b1e31b231bc6a7095510f61d881352dfa10f4630858b18d910f621e8636a1033e4c3068f468c6f0f8c19f864f0762321221ed0810c821b8c28886c50e3a0ec4519873d0c82455c13086e32bd218dc21e9117216316c43a1873d0ade04cc2ab509597be0d849598b90a1030f8c19f8645076231fa09ac7690762322a063d2b30cd2400c23182450dc604d409d80872d760bec063828d05bd32be1d8957d18212d563b78b54921b19144864bc3a10243625bbcb770212))))) (q (q (q (ReplayFast.packedGroup 6 0xf43038605014204340174add8d321a8c16e860b1bfd24961918861077a0f541c086a30d3244d455b80b30d2237246e893990c160aec16f803b03a248c2430c3bd07a2474c55b860110c22ce45ae8ae10eca2ba46ad864114f61f4c3888aef15ba37348f685d912492ba68e9860115c2180c5748ab70c0e08b46c28aeb0c8619bc6e84d5ba3a62adc46f8dd096bb18048e98ab70c0e08b459c953f2c992a56a55955490c302ccaa9460b8c06181c1328246877b2adc6e38ddb077a1d048e98ab701661a6435187532aa60d2c9be86df10c256c21decab71b8e4fd430583bd22ea309a1decab7077a371c9fa8995184d0ef63a986a3077a371c9fa860f2969182eb0c860b1a862adc6e393f50c02071c0dd81d11ab656c46b78d0501260b1c06c8d9f0182203c4228a95169a2d7458793d70ec23624ad09228952b1d4c30086070e82183c1a5834d244e5702305d619156e371c05986a30ea6180434886030c0e1d041ad8d9f048e411c1329067069636246f88a95169a2d74587860b2b41586655b83811b8d4fd6027805127e9578e69d8d4d0c52351a9c7d38f1acd56660bd90b2aa7f0e04a5cc2131b094fd66a1835b1b3d347668e8d2ea76f1804302959708514e2e9c58e0ea6f74dec6ba5241a482116c22c8e1aa4834904712538b9c3e18a46d2537b9ace18a46be5377892210a29b4c071272d468622a845b1c0d43766c6940b1b414256301860726d12ade1bf8ab701661a44956839e9beb17a42b84ce9a96a4322664cbdf197f2e441b08c88996709b4aa74cab9c5a38343068d9496af4e946be4aeb997e2bac5ab4c278d461d4cb0c49d387b2274a610c6010c0611b48d0461386625a6498640d188ae13f2059c0b30d221d043d480d1016632ac61386131966308423794e501024732610c6131966034438880b30c021814a2d80d11956309c63686a10d224ab4255939b26f63084ad98cc919ce381424e8c1099931754af18ce8984330846bb4cb3816632cc64480b30c02180c63f87711be231dc97f83d1167132ce8e98ad09957184c05991d301a21b7c655871315a2364c659860118ee084c59c4cb387a237c2655ca7b016532662378a78984f1f4c34c86910e822d4c9db871e98431d1c3a985d50b9635e46bd846f239a09942a0837896a71a64348871b0e3e4ddc5a0c27116b529e613791cc91bf1804301965315c1184e059861301a21a443a088df2b6629ec3e987170f624ab40cd81a3150200ec3a887530c0e181487793b902b201b40b38117005e31b49cb80b5273629e46bb84971ae529ee34887410f51237e059861301a21a443a088df0e2e1ea246fc6010c0a237c53d842894f318043018a7894f71a8434884b091bf1a8430086910c0612bc46f8a79984e308246fc0b301a2190434886990e321f4c8e986130dbe18045a08a6d14de326465546df8c02181cacc46138c8202cc06886990d22180c38e871b0fa659346598df5212a180c66480b323a6594c35c8a7b14f2034435086010d221d043d892ad03120f2c5a98ca117f21d9410982770b12309c28084b318a2105436f88df0c254256b2686450c0602cc06886410d221a6438d87d3196637d48e9965314f629e435186010c0e1d043d883cb07a22f5c5a9822d2756084c1c783d71b06597416e83f9277208f4a7c8974996731a43228cb29beb1a4405987410d321904068871b2c9a1ec430191d32ca61f4c300860703420f445a9822d0426360c6b283fb0bae3614b0e8d909933162464c4b419636183424b8d8e9637338c24d8e0495b30ab40cd8ad8816702cc1bf8ab78c02180c6458c7718fe32248bd91a5233d25d666a8d69052a359215ec97712ea52d20c5cd551aae0fec6a840b3a71637d415e95b127ea2a0c06887530e822adc1a7818b0076066c0c4909501662d7454a8b410176163458d40b395060af49c58df52b621d4c3a080d127ea2adc1a7818b0336425401d86070c0a437491880b3026e00ba86ec6010c062b845748af115de1dc4a5c509585262b6690e83d483170af43a9874101a22a0c9fa938b1bea2adc1a795b10d461a4415d83d50316597484a8d6907ee0f94a9f418b92ea062a55bd5b10d421a8c348803d0346062415d96a315e2596c56c858d21ba2adab51d3770d421a44b2e90951b7e336c38884b11b72578e24d8c10a12b0fec84a8d64a4631d4435187530d22181c30282bb034602cc0cd92309beb2a0c06895e31be9599e23791ccabc7034417b82bd27ea1d4c3a0966707aa183c1a781990246068caf15667a7ea487451994b4a7170af4068938b05ee599cb3b8195243959de3a9874107aa067c1a7566781a24e2c5418df59be21c4c6fa565d9b5a361414a8cdcabf7095412c8d82857b2a0c06882bd27ae4e6434c86912cb90af606886010c0e57ec3a987412cce0d3454186a30c021a443038df1057a0c7ab33ca8301a21a6430086910c0e56941e6831f2cbb1c6c3eb93831afa1a64348871b0bde1c72b2dcadd0b162b62614d4b5077d2a0609e960c94f329e43228a80984f309c614565395de1914574564d8c0231dab25c465272d2a0e3008c770c0658aa53dca7b0c8a2a0ab15cc7f0c8a32228b7d16f22f55866a5a83bcac1b1d1c3a98377058e49d2af1d5e323194e969d28d64abf7099c17b8228a66f06740c8918c998b136c83a4cbd998a) (ReplayFast.packedGroup 6 0xa4c14a92651b190ef68ba83bd20ce35ca1dec3bd1a0e45d4671808b17ea0cec6d08d5b0092274c7029129006a05245ae8d8d2916092c3fb883b101e030c27681eaa2eb0ef4683833b1b42356c02489d3006a180430392271b1a092c6ef819b1aba024c0d08d7302925242674c6a10d220ab467443bd867636846ad916113a6447c6b981491b1a092c1668df9077a0d541ae8d4522df0564ab45161809a09b45fa91290c02181c01f8cad0452489c191829319c64a649ec81411aba4fe46a2511f9b8e419e6ef8ce317ea356c89481951aba2c6ca274d5b9c0a038c07390668677274c702833b01d203746da82c91a0d274e2238d5a86770cec84a836d1a8a05041ba8355006a43a441493e68677180430389d31052204419d8db50592341ca2b80c519c612dc25e92271c0636340c282571c150cee30082531b1a0cec1a94bf5904a2fd44e9c9d321292fd65fa8d45104a2442855c9111a89356e300860321552fd66ad8bf51b69446e40690dd81ae515a6adcd5b1bf21a6435182e703a20b7a855d2952799356e1eb86990d462fd416e4d298c02180c37b86f90cde382a5fac1592ad22fd46d04cbd81ce07aa5fac355109a2fd411a81fb1b1a32b419dc33b1bbd2fd612682511b6a32f470549d386da0d549f38d44872f012412887f286eb01240238da106da3512052c397014a053c0a28d731a8a013c08581b913a502961ba80a517ea093c02486010c0e0ef436f92270526338c01987f30fd244a43fe8235001a02a21dec0491b1a4f3c0fd9196814b2fd41cb803d049e012435086a30c02181c1ad83571a8a37e4027810b216634a40e881c7014a35cc6838d5d244e053c1de9401279e47aa5fac24f0c02180c2238e0d215635141ad8bf5215635140328061088e382c9e691a1089e03f438b85e91c06148c25b84d31a0e0314b05880e877b03649e843979ab635cc1bf8877072e0d6c6a28d271b1a0c940fd814b278e093c02483750712383485587e9223e1ff41498237077a382c3148e030a8a15347038e090ba25262855c6010c06111c83e8bf51c1541f68d0844f1c0315147014d5b86fe21dc694839690ef1d4c3a095a5069a4f5a1cbcd2702964f1c1278231009236340fd8325046a21343fe884310ee43741cb8375197a1fa432a8e0a997b180430193e11c190dd61278d5b1b1a07ec83e8db5197a0dd46b987fd1a5208d21baccbd1ae60dd468380d71c0134a61ad83571a8a06ec6fc4375997a35cc420837510ee356c6c6805d049e0b346fc8357072e377c192819f1a4d0dd66ad8d8d04620e3c1c490dd1a5248a46a282eb1b6a0dd46b98cbd87ee03649e88df886eb0dfc3a387530372341c06e8e05197a06ec1ba4d5b9ab636d483ec0e501c2419e6b98e0199c6371e0d08dde9ab756946ef4d2986fe08c4094927507120e3c6c690dd24520a4c1758db5197a38140718ce31a5203746834d298d421a44674c4ab24b132f6300860329c2382c322864f1c1a1c5c5d34bf584de1c4c3394b5d8dbe0a4c0544b5ba12a2ba46e58b0f87f636d255bc04f23192a56127835b0469224644890c486e31a6435183710c152a0e06c80e519fd29e66948dc693a700f499b49958db21b7457148df84ca2d6a1dbc6450c86320215ecd3d0216347a09dc6990d465532059c13b07ae1a64351954d0276237c4ca89d307ae0af455b80b30d321a8c30183d9161e0e046e383b714f20b741708dad208e0fe491881b91ad5265609d83d70d461d4c83e42bd857a04ec1eb80b30d321a8c3018995208e0b7436f82f70faa4e1253cc60117e60af45fd87610d6a180c5eb82e705ee2fd432186d714db1bf48559088932b2adc3a98741069e183c09d83d701661a643518a6d00a22ba44ca82e094db2adc3a98741069e183c09d83d70d321a8c172804d132b048c492c0cd21650ede555860117e62adc303822d29722c3a15ed1d3124a0edc1e88925156e1d4c15e899515ba2c3a15ec60723a61804116892514f21a8c3a9813b07ae0efc46f8ab714da54fc15e4a6d8c0229b456e4a7991be2adc3008bf32a7e2aaa1dbc8df02760f5c55b86a30ea6180430383b717e62aac53c822d2a7e2c3a53cc6990d461d4c3a0937d06961b7c16e4a6f9ba20d5c6d3492582760f6446fc0b31721218669083fb1a3d04ee059813b17210ef63898a9482770ef4430813b124a237c9c282f72b4a2adc3a9874107aa0d3c0cc81a30246183c3008e0114de4fb209dc8df124a0ef4ad28ab714f204ec01e8adc94f3249453c807915b9237e49283bd05ce21845418b5d07fa22343f587d5156e56946c286010e260bdc6e888df07862ce48108cbc96bb0ef4541838116b92ba6301860704c2091a56ecae900a22b72575d38f1ad52b7634c86a307ce446c5744a83924a0b9c430860115062ce46458add18ed2a0e43087d5077a2494ad28ab70ea61d041a7860f10c2180438982f714de048c0cc81a3231a2a0c8b04a6f94de2a1c4ea89770ec2568256ec38122dd249643083bd156e02cc34c87510d461d4c3038605226a24944ca8a8315ba2bac67482df039603340e8802f022e048c59c4ce981662adc30190470c165644b3b81bb24612d761e18b3895d724943518699226a1d4c55b899515d31d4c67449958c1e2652492c92506462adc059955315063742492c0b30c822b741f3892495c3)) (q (ReplayFast.packedGroup 6 0x182c2594ae1814a349c27685411a8a2cec1de8d73195e356c5fa8ae0877b1a843488741077934a601e86912166049c46592ad100132be27685411a8a2cec0528d2702c21a843488741195e1ec46944d5b8d2213b42a08d450e820d5465787b11676029469381610d4234a64008b49095532be0528d27033e06640d18d731aba338c0a180df020e0234095940d24fa20942c4927a994f495463e4bf58d224ab4b0e4b5b950231a21dec19d033e0ef259dc0a51a4e00f40c4413b89da0294693803d021a05ec0e7813b21650ef625983bc963701348fa4ae19b960d6c5ad8da095b31c5c9654a818c02180c65349d3821642ca2bfc7110cdd13b670484ed1aba15dc35087510afe029469386010d22181c3a089d323a64ab43d8822d033e36346b985cd1501274e350869113a612cc3a8857f10012a066468b3b04262b4a4e9c0a51a4e182e0d18dde89db029469384ed032e338a276c0a51a4e1a843a8857f0d221d0405384b303320ef63d8880086771734a7e422b809a2b8210ac16116910296052833b1b96046412c82551b6a21dc6c640a584560cec6e5814b014a351408083bd19c613b408e8d5b042913b619d8dcb0c02181c19183251b1a377c158822c877b02946a28101008e08ac702833b1b96052c08c80350c02181c0718215023a0c8c1928d8d10ee4e641168db51c164f344e942158202011c19d8dcb029600d440b881d104643a49e6812b06aa0d6c3058da0814b08ac702833b1b96052c01a804f077a13b440e80a5042a341c02287f322522a046c68325053e04746ae80ff15b22c3e3038605007632ba540c22b1c0a029401a83bd0676372c0a582151a0e01143f9912909da207402786070c0a00fc5408323023a03fc081802f1aba026c56ccce31636522a540c33b023221dc6da80451b96052c01a86010c0e4e641168e0b13a70a4c9e142158456381405284ed103a0ef4027833b1b96052c01a86010c0e274c6da82151b1a00fc9fc8d5d020604741918353273208b46ef8da11c160a4c158839719c644a41ba421589da20744e98db50456381405283bd009e0cec6e5814b006a0c9414f811d1aba001c00893f90fe600ec4218ce3052a08524e9c33b1b96046443b8d8d053e07146ae40a58676372c07480dd1b6a341c05289d289db08ac6ad84ec93a70b246d044ed845638141de833b1b96052c01a86990d2243a40258049008a380c6d08d0709da11842318e071c160b243c28db50e3a1be464044ed806a08ac70283bd0676372c0a590e9008a341c0258e03000e180c30284450a8a136c7038e090b9e450a1dec45708963804703422b8676372c0a581190ea61d041de8d5d020608ac191834f023a21dc40b8db5101613b4b448d0689db0cec08c87530e8208ac1a788771b6a372c1fd83f51ae606fc6fc422b8676372c2768d73161e13b46b9833b1b96274c1158d0693a70fdc1668df8845713b46b983bd1aba040c19d8dcb029608ac08e8817101619ce06c940089db0cec6e584ed014a36845408ae889db13b46c683bd1aba040c19d8dcb029608ac08e881d100a36d46e38ce3052a0dd2276c3bd1aba040c19d8dcb029608ac08e881d100a0464300860710ee08b46da829306ea338c1588dde86eb023407080a884570ef46ae833b1b960dd40a58119006a1d1c3a887530e9a180430186070c0a1d041928d8d1bbe00fc43b822b273245f41168353056236d40428e0b0526368467180e100924f6440187f7257241f470193a723290ef66ef8ad90676372c1fb83fb1bf236d416380a51b410dd630086030492097412c8e0b1b6a1c542368672867738344e984ed1b6a0ef46b980e502920dd419d80350c02180c8248e0b04b62fd46a2907d21d223046948e070bae319463186450ad534a619d8bf51a8a05645a44bf597ea32b640c92a096bb096c95c49d39c1a171c2768db5077a35cc072814906ea0cec01a8603209217a47058e0704b646841b743bd877a06546ef44ed877a13b4671819b1bbd13b619d8bf522522d744e98d07011613b405449d396ba274c1de8bf5103245846568d730292047408081c51a8932b63a9874102c641348774b5d877a037c06b8d730366341a4e9c3bd1bbe274c06f8ad9832a35ca4e9c32317ea44a44e980a9001643bc5fa8819027e046a4e9c33b09db0a4c4e943bd89da2b646b98bf5225235741de8ce302060cec40c86990d42047402e814d0282513c7038d450a821244a18854501a6139a276cbf5225235741de8ce309da2d746da44ed81c213b49ec4b5d95b235cc191816321dd2b666ae83bd19c60cec5fa912927b60a4c2768db513a709b407e83010e2e38321decd5d02060dd419d8bf51032371c6b98149023a0c8c6568d8d13a60ef412982571b6a308470549d38676180c302844700c22d04705907d089e42ac7018829088a204425b84d3248e341a1bac04906ea42546d043bd867635740818bf5103235cc0a4811d0646377c1de8db511ea1c5c1cf8a7b15b10ef66b981491aba00d407287f7101e2d7401a8d73029203943fb883b00760cec08c87510ea6181c302804d013200bc08b815903a638240f585c70ba22d24703433b806a0cec6d080491ab60ef46da824d223e35cc0a48e051a52274c3fb880f10ca0a4c2768ddf19c61a8434884ab033649646ae8b5da802341a276c6010c0e) (q (ReplayFast.packedGroup 6 0x180c5a28b2316a331943228c62968b31a4591c1d30be124969208e251ba2358470a8e1f1a5e364c9c4804b01ce00d412a91dc8e9b013405280410d22349c24290b301fe1d4c3a086070c024e5c04286a1238608a41a7957d24820db49cd8751022e066c8b989250e9a38948a18d2e924b0db434c86910e3a0b3453c456b814a0db49cd81e50d321a8430086910c0a08ac21484b12386068c59190790ad629e4166871d03ae17c45ad456b9ac2387caca8d4c86db02942b5836d272e24940ce957c96471d4c30086070e820d2c9cb808504512496020939716a255f23a6c603168a24941db864f169d0db62b5836d0e9a02924bac139216524e61ac92928e9b24e49b480410e8e1d443a9874d0e82341c68281a1232a04e48c64939ac962c8a2b5c36d014a18043028cf928b6592c6be8dc11aca095c01b804d0082180c3038d7708b215aca758d79127235a49f88dc701d22ea442294dd1a6e042c859809912ea331413193de998b359c914832320f12ea607488b529d635e430086050baa4ddc27e49398ad653ac6bc8d771afa013402086030c0e18141648d671272038c66a8099005e17540858d371aa235acb06878506b631a45d485f1198a4dea6a8c56b009a181430380411aee24e40718cd5013200bc08594eb01de1d1c3a8826d20d611742ac49399b8235941648d670ad653ac6bc822b1afa35dc22c8257006e013402086070c0a24e466a8099005e03fc0858d37028e356a49ccd67009235446be8d7708b2359412b80370c02181404689390fe644a4a3a8428927353ac6bc8153028e35ac69b9079067a35ba2b5cd7d1aee116468c856b19aa038c49c8d71029605346b595f31af135c66e08d650592359c0248d7d04ae00dc02086010c0a1fcc8948d711aa24ddca274d718592359c02686070c0a02849fc802f1a6e03fc6add2f506ba0b346b849399aee15ac66a80e31a3235f422c8dc11aca095c01b804d00821a64351869127e21c744ba82bb12d6356c9fc8d370282180430293771271356e4b58cd51a3235449ec88031ab61fda2b5cd190ad6356e0a68dca8ad7013430286070082026401780ff1a3235dc6be8dc11aca18042b580e91ad20b246b381fb1bbe37e408e88170ffa4b8c6ad4df9864658549bc4ddf8ea21d4c69481168ad7181430084291afa37046b28257006e35dc22c8ddf21d223043fb88b5092253ac22c86010c0635e42ea84fd27d615aa6efc6010096356a6e5d4eb1af1371e6b58d7d0f0a371a6e0cd7d1b8235ac12e964b1aee116430086070c0a53ac6bc81530f0a371c91386df19aa0a4c214937501c612446ba804b1271371e34c869127e21c746404dc1ac9618043038269045236d635091c31a4d3686138906a9b1f0d149cc4b518c0e1814026809916a130ce269907496a300bc3a88753037206cc08b49258c062d445a2460b8e8e1d440e081b90ab90db6052836d186602949cb84650c0612dc83a860b124a18143008071085202fc0528b2300821d1c3a887530e9a1d0468381bd232a045c05a90b29ae7387c25e8e149abf0f7c0594c338c0612dc83a8d75097a357a1b6c0a50c020db46198d5ba6ea35d2619c0a52c9630ca683c1792b3130ce0528b3b1ab606846f1436d814a341c6af964b06da2c8e0ce8d5a86db5914b258e1f089e10b434c80bf0d4634ac6198b231ae60b94574835506da4a4c6a44d73817e1a6435182e0964737f4350842d0d3202fc2708dcd16460fd46dc4b239b9a34ac70f87530c02180c3a088771b1e0d3c1928b25164619145934c339a561a8434c80bf09c235cc163938b0c0630ca6b9ce1f008a02fc6dc93d304b60d8c0dd8d4886c705041b1481390a2204a6a2c6010c0635126afd64b1aed351638a90049a0f1a84274844b01ba011405286911a0e35146ad8193033a345c693848523864e5c6aec0410c02181c3028071010a11a4233802f045235846af80ff1aa6053412b87f89ab71a8430086910c0a55ca6a2cd511a52037427486a10c021a4430284b119aa1094045849b0156119c4048d791172175427b4b0f82f22c3a694c19b1add341e350842d0d3202fc27484e10ea205ac2c28d071a52162c6164d299a0e17542e586a1085a1a6405f84e909c21a4469384b11872024c34887410f6256cc0d18d791af63464a11880f10364a842a08d369a4f180430284289a0f180430293770896037427b88b1101651ea671c6b50ec2431a5face2d1b82388a59dc60126e92ade81789108bcf179c71149259c3a12f47094113809e044c587460b8982130c707413ba50602a2052c0a51a4e182c5fa8b3b1ae60294693803d19c6037c09d8d4502162adc0528d27167635cc67180df02763514085803d009a249209dcbf51aba2cec6b9813b0b8e51225fac0a51a4e06646ef4b3b83e204ee0528d271676042c0aa813b129600f40c48d28967704ec4a587470d421d4434887411a8a156459d8bf50f6220042559065273d2fd609d8e07014a349c4a58b3b077a35cc2eb8199034635746718ae181be51224a5c7470ea213b602780530ab104ee27686030a7a150470193a11a8a2b8402680511a0e36845fa8d73028603646ad8e0b089e18a4128894b0fd204ec4118d5d1b1b041c0964d5b95c232be037807123992fd60528d270d421d440c8858507792b860528d2716761a843488ae11002) (ReplayFast.packedGroup 6 0x33649e48c2119da245c6728629009a02943a386990d461d4c3008603034a569466b860d00aa296c16690b319c20efc5eb81d3026e1f2c6af8ba280ab05bc06f82bd01b233341648cd919ae07ec05293c9184233b46678103122e3394314840900aa018401c8089002e22ac21a416f81ce05bc15e80a514f210546748de682df181c15e8601244e03640528c2102de344467d860d12ea2c3c1f7805115d20b1c1aa813d1a1a34240f280a519ea226c679923b03b10fbe06c816f161e25d468480a5057a308468886070c02489c67d860d19fa18a463c826d0c0e180491386990d461d4c3a08d130e2e23d4659923f23a60b941f787d498f3343468886010c0634043c28cb8961f03640b789751a12029415e8c211a22181c300922719f6183401d80d50c0611ac5878cf514de33f43148a5f22265834680835b17452c3e23580a501b205bc4ba8d0908120af46108d110c0e18049138cfb0c1a00ec03080d5009e056c88980871a02098467e8629150622a421a4a8383f6018402f88511092225c11c940b0706197a537c05115d2444cb06436d80ba01841b64975814a0af461080d902de34443038601244e33ec3068c43099e343c02986010b6e25d40898cf70aee315a4bac1e5161e076a48bc4d3188505be0b7804d007602640bc90b282df013401d809921660af41648c210c0e180491380550ea62a0c069891714de310c4ba80ff014a1a843a886031a6a34e469d8d472bc607ec20492e317ae16140b7884c9887180c30292aa92eb0264026803b12e929be15e8099059a2a0c026803b216603fc1648c210c0e1804913805d00be35346d38d931bfe15ac6978e2d0e2e310c08e8817103a1ff44239481245229bc1498cb29887181c3009227271223d46f8416f814a00e4300860303f618343f1816f192530862368d4486db0db40964a838132013401d90b30ea21d4c094811728d20af416681a3009a0b243038601244e017c41588511506367c3038601244e00ec02f80d506ba0d6c6c58dc903f609b4610815f046e021c6ff845f0c5237ea541c8511b3e52046c4448ba2ba04aa1b6c829114e10c215ec0e515060db415e8129009a00ec04c90b30ea21d4c2458db30396045c0d18db089174ff424581a31a3d122e09487510ea60464b2142bd809a00ec04c90b30e8e1d443a98741057a34f408981d31aaa122c6de809f102e20bc2bb8175026e07445c183d91b6515fe30086030afd2ea6081940296b7112c8744123889e43a2052c0a529d6048a5acc6010c0e4f04913915e967740bc9f34a819c4a095c6c849d3a92e1fca492c1030ff11d3613890088b6b335c9e28cdc8ad7013c4e94123814a1804302945b024510a61258d9882470294b25812286db039406f8cda82470db4052939b24823414662812314f216d43a68d0d19f62cec0a8803704ae01a445c8d0b1a0a36d43008605272e01fc22e8429092213f427b86f7060215aa3a6c36d014a010430086910c0e18143a681511a5a050c6a5810b009e00bc24284288e9b16d41b680a51a0a33140918a7924824e6c0208b5b0e9a457c12b80511a0e354a3a6c0a51a0a33143a6804506da4e6ca39474d806e1d345d481971aa516d61b6812314f202949cd8d111c4a05440f5883710164e5c062845d1ae515ae37c8cff097a36da1a8c04b0092368a091c92506da4e6c634836d03ca17c409185b50165048e49281230c0631ea091c36d03ca17c42cb89250c0243dc49d87eb024645ec639412386da07942f885970ad6029487b893f1886454c682804d272e020c63c89250082331435087510ea61a4430386050e822a0468b84b1090a00bc5ac812306a2066c0e9811696b32bb4a85965116b1345e69380a4988736d40524a81814a34149cb808318f21804660492586da15ac0528925272e020c1bf8d05198a4e6c0f286a10c02181421491c3150217c42cb8c4298f34edc1d34c4386fe2a0430280a50c0210a41b686990d22180c3a08d17142e284c5648c6f1a364fac63c871d26321f4463e82cd074e02cc9108c4317ad346e9208e251c3e364c0a880e725c2083c3fb4d178c0a0294300842906fe49041b686031a2e2b1c68d8c7127d6389470f8d5182a24b84692c8bf0ac9346e68d86010e824c643e88c7501661b74a4f4d1b8c021d0435986bd18e24c6463a4d178eba46f435c86b50d5a2b3c3e98aca95031804301828718ca318c3ae91bc924b4e6c0f286990d2217dc6348719150238b22b5c0a51a0a33142b589249a0b02149cb4cc58d42180430386050452470c214492586da29e46629241273602944928d111a0233ec12e803728e62cee0258b3b1a1124961b68925198b0544591c14f1b9d2496492836d14f249049cd80a50d421804348860516b62c8c0cb9572975300dc0198cd696b72d141b64b23808a35846ab8d5304ba00dca39492586da29e4920939b014a1a8430086910c0e349c69684b1238612149cb8071010a08a45918045168a2d6c4928d5d1a2d24963a68691014a349c2428041216603fc35084b106da29e40cd892526d634925add17303364ea25a2d5e128012c8e3a98741069e34446868d0119e6525467d4a7981ce4fca492c7f322be29e416393fa8e9b00d401b8d1a8ad70db405280410d421804303804d16764e5c042856b1a4e470c114874d27f224940f2939b0c02)))) (q (q (ReplayFast.packedGroup 6 0x27c40848aeb141d00ee51589f107462794511803b14f20e8c4f28a2300ee01d401d8323074e084c01f803d071e3d2201ec3cb138100ee01d89e92b2e264201dc60f0e9200ec878897c807727c43b7807500e600f401d807700f204241ed8979003a1eec49d901d120605ac0d6460f8eba27c43b7807500e601dc03c8b0f12fe0f144db810907b6267400e83110f76183c49e837f11ba1e248cf889a961f2c3cacb83cb12f92c3e4f8810915d72bac4d049e58c4a283a44dc641256627921d1ca2b113618944f88075007600fc02080772a4a288c50789a10eba04244e0843d13060e8c1c183dd2a2a28748b2895d0426391c24e8f4a9137226c51149178eba27c43b7891695d71d744f8876f00ee01d40398079003a1b7c1ed87bb127a237448bc789233e190448b489b8c4a283c4f887cb2c5e226c4ae89c1130629e61ed93aa92df1f2c4b74a6f86ee0b1c1bc4a4f808e442a21ec3130879281650284b294671264a4547498e92546250ac389071e25e2504c6d30575281623f852293e3588451949a9877e20a24bac0d3299253a248bd2b314291b7e1bf838f13060c4430743c987921b7a09dc08b01ae04eca2b45b58eba27c200ec5972b0216d40438a33003a034c1f685b5010e165c09e904103c205fc0f88a050b36282200ec5b5010e25d495385970b6a021c00e83ed027a245c84184450c064acc47a943892eb16d404385972b0228ca48bc78306ee0dcc3aa824510b711142ae433190b60cc247ac783018e0c4439c46258ece189244dc3d10e912216442930c8f970f4c36f4749818e0c44b3a46df85021b449ee468380a2013c3aa874906f9182e028804d0d4e1a7417245b580a6014402785970f0615743aa959e8ad7021404184190c124d5409343ef81e20fba195c45d0655061e0c3832121910fbe22f84d30a3d0efe0198045275d06969838c3282df01540b781a51a6e06846a1436d82122c1a15ec4cf188506960b78055034a06740d18d6e834b05bc1f782bd02de015405284150ea21d4c3008607022e06941b68cf901ba036c6bb8d6908d6489c6108b5701aa05bc01d8a6f00aa34643008a112526444c575436d8ea21d4c08b82bd02de00ec02e80d50d420684ad9858506da036c2b585eb08d60efc6108a6f014a10543018ca71002124446590b300a6347402980a502024b946f143bf9aaa347c083928886db0694a038cf2857b05bc1df83ef06da56cc15e856b8ea21a842c280a5082a1a4425581f110010db602a8cf901ba0db21f7c055032634a21dfc16f00aa1d443a981a5022e064c6ef436d857a35da0d2c03b0c0e181458d416f82de069415ec7470ea20db42ac41a582de069406b80e300aa35dc68587470ea207042ab416f8d4205bc15e83bf0a7a43621dfc2bd034a035c071816f1a1601546bb86990d42070426e42bd82de069407180e11b72035c68582c900aa35dc3a38753057a0214237846127160efc0df837d28810efe0d280e301c236e406b8d0b059236946a486031b9a58341ad8b88857b0b243018605088a1d1c34c87510d462b9c2ae416f834a038406b83bf057a33fc48b816e857b069406b80d5057a0efc1f789171842344423580530c061814222853d1a1e33d42da960d1a022ba467e835b0ad601746838cf70bcf0234947456b814a180401f856b134d16d60b2805d01aa029434c860104da444c835803f19e616dc67d86830c1a0c8c5278a3f073a166c80080b287df11ac2da860b04da0fbc0288ae9059241ac1aa8cf5252633ca1f7cc2107de179a305c5b518425834574860b0bcf3444684862919f916d6610846b0b6a179c305960d014a18043018cf51a2233f4680835b13562e8c4d4860d1c5e099c67d45b5814a180430182c914de344401f85b48bcf11ac36f87170bcd1b7e34c86a10d46148c5738cb48bcf0fbc68945b594b615ae3068cfa87df09b49f191e2877f11ac15e81a501c2035c02a80d519f235a41df84d70a461c5c6bf43bf922e1d1c3a8855c857b069406b80e300aa0af41df87470ea217ac2ee8cf9122e15721dfcd770bda388a15ec1a501c601543a387510ab2155c2d68c430bce35da0d2c1a519ca015466a82bd0a7a070466680dd19ce0db622f939e857b069467280d50e8e1a6435087510c0618142ab8461088a034c66684e301b6336c05284150d421a4467787170966506a0d2c7470ea210b4856805519aa33ac0d281c11999069667581a5199e02942048cd100aa335403084150d421a4406e80db19ce336c2f28c2119da12cc15e860d19ae1b7cad291d3100205fc0d642bd814a106c44f822b90424a820d2c0a5081233440d28ce701ba33341158cd3020e0af467584bb06d90af606e8ccd00aa070466a41a580aa3354052840919a2017403081a5199a036c66d8c2119da06446698107025a20944148855114e10d43148cd915d258341bf85b50c1a106a0d2c05519aa10b40b7c7470ea207042ae405580c2029406f80d9057a05bc9e48ccd18420b246768cd9122e3394204862900aa33440d28cd3020e10d496a93a2834b029448b8ce5081208ac6678137a8ca244202ac0df02de0af49e48c2119da036466682c919b2245c6728629026e01349fc8054826f02943008603007e296c3068cd680ab015401e856b02de037c06c80cd1999015606f816f19a60af406c8ccd0592) (ReplayFast.packedGroup 6 0x38be08093a29c3b031c8ec4e13852a04ea077c0ef010d14260288265010d140e2848503010d383634a868f009a014c2734e0ba5a23fe2704cf011e261be478b433196722b441988bde9c0f3cc472294471cf1381674e90dd1cb9380e2e985d11fed380634b868f2a9937fe01c8037006639221afc77706bd37f60638313078a52926fdc7632cb137e63b7969c9bc70c541144ddf860e0eb26e6d4a322ad236e3e9935086971d7446d88dd0c221e24105837f06950e0e1c187730f15124e36c827705da0f6c3dc8d8b24e624142494dcb810647826e4c3db2146407c89f46e58d861b943e687189b8f00cc07090e89b83011ca7d844d219936f60a3844d0ac936e635888e3092623da3dbc76f0b361eda6dbd45109324b326dac10702e536ce188834a89170934b05880f0182002c006848a9b630d640974da5898203126d1c0d72bc243726cfc0d303b5364622f84d32979362e13b86d905da5a04aa446fb8df6347a6b8c12f205e511204ec09d017935be23685248a270124ae78cd2857f0f0428982850626480c3668225057d359631990469abf1e54adf442181fa455421085228827120420942918d961e7c35490a705224cac0174d5d9eb63d543148f409ab700cc01b82ed052d1466232851e83ef14640fb41f3878607ca6abc6e90e3135561ee90c49aa75284a684881a0e2557214ec277060e00cc01b803511fa0f6c441888110ba21ac14e832d0e4a49ba683c10702e100c60188d069a9700c488c4add80622b726a3c0312461062601881889a8b00c49294d43806253e269ec03124d934ee018902c9a7300c480340a38062028a69ac0312a3d086e018821a9a5300c48834d2780625a0a30fc0310c3d347e01895a89a3b00c4a8e418f8062063a299c0310a6514d601885349a3700c4aad4d178062409a687c031226d343601891269a1700c49344d05806252da680c03126c10c5e018831699ff00c48894cfd8062409267dc031207d33e6018923699ef00c48c84cf58062464a679c031231933be0188e2e921700c448544878062121a675c031217133a601890b299cb00c482e4c2780624182017c031005d021e018808688773e1c7c284bd1d010b8672882951ea107ce0188c27199d006e01886e70a0e16c406780a321b2034c35382e105ca45c417c82fb0876006c0f9813303c13386018846b220533760a2812a844702142539421044610aa538c04b14e10d8e22b8362815b094c056433b81be0cea66dc31323f921f63c8887c8b531ab42d44cd98ee65b32067c5c1019d335e35a91ba96af1d745ab411d8282047266ac4492875334e12594808b7716ecb464ab18d822ac2668c0c72c4d333e06391ce8697031c1a5434d818e0d32666c0c725391cfe39f87410e861cf41a14cc5818e469a65cc6c12c2532d63af959285331d7414c4cb3a72e417a649c0c7209531e63c895f098671b04a764c298ebe58b25d1c6b3264d2e263af931a96b71dbca894b578ede54525a2c75d2a412c6e1ee9528961f00e4a16485384a2214a575c03108de09bc7174ad9a84e174caf0411d8202047253cc40f28b529c60738b5a94b712642864a2b8282040445393ba86c7173c1b14a239e560fdc7d64a1d8fd6407418392b50d020eb250ac0310d4630a2507c48929a127c63bf95e893d30f2c4c249e5940e162c51749d388fe53424e0c06d00a6013c038873d0e865ad24dbc10102824b924d6c151029e1e2a4d3ceed097a3bc24d0c053009a3cdc73b84bd1e650d3e063834e933b05442eb81ea9333031c83c49918b62423a4c1c0312b52156a4bfc031255102b614a80ad001a085a4bec03313a525e606c8ba892df03645a248a79022229ca6a495d8812112420d495384c6057c199839c922f1024a1e48e582c2590246ac165113717842b8467780fe01f433b47cb8062409438a8670819f00c437a877f088618fc65a80cf0486121c8c881390ab91d2696d92c1096a0aec30d94ca8dbf1dbc3ba8c9a8cbb1d6c62e46258eb61d8c59a460f88d62b62286c0df289d10f622884591fc10cc663b830706620ea463b82130c8210f44339043261a54bc959962a887b19fc64443318eca09dc19888e507ea184a1e4c3c91e5e0fd479343c987f6572a1d1c037243d0d96018850d23850d8e0a6856522922442185c031009e453203cc0dd097a031203bc35927cd01d61ee82ed222a54da039d1150f79010636c86fc807f1b6485b403d808e0d8a01dc6d9216e42a4a9b403193e200ec511875b007a00c401f89a10212270421e89832042084c1c1830524b900fe0188a23007e24c446e86df122d00fe01d803d0d7a50545114031807a27c401d8a230eb61dbc03a807300ee01e48e08931125623748068031003a439487b803f0c821b7c3c4403f807e01049598a7114b61b04310403193e200ec511803d0eb6470449a87ef1262237443a86bd0ede00c41b283a307120f748f691fb2b36431c1ff845b02a2096c175865d061623540238068874700fc02089a7135a1b0431092d70c8228543c4436580ee01d41d289f10076288c01e875b238224ac80682930f421ecc03986f70db20bb4a9b87d506021ee47c08999087a285201eca23007627c401f804112ba459450e876b0c82193c1b28a0e807700ec515896f007628ac01e83c912b900f65158625007600f43e58952807b)) (q (ReplayFast.packedGroup 6 0x49fc7274e9ba64202ec40049399cf249fc722400f801e38247bd8ecb1832027c0eb8819127220e465ec5d9197930667bd8e09001242b476590a70bb22ea260bcff91ffe3e7a5dccfbf1832305c1fa8bb892733b147ec8fbb12723bca72dd1ab08ce43acb124b47ad3614ca470c8e10c212aae17690aa953f2aac1b08a9e96872d0c5a34e55a14a42a40204c199fae3f747c64c17982e395424b8e5a982f126c24e8fe485eb1b4c25a92db25360aea179c2f505e6021a5dccf951efa3bfc7598f9102965042569c5770b96304c5f08ad32d3e124c6484b1581f6068476f4aaf81ce036474d422f84ce08ba309cbb9155e306460b8b1507b6184a1a4c6ad0d662b1a117c349045d3c5e79f8fa11df23c5c0729448a29b4adc8d29010a26f068c8c54b47968e307a802c46b226d3fce80293bf1fe5425e0cd918a9a2f03740748e86850705e40bd86cb1a2e08742409096843b05f41ea817902f60874141802ea107420c563514981c2038c7cd513781e2147a752cea51ee541f635794af21111c0e83e87029c0f3ce47038f3ca25f05240a18ea8a24f40947dd8ec51fde3fa40a592e4a23f11ac25a4339867209ac94f4ed59c8a126c79c4e719ce23b5288cc0d901be38da752c35b1ddd10f621e94731dc23a92889cf0112de3a1a885d13128f543ae25a86cf235612c42408426a10342047d050959d6a3c7c78085d926d941f6072907ca0a341440d450819ec218a47cb5051834e02ec1ea42838da60a0c15d4e838d1e5b8a004ce8300113fb61ae835b1f613dae1278f6a9fcf27844f68589149527864f08a570b1a28f27efce63204a14327d9d0250bb24eb2731ce4d1cc61be472e4ecb9d963ad2468c0e728fe125c46885949d973b2c37c8ec491030f444404fafa1023e827bfd0eb02e52fd637b86030c0255145fa4f7ba0a23c7a19ac33523693d7637b87dc996712d496d847f08ce32cc20584dc9e9b1b3c2584f43866e1d5a245c1450915026e04d80bc9e5b1764afe4f1b8d221a842554de387ea3c6a1a6c6910d4212ca1a4c34d1bc60d2208bc7530ea2045a245c35b09153b8621e8f2d28e53b567ae8ed50fed31067708f4d1e86095c7bf4c1b84de03ba5ffc53d09c12e7e5ff8c4117fe13bc60b4b438c9e191c60d400f801e2d0a549c38116f92a261768a9307122a225bfcb9f09e62dfa7b1cedd1f460d747b14f45827a0e7a796c455089e3f7a76cc149029e3ada767cf2d1ef60fec1fc8fae9d5f069c15681a899775b3c90d8cba924b05244924e4382ce09a41d3421d82fa05e41ea821d005d38d671a8e429d4b3fb42248fe696873b3c75281451d5d2c4637b8b4309e62c42538ced914e13b867a68f449db3050c0a78ed90df23b82002c49d000938d60728e349c8738d407480e11c853b7e2358a0495f72bec63446378d2e18da538c143029e3b7a08bc11719d110f607381eb107620f43fb8a7108793b560238ed49d4f130c7d94e8381ca3a0a004c0091d05003e0a48ea6801303a484a4005801200140074f4d84b6094c12c82071e99003e01c87f710061274a1a800f2359001640180049e8b3d14103c249040e3d727a2c25504ba3d12866c183005d2bf63148afc9dab012c0248ed4a05f125c60b4e3d80a209840434e0ba88a491c71e4e039c06382a7fac6f7205e3e2e8668c689e3b022ca134e9d81ce3a72767c14b0292050476740ef809a03ba52dcf011c9a296c7c94e7580a2021a738ce711ff6113c7f74e7188b2112c7fa4e4b9d0e49fc7264e4184ce09b41a44e359c6a037c0738e4a9c6b39040718f1c8e071c0c73880d71c8138c671a8e7501c603747184e759c86035c73a4e3581be039c06c8e349ef73dec1fb8f8aa20f050c6d14ea7829e050c753510387e6078286cc04d01d6021a74ec0d91d393a0e92592451d054336323968ea05f40bc3278bfe9c67099c136834e8e07037c06c8e328e031c0c33d8700a17317647cd4a6d8d5e1d6c53650b39f023c7c1fb8f8ea15b3c7c7cd85d91d0e3c7c75a89791e0128165028524a1572acc2778abea14f3eec1fd8f38a12b036c73a508f894e50a2841c64f0c862b9283ec0db01c238c2839c5d71d8d41c60a49073024100f622d803ca0d7181c348875323ee0d3a091c04b0245419e3629342a0c3041c41393a2a0bf208c488505d8b3616745bb8c3ea09b345409d8cf09b6f02342048db699ab12f4a3d881519a93d9606383390ead3d7e15495749ebb3d7c7ae825b049a3d927aecf5f1eba09447bf4f5f849e097412c8f5ea0970dec05e5049a57a2572823c25d272940fe69e846f236d3efe7be8fb90df23efa817cc8109ea13cc600502d8efe1562813c44b097628aa812d0250936125c72b50259fd2127472e50079d0e12f47cb50059fe6130425d8e989fef38dc25e8e589d87399c25e8ec285c30b847c44fe1871201d22c3c2770d7a161c1d6416382c603ec4bf4f878c021b343544f8584ee1e8a7a5c58929153d2637792049a9701346a542018402089a7a0c45707611386350869909c13cde25e947b102a10ca799c04705c6030c00087e89e6303dc23294529de3054489742038c36080c53c87569ddb1144aec84f69d0303c4026816712fd39de45588089c9303f438a846d0a3d0b2e0ff82cb00a211a430d9069054233aca174e4781ce126c19d88371072208c894928d2745) (q (ReplayFast.packedGroup 6 0x1aa2156d6c10ce1078e37b800f08d6439c15688810b82034cb3681e2855b1bdc007846b21ce12dc96584911eba2d2433882cd055a4bb4678927f1a292ade7628e05156e3bca09bc44b026d2fd62258f369773024c3bd4b9f8812112421a4b11a25a38ba56cc5d303d52b4e41b8839104644a4569948b141a39aa569ce39122238ea555c487282d29c683483cd06a52856192946e941b20dc41c882322524a34096497da252143249cc1072745245e53d885e9103056c5a4485f831220023bdc0e715b116d63b885b484370f3410d474981ba369239dc1511b191c0e0a18db089271ac424946cd8892245a309c24b2509183e5ff8f7c8a7f092ca6c43e38dce0f8a299c5e90c1d10f63a98a1487931d9c815432fa0164f2a18ac6cd0e910b0606f897c840f1e7429941118d4e342a087c4df1f1a138c0298d04801f043c007833d2c39043e103800f021e06ccb3d81a102ce15c4b0e846b08ce0f440884207862a003c0b394e50ae25874042846b0646031c1978bf528823dec09e8fd7058203941034315801e1bdc3ee83d12c390b062a0906d041334cc64e8d4e840f3dec7658c170b9a41c2087c00f02ce043c0d085712c3a11ac23383d1206e044625a8800821f003c0b3810f0ae202140cd828307da5102087c10f001e059c0d38571010a119c25a817f10020f4483f410f984a003e08781a3021e0684104967b001e081c0878e9b25e20b0408882ed21650b0608781a10412043c103800f0dee0b04b3d8e9b2cf6002418a8282858311ac964857102ca0b02088c1d102210c561f392f11002414419182ed212a3e6a088d2f110020f9c828832305da3f5a007c10f0346043c0d082072356043c10486f7062a044436787a90e7a1d0c1e486f710be3dec704967b001e305c2e6857718a9003e2a0800e879311ac96484d30ae21704b114315840e46ac10482c10dee217ca988c188583170418a81da840f3e4437b84ac82230f4c92c410f941a0824b3d88010582067c39d82071cb646ac50682c102c208241e89079021e1dfc29f94e5182e40945a18938821f1cec1038e5b04120b041e483d123564c84aae8029045a37fc088810f20f238d40b094330ae2539404284611c123dec2ae8fdf14e2075c40190991ce240fc12342078582067c3d282c102c253941e4873b0dee38d43bd861329d60f44103907927e21d44301860514e210f42ae846101a6111221ec0a5007214f40eb93a11d9e10f2309c79911010f26160819f0e0629ec39d82c10412184c0ed853d1cb60584a728e091cc63dec1e48a711f66429a381c2c1033e0b041048aab009e1c0a555c2090dee58cc3ed4a0d8e760b040b0964109691c0e0858cf30c27151cb3d86f720f2031c1e886130e0524e679f85cd1e2d1cee10a82c08e0741e429d80c7068a0f3419b87571b2e4bc2309c7d90f3658cc027810b20f214ec6798f428793455c7cd849b1c990b762e084df0a8a076a160c3c901a60b741e485c10412137c0d3846105810f2616e82092cf61c0c30982dd07920824b3d86f72356396c25a885f1c123b2c08181a7264207b41e581bf038215c43e3846117722b4c893461385ba0824b3d86130e07200425a81a70df3119c160461385ba0f2410486f72356396c0d3816510be15c47048ecb08c2040c25a91ab26420f448129157224e2aac5cf8b1118522ab216ec2dd02ca2d221e4c2dd079207047c843c985ba1bdc1e481bd0a8e57543ed43c987921bdc10481e3095b170c3ed441193ca28321e4c2dd03863e421dad1c528aa157217ac0fb0a450b7610481a6850707642a081de8413066c0bf81990411087639e963e841308240698209036631040e686f71f7e08748d58e5b096a1bdc42f90251ef6305c2e68c04843b1bdc10488011f7e4b6c96084b5039602840e281cd009a0b7410e83cd05ea1b4c15d828306a508760be83d5076a0d3c3a5821c876b556494d8282843b1d54940831684133104b1c817f033650cc10e85c1041205942b88071010a349a104c21d04120c562e081330a8a59f42b84209843a17046208209096e1bdc8d5885f28661c0c18a8e5b1ef640947594315a35611ac292900b0d9e1cf43a18a0526ea157210ec209032a310437b95311cb608740e4854522bd087e634873b18d9087637b95311882396c25a91ab0332409472581e1215a381c1da90a70df2176481e93210c2508260ca8209033231041e44209832a1bdca988c410412072409985450ae2119c8af42098332310437b9531100205e40bd8491096a4b6c233857100da392c49c8ff320ea102c9ba84ad1a360874141821f08220c541044e4b8a7a073c8ae43c98b8212dc49c81c7100212dc24883c91c9524e649c8491100124e68568eb31271457e70390251fe63acc8ab515d8792455e7cd90071c9542b67cf8edb1c9a3ad478f8e2f225a0cea854c1cf1fb93ffe7c78edb06b23e027f2c1c71fbb0f248594fd79db6327475a4fbf81e2548a620cc41039a3e468ef8730988306546204f8d89be3df48b6477b8ef61f6a7bec6a10d32138a77fc4610889310677f86f707e61f6a103c20718813bfe77f853f0a8e078277fc6f72c3e1f6a76fc19b140936d6414881121b932ce0498db48d2755ec960869319651c0e7c08f1f029e1c0c7268e871f3e3c7c2e693569dab3b5449c4ecf8bb23b3a759d36f07f6) (ReplayFast.packedGroup 6 0x34b49f74f8b85620c7a6b5c15302a235aa6c0d5fb1b59354e129824d1b0134fe37a8d529a6f01c4035852496a32d446344aef95de35ac0a28d3695df050c0a78d3e953f2a7c5774f29897a3ca25fccc6d07b62f4a5d8cbb107b22fe25e6cbcd17b93df67b78fed1dd1135622484531c210bd626a82f486f31e0c1bc4f7ba0ca11127b5c76f263e1e2a7b4d5092d250ad63b982b49ec7095412e8f5a9dcb07547ee45bf95f6554c2cd859d167a408c2df435986b23d8c772835b1ed13d0e2ce859b187d335666a8f9a97c72f8c2cf8bc896ef16742cd8b7699ab3e5c7438f9319aa3c02628cca10b32314279fc4c3248d3b4e12e8f6a86b33d8c1ac83571da50ad63b88bac854b0a9415a86a899f315540298cf8964f0374260924695273cfc7a18b348b7f2c9c2df8a9297430f743bb913326712de65bc8ba09ebb48cc84c4f418bb63d021b7c45706dd3d0e1c48af6964f16fc5934f3f87020e3c5c64f398ede0e3c18383db265a4aea1c1c75f07053ca6225911c91c31ab4470437d8eca0e3c703437786fa0ddc9dc8ce4967b3ca457c838916793cde36d86472bdd3cd61cf8fb11e530e3c7944521aa4e0904153852105b53cce0a795629e5f31740848b829e532cf41c08b98976b0f745af447788f611dc5da4f178d861f4c3d44ed58b3e3b52162c5fb058923a647495d69df34c5c37f80a708e6437a76bc7d319093b5623d833e85bf0a2416f4d298eb61e1a4bac3dd16c51fb63ad8bda8c571b5c323862d0c5608c42168974867f1fb419f83ae979b321c0848b8e8a532f3462745138dde090c31f43278ec22f5213dc6470ee217ec3cb875f071e0c1cb4e89132a962474294852b203a21a41d9832704fa09ec28949138ebe244a56ecadd07ce5bc43058d2894470f745114ecfa2f6421c35e8ac694db191c53644ab8d2a12aa765c6e905ee54ca511c76323e50ebe1ed83af0f791a965118fc487c755441f1469b96360e0495d448b81b6122a34ac6950d3a1c62271c69b0d4a138a265c4cb2dd91cb606b872c9d8b3cec7ed83f71f793ace88c80d71cf10dce13483729c630d041d34e039d66380c7184eb39c063cea336c66d0cd6021a74dc465238939c623295649cc702340498e368f5f1b0c3d74e5b8a021b9ca2193929c9711a428447d9ad0e1f6271ac0fd0e2a35ba718cf3d0b9e3ce26f1cf291bc63c82717d32f1f11389e38b87d89c47035c6599353248d23de1ac8cdc81a322dc06846798c9e3312150d131248d08be150822e85c70b8c79987e9101e000c9214201a6ce0804a7444218842146a03fc07f0cf1023e048808f11ed3826063931085bf090c16f4e078ede4bdc3c44e058eba1e226ffcb21100136c671385d71afd36960bf85849b2f1abc36c91869b2b1b746c6c6bd230d145680e87eb0b0d020e28a850f010d01ee041807a9a9f3f6c2eb8f2e9a1753dc79d85d51e7134166828d0a9a4f03dc04e4d1582fa06aa685cf3d0bae3ff2682c5c90b9a3cea679c0d92bc2491a673c0f126e532ee0848c84988b0f9c0c74c41814a10546ca8da92a6a32aca054c25973a0d845f34c19ac922f825bccb790b3e2e4a60bc0a5093a125c6734bc598ba16246064b21814a105405d834c962b0fb41b94ae78ede0f6c18396d920212b4e986901f24312aee0b390ee956f03dc8254a058286041c28691230259216e7778ef90c523b5a3dfc6bd04ee1efa3e3c6e709cd1bee233911e8df3029422a84491c2916fe1c4838f15e908f611e837289631b745f5443f809a014c26f42fb88ee1afa17cc2f905f6021a17ec2fd05fe021a1f1c6fb06ed0d3e84e8c2e85bb1d8c59642c58f261dd48d490f685070f3456141e38dd2540209cc43f07c5003e0f1800f23a60a0a007c1e30d421a4400780a5082a12ac30086030dee04e43ee953d20323fd471141398c02180c37b87d91c460b74a9e400f8dee003c0f1813923a60b1209cc00f01fa11ac0f187470ea21bdc87381390b7e2fa467f92cb014a1054ad287530d22281458a819b03460d3c86590508273003c0f195a509621bdc23592cb01fa029420a86910fb2474caa78a05119601bc0cd81a319d204e408b44b18dee11ac87392cb0b6e308427480a5082a1804301874105ce406480580b30db238b46558f8b197641f43ad858b19290cd6133833483c7078c00786f707a60b12156c2ad09611a4ea45928321b90a0e00786f70589078e14180d303c50b767c584f51685078e16e819b02fe078c14185c10d250b7614181e305ba068414181e30b82408c349c693100118e6757958c85a318e442d42c58ce250cc87c857085070a0c81b88008507078c00786f705060b1416882c9059a588437c8ae7039a305c25a88e5034d1be60f186f90dee1f640f1800f17fe305c25a95f3222e07741b9817d043d0a0e0f18f5d05061be60d086f909690ab6240959c8507003c0f1849105ce2f148a58283033606640be8e310f8e150455b82ad225e2b4ca3847c78f8e07845ff8abb1fe604f41e68c4516f22c8436c92ae978b078c60c84b5178a119c0e793d5034d306600786f7182f02ecabb867129112f160f18bff258243841f383ed043d2aee0f08ff317fe04f46228abb178a5b2c5bc4bff97fe3ce42e68ff897ff172c2ec8f3c855b3ce479a8ed483c71bdc007846b21ce4b2c23f81e3055a15c2161c2c3059e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a0458743719a3202921b5c0310c0618040f98b51057a062465383518c8a290463a42bd990e5be40c48c5c841f00c4301860103e607de5a884290b1207dc0c48c570c8a31620fbc189178907ce0c28031014a00e43008d7d1c4a01546ed845302a2318c5058189031637fc97894730c02181c124820f0452364a0c5cc690c0631943b8860118c61a448e992ad158a4bfc5964185814a105430086030c0a19bc0c284911e36143c833857f18422d0446f84451b622c8c6cc8e1708122c3c02a8e191af1061601881850afe245a0c2c031014a4e34602849510be180c6328c050c0219bc348874123a61ec4b3f8ac507962fe405986bf17a500c63a38751006206144a585dd17d106160188caf0e8e1a643a88691030a1c644a585df17d1061601880a5082a3c6c027816f195e014c02880430b8e00e408981f3182e125c5ac8d771a92050c7704113809a014c27080a5082a3c6c6578e1f1a22125c6b989d68063171c30086030e8200c453d8f170cde044c2f48fb31afa0294712845300aa3bc2089c03114f61d0478b85c70226177c7d986030c0219bc0528415279a3c6c34c86a11afa387c02a8185096e13742a281f6830b180c3028eff014a125c30186010cde0612089c0a5082a3c6c0188a7b0f9e02cc30186010e823c5c33787a10b8e17c42cb8fb31afa389470f8151092e30344ed88d11816301c3ae8395260500c601881130bd235fc0c5811300620af42838c430df217a434886990e363e446cd85c706a2343c1248dd5029e3e321a8c7470ea605840ad887714de2ba462042bd8bd23efa0c5c1130c06180433780310bd232645a941138062171c34c86910c061814089818b08c21514222856f06a20af46be4351896e1a6434881f7057b3ecc17c871c83ef029420a93cd1c3e353424b95dc83e7180c3008b43183a0edc6114185814a18043018185168638547148409286e57fc20b418b8226062c0f986910d323ecc38e80310ade15b417c41f38d421a6426e80a5082a3c6c70f8e151c52125c25d8bfc8317044c34c86910062177c38c8fbe830b02943008603092e0dc460e8c23116a0edc44c84e51c29044e05280310b8e00e434c86010d22180c64c866f08de1c7c6b486f7252a47342ef824904ca044c6bb8d7b1ace11441b88049116a224c3fb8aef0a8a52746ba411380621a6430186010cde1a4464c871f08de473413587d101664a5405284151e36157c089842d0a8a061430795b11a8e496460b86010c0630346038c090dba16d2089c03108de4734132826b04921a6430186010cde1a4464c871f0fa202cc2ef929506a2383c3a887470aba56c405284151e361d1c3a886a30c021a443018113034641e460b82bb03e630346078c0718122edc3b8875b2a0a12c2089cd69014a00e4690886100d21fe4492889f0026062c20b8113182d00c60fb82bd0a2e07dc15e87d1016617c401884d508c60dac2cb80a5082a3c6c21e8429182e125c0d18de6887b029420a8f1b0c02180c70f8497181a303c6038c090ede1d6c35a86dd0e450dae2f884d508c6029420a8f1b0b8e15341b58d7d1aee125c214436b80aa029420a8f1b06d610a424b8d49289a34aa214c6010c064eca1b5c0551a5e51346a64031814a10542e381f7057a1bdc2f8803106d611c434886990e3a15640aa82f886e3125c27e436b9c360294300860327c235a42148d691c360dac0a8855903aa36140e98d8f06e10dae6dd83fb1bd6360c6e74031814a105478d86010c060dac0188d7d1aee125c9d94031814a10541b584710d221a6415e871d1a5a17c470d85c70ab200c402a8f91014a105401c81a9034e3abc07a81d528e610f412483d5061641aa2acc7470ea215621b5ce1b057a1bdc0fb85c7014a180430193e11ad20dac214cd751aee1b3424b8855116613f21b5c6030c0207dc9f08d2d0be2386c2e3836b006235a40d481a71956074c1b8c0a5007234241b8842928e50dae6968e1b00624e846b480a50072180430181a9034e045c655809928e607641248d6b085219d41b5922e8a2f178c28394ac89ab180c30285ad08890af630186010cde354c7d98e25014a114c02a940e83ef18e42fb8fbf0a2e07dc37b85f3057a135434c86010d22181c0188d13035634c438d8f912d6e489c3304d3198422d048c54d138bee1bdc2f982bd09aa1a643488d130e363e444f095a50cc1344e71685f68c7317dc7df85110b8e1a6434880311c5a1c6c31c8d7f1a2634c44bc8d629c5b30845a94dad9f6638b26d4c0b30c062fe45e98c0518aa2b1417d8c649883029401c8d7f1c5a36a462080551a4211544218396995718043038f8a8cc34e7459180a5007210546bf8dd51c5a32ac02a8f630cc1366e07e846b19fd36666d68d9904b2366a6c1c2712491354e7d98d7c8853354c2148d829f7f3ecca9e4f8d80aa3e327d9c6010c064ed430086032db92786136924893bf27847f3913d0b1e277a6f8c293027536263008d89165d33ee3a386a30c0e460c67d4d89814a36243068df09c1f029422484511c1d346668c92e51ae934860a4814f1a413e4668482c906a136b6127824d1b59376e2eb8e249b0b4ff46ed4d6980aa35dc0748d689b030cf4b5c44d589aa02926b5cd812bf6094c6c24b239ad62c8c6bc4f8d814a00e4a394d09809601146844e1b814a11442298e1a9a5b) (ReplayFast.packedGroup 6 0x31b4b2f8c69050e505449590431262237443a875b170a0c24ac583d923da336435191e690ef17143becc690ede1d6c3d983a9043e0a1c5fc8beb218e1b8463290d3185d171663586c307e24ab4596439387e25a5c596436f81d20e4c1b743f1ac4231b41838a0b07b631a43af838f0ede2b9c79c964f265a219c445891b0cfe0ca41fe8789020a094c072845b29e50f3e821900d0b3e24da007c77d0b8a0fc437b83cf001e21dcb1d87670d92400496985c3027a1a742aa963d20ca4d8a43bcc6918c60f3c43b83d107a62cb46148ac4879f0ee45e983cf2b0121de37b963a879f16c41e78c688e4b1acc176871b90ba238c38d43cf8e4a165c2e185b10b7217041e78c2f18aa11ec63683a917f221dc8e48b2c90ef1de449e88dd127e22b4370876f071e3ce443088768e4b0f3c2d885c10b8631b41438c6b185e1dbc64743cf8b621d6c63585c10b7216c42e18597079e1c9c392879718da0a1c6178c550dc211ec85f43cf8f321d743af87590b62170c13b8b2d158a318c1e7920f081a1f6a43bcf6b0f12116c778486181b2039c263485f8dae29b2409c7cf209d1f461768aac8eaf0e3c54447538db21acc13b8d8b05da240c5d183fd0dfe100412a8459029e0b02100c20126ce099cb3247518c82191c19747478eb61dbcb2a474187021d8c95783fd0cf64cec44647398db20bb435983db04ee1ee493b89052b06176437f47238ec6488c810471f9026437238ecb1709262d3238dcba304160f22252c4a5093e10f238cd07509fe515237cc0dd097a229a366c14725151afea378ec88d5311bc34a91628d47116c1d846a1ac8e2ab234cc17d2bf11a461ed8bb4857b14c412182bc8cc30f6c4ba4639aa6e2d8a1afc38504a20d7a307c181219918363b992128c0f3cbc5e8460595c23932301cbb7181a0d845b64601868e32022f2d115128d0a966618bf306c22e92002c0050549177e0028f648b6b001482c457f800a349a2b5c0051c1108be002822e858700141614569800a2ada2acc00520950b2e00282ca84070014101409d800a0272148c005052114ce00288f48a2f001469d450f800a1ce227ec00521b5139600292ec89c3001498a44d5800a541a265c005199d12ce002941c892b0014a094343800a0d0a238c00526e1111600292be86f700141bd443d800a1aa2214c0050ead10563b88f36877b0c441bc43b7881210d21cac75b19110dc66128ca083d31ba40f4436b91e615a21b4ccd9076247ea1a8cb6f02122ef21a6c8e9066b1dc419a4347971632ec5ec43358dae5aa2197d2b317ad0c7e5e584ef177d0bd63b790b485c7132c26f42df9cb61c8215ec43f155502962f480a4856b179417a422d8f9e3b5a114c0a71d65083e3b782b483ef1bbc16f41f386d2254a0c5c49f1ce106261538334830b0d1c5a34113828e3702059c4470ad50296235832e80ab0f3469a40318d7a3e12002c00500e201b402a85711296001601880a5082a1a84348874100aa00140b280b3030a044c3d895b3032a12cca1991e90ae207dc69e8d45088e387c6768e151b6e3582089c031000a059402a8b490225061600280550062029420a86910e82061478d81130f6256cc60b800f18150616018800502ca01545a441138312015405284151e362002059c031000a059402a94e4800b015401880a5082a1a8430086910c0e1d040c48113016606140c581f323a61ec453d92ad079656ccb3f8717045a12cc0fb8da91c4a364c6df8ced178a114c2b180e104a600120f9c185022602cc0c480550062029420a86a10c021a4430186051002329c248834d20ce064c7bd81f316a20d4415e41f3814a38946978d611c2a0534a08418b80aa029420a8f1b03ee062a0c2c0550062029420a86a10d221d047d9818b030a1ec4ad98195096633ec28d4185830a01543ee418b822602cc712818900aa029420a8f1b1c3e20042ea818a830b044c0598dac8227062402a8031014a10541de40b38c06180433786410312015401881e5014a105435086910e82044c3d88a7b255a0f2cad9967f031615fc2598c1701662f145898f39176d044e0c480550062029420a87530c02181c4008dff1e360d3418f8b410342324c8b98b2d166e162c595405583e200c605284150c02180c303803100aa01bc0288053195e044c9bd8d7d14a6297c9d2822923a629dc2c78b2113cd05be3068a5e822701549f48055195e014c37c804f02de01b40358051008601c401880a5007210543508d4d0226050c0c284b7280a2d64a3985711bb50616657804f1a9a0134688814300a2369c02986f902de01b4021806f014a530c6768b5905c60d541ad83a51ba1045ea2c87e880ab00c405284150c021a44303818503e63c6c2358b2127aa01548f485712cce47dc0b38d7d20d64e949bc8b2e80ab07cc052841511962c840c28f1b08d60d3424880310d22181c02a91e90ae219048fb816702b641ac08b819b22e6362202ac055014a47a42b8966702b634bc6a694ff136e38a429e8e1483e700c40f981f78c02180c0fb41f3830a00c4a1991e92cce35f40f98e1f08d64dcc2b885b702ce200453d8533270507ce05284970bb230120c2c0a5082a083c1a684910062180c30081f316a24e340c286910c0e18143a08fb30a1e419c222836b23a61ec495688cb034608b46748d2d01fe0dc402a85d71c22)) (q (ReplayFast.packedGroup 6 0x3e7a218c3711db6041c08082851e01053675a844708d6119422f8f9d1f263e5c0a68409098610c494888a291bf3c047cf85a58aee05ca1b8c1b91d0e0dc475a81b1037a3e7c7c484d99e02024c081800503de068472680d7268a15dc7cd8173106620d440d8811100a5334705948b1f3a12dc248937286e3067c7c4400d8cc20dc2002c005001a3e740a888de801b00140068edb1b8607c478f814f02923e0475a84cd8216151c29d8342800b003476d80051e02071c0f88f1f11e63e740e48f9f0b8e07147439685106e202c06c914b1f2e130c062400583e23c7c0068edb11e63e742e388f50bba3e7c2bb88ff19e63a1c0e88f8f099a00140f58837105e212c0ba83db0b4913364798f9d11ea17747cf88ff0aee05ac99f8c2c800b3c7c06f8e4d001a3b6c0e88dc309fe133426c8719000a38ba47fc8f31f3a23d42ee8f9f0aee11ac0b581f1001a3b6c0ad804f11fe07440788545267e3f744bf8ce5210218f462c48ff91e63e7447a85dd1f3e003476d8e87098615147cb48f583e23c7c0068edb1f3617d40738cbd106e202c0e994011d0d23ce0f88f1f0b8e003476d855f0be607240e9911291d311b428448df83e23c7a38cc0df01b2393492c8e868b4705245dc400d83e200322acd43f1d690deea2e883686cb06847c442d7a8aa3e4a142c1911d6906960c98e4c81630644780400d8b620032050c1a31c5d003678f8143008e171c7cf85f30bea003416b8e8701e202847c98039034a3ad40b081970332352c726824901be0cec24e94731072115422491291f423e5c058905305c10696080940301be39340cd81cb1c5d028616b8e870b8e06940508b111d6902860c580a10286370c0f5833b1c9a066c25394931c5e589416a83651f0d069616b8e87028605840cb8d4b1c9a092401980df067620f40d28f97024628341428fa0834b1c649ba866503490b5e0a180d905ba20dc41c880b22520b5c726808b29165114a1a849109863e4ca2a8f9685af050c16e88371046065c4888eb4801b3c040838f1f0bba3e7c2bb800d1c9a0cec0468f7e811307740ed82d505b20dea006cf1f1e0217747cf857701ee17747cf81430b8e370c2b794491272498493e8617105620944168e87011200344288831111205d42d085a3096e0f6c7c782d505ae0b647b0837b0ab22a5480293911f01232e8a4808d093622fe93c80aa8e0715dc046933c86570cac0cd8f8886573e742eb815103ca393406f81eb106e20e4405912911be1c0c7cf85f3117e3a1c0459445291650d425b84c309223e4c28d8f9706565a5483a47039c9a3e740a885d701be07ac41b88230392073c76d8f8f11961c0c7c048cb9c9a3e740a885d701be07ac41c88192252232c19188e90392073476d8e87023a022c75a80a903320d0417048e991be3e740a885d701be07ac0f285f3117e368c74348bf907622fc0e28edb1b7a3e5c50684911b21237e7ce85d701be3e6c22b8ef091973e742eb8e4d01be079446581991d6a513476d81c911a317cc00748cb82f2586c0d748a782863ad43078f9f0b9a50fa3a6d05f106d185e07380d91f36352c743460f88d617742b8441f8a8e107a257c2d71ec110ae75a81971c9910867ce853d1f2d107e29d842886cb036416c8e868643315c2c68c74813b129c23295651b8603dc253846509aa027436094e285bb1734b424285892209bc1388f8104d63d1c1328f6103ca0a147c9849d1c9a0b74423881d226e531475a42dda4b20a4c0fd832125de3ad2142c491010a0b74142860908550c860d18f8885bb09bc1388f8104d63d1c040807d00de02144238849103a10ac30b866d05ba0c8475a8325053e047478081c51db50c861378dc304e2020404281e52b0e53948e2802b0b8e049c8c581a303320cdc7268f0108522b842a38eda85bb09bc1388f81029e09ac7a3803704ca3d84024824900fa07947ce82dd1ade3e6c22b80e70fe90a1613782711f0209ac7a382651ec207ec124808100fa079410b821905260c8c19292591d6a393414282951c9611a4053804d18361d341708f1f1ec23e040cc814f1e0241e40938edb005603fc1ad842325ba12443ff850c850b3c641428f47064239ec026874d07f63d3a190c2851e8e1a4c24d8f5707f63d3cb5c897e850b09bcb5c9008830306047478fb9097a3ed20c0c1811d1612ec746418189823a9a088c9a71cd100be01783c702fa4b9a017c02f064206048ce402f878e044486b86d30f3e00bc1619016805f02ec1e3828524ce0d9408890d70da61e7c0c1802f24ae1394161841f228e12bc3a2842086cb0f1c088909b050a23fc86b826701760d940fa8e830356107c307427d84fa079c93e487789364eb2030c06103d504ae083835d02551df637a86ef20e91d061ae8b3b0181171673f835b1cd5147e323864317dd10be2af8d2887e310bc326923487271dbc47e91d12d390d3e2358df485bb17dc2f9846d09ae147a143c04f2309087e0949214801f5884636821f165a003c5e9828b07ce44241dd9541158a31ac5c282dd0eee0f74b2387410dc20b9c1a7421f801e55e45e9400f801e58841d4821e801f1714633800f18da0a1c2e28c6718d21f6c3be864f18d6318c3648392850f171463383f1165a0ea41438c69001e31b45fc87db0ede1dac72a8c6b05da481c56246a389261d4a2e2c5c510ee) (q (ReplayFast.packedGroup 6 0x6fc7c788f7104a20c421b8113886205ac11a408981360dc476d814508620dfc124807d010a00141b28e4d01123e7c0e18f8f1ffe23dc3968825105212dc89483bf0a3a522c2758f9a81130dc476d807d010a00149a285771f3623fc711408181023c7c21b809b01023c7c1608f0106e23b6c0a280890bce3e7a044c03301363e5c0408f1f05823c041b88edb020e0694414881101120dfc12481c103863a1c7ff80d7248e51ec08984b71f3650c47ce41a586e23b6c0a2812c81030b7c72680df00660b0404d814f1e0202247cb8249010201f40378085000a069474387191f36147429284b7248e530c4078f9325723e84336931c834b0b7c72682c11e02023404d814f034a3b6c94783f71f3e075c7c741a5813607941bf81a485bf079404d837f05be3b6c22f82df1db6026c0a782c11e023e5c06c87191f3602743118f928e33442c65e46238136053c0f2837f04921d0431042df8136053c1608f0101123e5c38c82df0c451c6604d814f05823c040448f970096092404280050ae6408c9bf8f9b2172112c0738cbd28e620dc41794c685bf04a4025824900fa02148d5932129c61c6492c8f931d0e00e4224862105be43a42c488351965188e002880085833e5c04d837f0c463b6c0a288df0582425c72642c181360dfc7cb86231db6051446f8f1f06560b04040800501be127424d8f931f36239445348df9db6064c0d981b5036e39347438fff1f3e130c6b8474d81360dfc7ee462381360dfc1b88fe481133e5c04d837f01120dc43118fe51e01188e1b88f1f0136053c248837f0492134c31187418b9a18ee7728f9e8c470dc478f93ad03d6393441b883d101622dc3108f93013a3e6ca3d94371d0e074c7cf4621809600e4224947289a70dc478f80d908bf3a1c0d2c1d11fb902262488f970136370c76d8145034a3c7c1608f0108be3e7c2e693ad2892393407380891f35117e04d837f09223b6c0a28f1f05823c0416f8e870857075c7ee42df9db6092400280d912724fdca248825096e42e48948b0f0a1a3e4c7988e4c85833b6c04d837f058242a47cf42c19e3e026c0a2837f05823a1c0e58fdc8583036416e874d141a10aa0d2c09b1db605147cb837f05823a1c16f8f01036a06dc7ff8f9f098604bc4148811288a069216fc2c11d0e3b6c248809b020e0b7c0e18f8f11ee2094894948b086f0d9472642df9d0e024c04d8edb028a117a160c09b1db605142488f9706fe07040df81b31f3e3ffc7808107025e209441688311112078c7cd82351c9a02747c99411033a3ad211acf01011a237a0f1d48502573e5c80384bb03823e7a04dc249010201f40428f8119ca09a4138812b1e3e08d4160809b03c60b7c8408f9b01ce3d1c01b8f610092001485c9473028605440a48edb1f3a3ad408588e50e7e3ebcab586230c76329216fcf9b01ce09c416082691e8e00dc03e8085010233947b080490492001485c9473028605440a48edb1f3a3ad408588e50e7e3e4c7d78623205d078e7c08271046a0b041348f47006e01f4042808119ca3d84024812b1e3e026c7cd80e70492078ca3985d30bb63e7c29e8f9c83c7050c0a882de81373e041388235010a001404d937f03c64b2204dcf8104d209c411a809d1f5e3e4c160812b1e3e3e8403e8085010233947b08005096e026c2928491086e3e5c20491af283d10de7c08271046a0274134808500fa00140958f1f0136149425486211f5e0b047a38037010233947b080490492415c2698f9f1d0e173406c947326b605246468eb50aee10860cb8f00813712dc13482711f260b047a3803700fa02140408ce51ec201247d0824921261b9c9c8809b0e3249647808e87248e203c44987f7283e050c0a88f9705bf1d0476d409d800a3cc49c386e701390b067d0800508b211542278f9b1f263e5c798938708160b7a11acf8102563c7c1348f47006e01f4042808119ca3d8402482711f42393411a843711ea3e7c0ea81cf03ae3b6c7808e870582116c22784208583037c124807d010a00143f494670582202c7cd8491288a23fe25b851c91eb3e040958f1f1c9a037c1348f47006e01f4042808119ca3d8402482711f4209241ae8f9d09b300148f444379e3e0014032814302a2052476d8f9d1d6a07540e381d111ca3e7c78085451d0e3e4c7cb908111ea130c73b843686bb054422d85d128e508d67c7812b1e3e393406f82691e8e00dc03e8085010233947b081fb009209c47d08249000a136476d814306ba08d43fe88510fd220ac22d845527ce3e747c988f391ca3ad226cc24900fa02140408ce504e209a47a38f6103f600dc0958f1f1c9a3e3c26c8e87000a071478088f302a205247ce8eb511ca3e4c47a8803109e08dc2a2908091eb393404680df286923ce124807d010a0204672827104d23d1c7b081fb006e04ac78f8f8f09b23a1c0e28f0103a63e7c06f8fa1000a23cc41d880303d614342e885d309223e747cd80d326e523ce02487f72572116c7cb87418a8a3e7226cc0df1ec201247d0808b0182203c4278235046e0d748408edb0a8a3e740a896d0825709a409581b3032606547438e4d05c204ea095c43106e23b6c03e8085010233947b08f011f12067c0d08eb51c9a050404687411f3e13642bb8e8702e606fc4198f8f104e04aa3a0c3711db607040e18e871f1e035c3a0445fa51e) (ReplayFast.packedGroup 6 0x44a40048f9d00263b6c0a18047000a041c046850d02e212446c88f97089a53d457088290ba243a47cf81d709ae38bc7c796ad07b23e8494983a304a23ad47a3814d1ec102760048f9d08ae01f478f85db0112393406f8ef08113022441688c500123e7403e8f1f00263b6c0a180a11e023d047cd809d1f26114c2eb856481430024058408980263b6c03e80891e3d01de0098edb00fa3c7c41280770113244449c84211d6901de03e8f1f1c9a037c412883900123e740098edb0286026c74381eb0ba23e7c0e681d71e023e3c044808d07b2341c0ca8832801301f478f8077217201f404d8e870012352c0b081671f023f7475a809b1d0e072c78080131db601f478f800912223274415882506460c9442891291f123d1c0959367044e3d840fc8a9480ef004c76d809b1d0e00240508f9b1a9605840b38eb51f0203b403b93e71f1e0d6c25740ed9d6a01f478f88251046206441b8f8901da037c726819b013e3c02076c0131db601f4a7e8f1e814301f478f80131db6050c073855900fa3c7c07380131db6050c04d8e87000a03b47cf81cd03ae23940f588392252028452d40ed81363a1c03e8f1f01da3c040e581b481db058403e8f1f00263b6c30280131db6026c743807d1e3e002407590d91a7a119c7cb8f93293a02ce96a89388027026c743807d1e3e00240e98f9f01da3ad40aa81e30c2e352c7cd85d3002603ac86c8d3d088e119c2378f971f2612ec20484971dda13dc41f8faf116a053c44c8f81068202ca009c09b1d0e074c7cf81c51e0201f40e880ed1d6a078c78f81550012352c7cd85d30aee185c7c780051c9a21dc24d88cb00ca143400988030ffe20244728899105e22e44698f9302ea13dc2c98419075612fc25c887c83c73e7404d8e8703a63e7c03e8f1f0ba2001400740ed81363a1c0e98f9f00fa3c7c00280ed03c63e742e8800e83c701f478f800902b6185a076c0ed01363a1c03e8f1f0292074c7cf81d1001207ac7ee85d10ba605647ce8d4b1f3503b641c809b1d0e0714780807d1e3e206404f409b81da3c0403e8f1f01b2026c0e381cf1db63e7c7c4819929fe3ad204dc0ed1e0201f478f809b036b0664717409b9d6a026c41b880b01da3c0403e8f1f1c5e066c86e8e4c813701f478f814901da3c040da8edb0392026a0dac1b501da3c0403e8f1f017e04a40a181e11fba38bc0b3819b0c1e39347cd8177a91a05dc65e41bf820253ba0dac0ed1e0202c603e80b0834b0cdc214419580fa418478f40ed80fa3c7c339880f104e03b449c8eda829b0d149b3812b85260ac49ed8e4c81db03b403e8f1f0ce6202c41b8dc3025605340ea8f9f034a3e040f981b51f3a05440ca41b582161cfc20f41a5901620dc03e8f1f029e0b720cac5d12d09053609580ed00fa05ac05f81df1fba153c6e181f30a922664214412b81da01f478f8673101e206c75a81492bb60c8c09592df1fb904ae03e8f1f1d6a05244b7800503aa3e7c2d185d11f3622047ce40ed80fa3c7c33980ed00fa3c7c75a880f1036027a076c0bf05b60fb400480ed1f02057c1d240ed9ec202fc16d807d1e3e19cc4058837101e209c0a7811301da3b6a089c35b011103b60ea809b85ba3e7a044c1432499020602882da80fb0dc476d80891f3e06dc780810701023e74a7a88291022209440c81c11d0e437403e8e4c810302247cf81b7038607040048165029a026c07d8080813702247cf81b703820534004809b00a6350a04dc0891f3e07047cd8d1706e23b6c0db8e87000a3e5c66a812b089628ac4794089801202247ce816501363c040898e87009a03b46a58d3d010e3e6c7cb84671f26527444988d703c5044e05f809b01123e74089814d88d6119c2308cd4822700246a180531f2e130c1b880530b2e087404d8f01000a59ec2bb89f5147a38343d489e481370a140d98e8701363e6c2608d1701123e741b88edb0012050408090271f2e014c23080f31c9a497ca22409b836a06cc0448f9d02ca002407d846b0101022604d8f01032207b4044409b86e23b6c2cb810729ea209440c883100fa044c7264089836a06cc74383711db6002475a810106c63e6c07d814d010339d416d400981021d340448eb5013613647ce815300123c040da81c7039e072c78f8edb1f3e3a1c2e880d9287d022626c80091e020224058c32b1e3d022600480b08103002478081951f11002626c80090922026c1bf8f9d02a6020476d8371037e39340448839103206920dfc3711e3e4eb42e8863a81130dc478f84d31339020604d8f9d001212441bf80811e3e022489488190a1a39340d2d4cd226e3ad2044c09b001212440408f1f104a1cea040c10702a629448948819106201f4726948b1d0e0704089407d833a533475a40098102026c03e8085000a022478f814f034a39340048f9f037e36447cd85d3275a126416b41bf9e3e02340028e870ef63e6c28e84b70b9a33ca004c1a51c9a026c0448f1f029e020403e8085000a002428e8f9b217221da0d2c1a50136022478f814f01020dfc1248085000a00249bf8f9b01ce32f441e842b00b251fc16b40099e3e12dc26784db1f363a1c00482a11979069604d80891e3e053c0b58f9f0b9a15dc81981a5096e33cc0698e86834b001451c8a3b18260924042937f187a3e6c27884eb28e5022604d837108623b6c0448e870382)))) (q (q (ReplayFast.packedGroup 6 0x1c40128427004201b4093804d0112014c0288043009e048c06e84bd1d863bbc7b98fe31eaa0504080845102df092c3fc4123868a0094038842722fa3fa47ab80531fde0134044805100de01c433a8ffb06c605ba039c07d009a02241eb8051009e01bc038812321a224fc49d88ef050e01cc51382c314d60dc425e8ef31eee0d6c4d982d30cea0cdc53b437180a601440278ea5121a26cc1698a7685871fac1eb806f00e20b0c1b883450ce90dc63f5805300a25b1c8bd8a5e85871d6c477807d009a022402980510086013c03780710c4e0fc4888867510b6051419b894905860d8c7f780dd208e1fd440788491d9e01f4026808900a601447b9872100460a4c29f8d5d244e437472c4363897a18a47bb42c3858648d219bc645121a0b0e25e8ffa80e70f5c868893d11ba1b84026808900da014c037831700e629fc1618a7505a60e92161ca670ec21ad4036806f00e2189c3ba86750e4255a45f583e5139d01ce1eb876f05861d6c70386410e420b9c03942c380a601445358e05233e1904b638a76850f01f41618a7f06c60a1c19b436380a2013c1bf8389071e26cc1de8992858701f499183d721a224ec3f582c314ea1d6c19b837f0712540c1c789ab12ce44e44c643378d821b8470386411aad0b0e51386c107ae434449e88dd127e23bc03e875b066e1b84703864105850cde03e911107ae1dd436093230c120134044804f0586190491a8d29124212f40a98ef32d3a0d6c19b8f5728c23fa41b1889512b90d8e41187fd258d0cdea05928719a50b0e02980510e4236ac34a82c2862f3eec25e8fb682470f5c4ff8a01243224ec3f595031d96256203ec31700fa289c09185c30fad048e18b807d06c60cdc09143698c165bb2091c12306cb014402686e905c9048e3cc806d00e215c44e081230f9a0da40288023004a0134037869f13e216e41b883d107a6089c16d8713290e18dca97836486e327043e6966286d30f2c4e09662866f01f418b83630f9a165c1eb833707964c04b17807100a601440128a37130e2a4c3b787bb127a2374b4e89c10c82537cb638423143243048cf8a10866f0d8c980833686cb28dc4ee8a19138a258417d8a06866f0d8c03e8317066e008403681270386073c0d443378f9a1e641e887a500de01b41d380710ae2165c028801f004a013c19b83d70dd227c4107898706ca48644ea836113690d9649e894311ba1fbcb4e86412c1e0b9cb5e4123803e0094341812286c701f418b84ac868b1b8c4f8433786f21d5409143178b6201f216ed51116690a9e3dc8905007d0a1e3ad8a2e822319343248c8080fb588416b82a7066e28bc18b847b00a60144026804f0b8e0a1c2af85ed146e2514513859f0eb61dbc3bc8111134224f449d8aaf0286512446e88c90f161e1c2be86410a5618f41fb8a1907e20b7403e8f70866f01b4029804f00e20a1c51b8a070a5a15c4513855d2bca1e0c4e2810913490cae5038319809a013c0f88ad6862f013402984df13e50b7e2cd903513e90b76028804d0c5239f425e8f74854f0a9c16bc053009e01b403885710aa90a9e026805309be01ac03787d30f9e56bc2af85ed28fa47541808a3713e60b5c1538a2105da2582153c053009a0a9c7ca42d78fa601ac037947d23aa0c04026805300da013c03886e10b3e55440ed88fb07ae05f45248a4512c6271c4a38b5505da09dc49f8a3f0e4a10ea169c05300a21b8ca7342c18dc23632121c6db2dd507de0d596c9035d032e06584032416539429890c30efe1bb4af481f709ba090c24341f78a621d3c90590c30efe1bb4af482c10e161c5416987c703ee121a169c2d309650b063a7920b21861bb44738dcb08fe1b2c27382d30879032e905846f218609943bf86ed2bd215bc28180cb010d0a9e74284bd1f310a861c4838116690a161e88b3484a3565c5834235ab2e2cd2114c4a323b5087618486af0eb643ec8d98873123a47b432c836883f3031c18b842883e70134029843f276234da0f1c62b11da242406981e32ae209ccb5741e38bf61b5c323862b11d623b41d0890908e62f0a0dac883127e3f0a0cac625210d053636c86b305da09dc3dc8d8b120a3be2095c25904ba1bf2091c78309da145a076c75f2395038636c83db0d4642da058c57b12290286931886b0631027630d8a790bbd022674980891d2202746c08e66813b013c73580891d2201b4037809d06aa51bc19183a6813b0224748806d00de0e9204dd04902350226028804f1cd6171404d808928de399a044c09d1c6e00cc0298e99004a028411480b1089e11247518e97252e516c73d8609011102c6028804f1cfe39ac0a2807d020e39bc0cc8e928143067c749409d83463a4a04dc02300de0c8c04d8e7b044e02741588e92813b01bc1918023013639ec1138051009e171473f824f1cd605140298e9900b238dc019809d1cce4f9c4148e93054e00140708dc70246112475194cf1d2d027619196b88137013c7358145064a399c749819f0346066473c8e37223239bc7319449127249f4412858912f902260288e7f03f6013c73585c5142a399cb5c8323281621043fe8a9480fb093c1ad8a4e80ef01248a840618df615c2009d2eb248d00264168823118a20dc0308564800b01f478f8009000a0cac780400581363a1c04e8f9b01e201f478f80891c9a037c01980771062) (ReplayFast.packedGroup 6 0x5ac00f801d00d6014c028804d00e20f6c021802500fa048c89f91011286431404080a50a4a148c23f86ed0c7e139c3b696a08247262c4c9858b02fe2622052c28105ee1ba489a408194ee294c2c5816e80fb0094010801f0f66008e00e802300de475499083d30da24ffc3ec87170e0e4ac49024025803e00843d980a5024601f43ed86cf003a01ac0128071235642bc2138ede80fb029409186cf02d6010c00f83db010244044a1802100f9048e0b58043003e0f6c040910112860294010801d1a6e1b0c03ec07d13821ea203ec01f07b64314011806f044e1ecc00e807d0e22263453a8967213e4eac9f240438042007402180a5017b40f4acb92ad0e1a34da052c021001e007c0b58021014a162c05e812282df05fc52140bd803e05ac05e412382fe258a05ec3db0d7a240c8808935282a289a052c3db14ae25cc4818739220229f44a190c514ee0b4c04aca7f021226ca021c021227605fc2084021803a014c02785b1008615542f48020808716c45178095003a0cac0218511003e289c4f98a210dc2167c357949e812b007427f8a2f008616dc5034081a27e240c4a7402180d600843d48e0d0149007e00f8a3680fb014c02887112d8d007e00f801d009a013c03e85e30bde440a03ec07d003a01ac038852303e61bc43e0807280fb007438b83f3009a020200fc01f209e28da039c051009a01bc16d82e50502553a021c58d13b900862ee947c803f28dc00e806b00e240643e18522803b014c026807d00e600741438a031fe616e403e804300e6013400e8287140605bc52c802109e60b5c1498089149a04ec72e80bb0b1227ba00ec16f00a6013405e801d13a6007c04a89f50b1627da04ac01d00fa010c010816f017a007c04a80bb009a124419b8088812b01ac0378301000a0bb44b2858b12c5007e00e816f00fa010c010806b00de007c05d8301000a0bb44b989c12015007e0268053003a274c248807d011201c48758344803b05bc03e80430042007c0e18287003a02544f686d113da0f4c09141c3817a05bc3d089de803b00744eb40bd80fa010c029804d004202f40e185b91fe5070e029804d0386283c4eb41c3a3ae0aa205ec16f00fa010c0108053009a124400f8095141e007635886d900da01ac029805100de01c44fb84f51eee3fbc05e82e70dfe24148069537133e007480190f713f102f636c8051009a415416d89f907ae431431492f2812b124400f829300fa010c01086b1009a02240298ff3062e11d427785971c42025405e8526812b1b643c98907120a0e84806809503fa54dcb7390f704760f6c427827e817b01f40218053009a3fcc2cb802109de0c5c1b88491003e0a4c358808900a20b9c17782db07ae070cb7391b1127e04ec0a188e304963f2cad182b122423d5a00fc07d00860084026808900d6014c028801f00de0c0405e800505da34fc4ac813b049505be0b789dd00fa010c0b78363058616ac18c436386c64c845174363804201ac00f802500de01c418080bd000a0bb43e8897323561094812434594020cde349824a85af01ac037830112ee0bb400242a980d6014c026806f0602001417689d312b1092e029804d1fee39720b7c07d009a014c4e9816f13e500860108a7d00d6014c0288023009a01bc044903d264246ac4c7830112da089c53082131eaa3d5c25e8d3f13f900860298021003e008c012804d0496295414389fb1fe6162c2dc8a448497092c4fe85ad087d092e029804d02df16c47f9412393821eaa039c07d2c71010e03e80730246010ca5d8053009a0da4501860b1c0213f41ed89bc8087048c03986f700fa014c012804d00e202247ec8fd50896010c76082d70922125c2118fd28087010c191807300fa3f640298fd50896013404480dd009e3ba40b781230dee047440e88b709f6163c27c404380e601f47ec80531faa112c026808901ba01447b7804f1dd205bc09186f70086008c03796b91d8200d40a0833709f23ca4459824d049644a40028f532916089c1548e52866f014c7ea844b009a022406e86f7066e22d42c784fa866f013c774881b25410b5e06e84f9116222cc4059129248e522c78781971ca505be091807300fa01b4029805100860084026804f01120cdc36196972356049c8be82d71dd23f647b78fd51d823d4c06e844b020205040b742d7866e0b5c3618053009a182c27e96ed137a0f6c5014337809a014c1b48a0085c70f6c4e8412380e6380430584fd00fa01340448053068a0d8c25b812313a20b8c1ed833686e301340448053009e0dc21b1c07300fa0d8a1b8d6a71ddd0d8e02680531fe616c4a5d804d0112014c1a28ff30b72182c70084fd06c629641ed89c886c70d8c2c58a4c86c7162c1ed89c6868b3f6425e8fd485af46ac03780710dd619d4372407380fa01cc2cb96e10b2e0b5a16fc2df13ed0b8e53f915905c626ca19bca870246280a18bc04d0112014c0288f73097a3dda039c05300fa0134039828707e6280c7f98089009e070c0e791b11d3a16c418b84bd1de63c4c40f8938862f01b4029804f00e23bbc7f78f111e8215c47f842e3809a0224036805300de0d541d28389062d0a1e2e0843e80e701f403990ed009a014cb768489050e28bc4ee82c38b1a281a143c04d00a60b8c028806f00e246ac861867480e701cc4f9812380fa1b0cb4b91ab22fa)) (q (ReplayFast.packedGroup 6 0xb14561924f22761b443ac8b2b18ba0e3cb108c6107b61dbc5ab834518b6082c17b946c858b0afc62f82c518c2317417e8c5b0f9a1eba17ec2bf18be0bf43678c0305da0b14630836317a209dc4c28c572b0a1d7414c8c2925fa2e0c1058b2b111e248c6d9837f07fa575c1eb92d318b10bf615f8c5f130a315c3d88c5d018e30a459542c5857e317c1b18bd107b60b1462d849300d6300a162c2bf18be261462b836317a21b0c62e87b12756031c59542bf86c62f4415f830105fa2b0c18b8b830b5e31841628d8c862f0d8c5e89167220224d4a818c5c85fb0d8c17e83370c0e318217ec33718c20bf418b8b2a866f0c042d782be862f0c041b18bd107b60bdc14096ab18ae338caab8c5886030c5c1808c61066e2e0c17cc2fd05f22caa19bc31718b61abc1b18bd10602318414086d919ae37ec58d8c57165624149854301857e08763d0833718b6171c1b18bd118ba0c0410e8b82866f0d8c5e883d906022e0a18bcc5b06c62f445618d9718c20afc62e836317a256149878b82857f317415f8c5b06e21d1c1b442bf862e24ac821865d18ba0d8c5e882bf15860cdc59588fd06d10cde1b18bd12b422e0c3d083372cbe318215fc2bf18ae0c5c49991530f4242eca9542bf862e24c44358c5d06c62f443d082bf18c21e6c26a840d05ee2cacadc92b0862f197462e87a12a064224400831715850dc61b18bd107b60da6b108c6086cb0d8c303876f058a428a1b1d0f1051655041e58c5f07862cac1e38ac31706317418283812a061dcc391893110ea501cb10921507ba31821a2c30707b647948b5433798be0cdc35e86bb0d6a2b0c601807118ad0cdeabc832b98be1d6c3b78bd10c0e0b145f54319878a41ba18bd25718b50c0648c87d5261e1f720c6c18d005d0bf63b182fd158648445e883db060e1da43b78c5c85fb4084495904311fa54ec5e842f9aa2e2f441ed82f918ae338c66b8c5917060bee12283ed0622156a17cc3cd0c32476c038957f0c82107460186bb260a5aac62d82e705223954668877717050bce62f86bd0d6a2b0c15f8c56858b1b743708c5921a630b215fc2c5125640348218c5f001e0afc595966f17a237ec5c182f3126d0afe162892b2086403415f8bd116362e0c17c8936858b317c400800f22f6315c0388b2b005e1d8c95b8bd12cb2316c1838b8320c630b42ce953924aa1ca416242f9801e0bce2ce80a318590b8e2d680ca85bf050c8a2812e8197110c06542db82b6089a16bc20b174507e62bc8912803b00740fc402f803a00ba169c01d1b35058e00e81628587007433642b7803a311215ac01d2d6d020e00e80828563007417c42a9803a0bf2148c01d05e5061600e8184850f0074aa3427f803a140a125c01d0521006e00e801a847700744c14227803a3382067c01d019d03ce00e80f2843700745754207803a1f2a0fec01d12fd07ce00e8da0838700746a1418f803a34e2051c01d0145015600e8054831b007410d416f803a187a09dc01d2acd048e00e8d1e817b007468e40a5803a063a04ac01d040d021e00e85348103007465c407d803a0ada039c01d1a1d01c600e8d0080df007467f406d803a33f2029c01d2011014600e8cf6809f007467a404d803a33ba021c01d1215009600e8cea804700740434021a80e183200fc01d0786336a00ec021003a269400f8051004a007402787b300860424026802312e1013600f8053009a459cb5980bd22021b5437082e7128644d488286a70b2e063416f404380860f9c4e24043804a014481889c500e2007c0288025003a01bc0368043073a042403983d32a1a2cd2039c01f021225c400f91672202250c882859726b901c600e89a480d71b3c0a6404f803e0f5c1ee83db2062266a00ec051003a01b4035805300e2013cacb857126661472028c01d00d601c403e8a57012a020453b807300a214741f6868320522792028c01f003a14044f6805300a201348ad85bb014a27441718a4b05f625ca039c095003a01ac038852307da1bd4039408180d6014c028807129ce0b4c040409580fa007c3d989b307ba29fc04a810907ce2742040c6ed0a4501f603e8081009f01bc03683a700a2013c58a4081803e01f404083db024637ec0848b34824725ec4d8876301130c1c3b787688103009400f801d009a013c04483d707ba07649ae899b05160202044c01f0f661f5c037806d00fa0e9c04489c915f659e2044c07d130e007c3d987d70b1640dc4e383e71e6901f604483ed00f9022603e83110f0645a2040c051009a01c41728365056901f6040807d003a01ac028804d00e20f5c1728365011101f603e86e9003a01ac03880898dea148a03ec081004a007c3d9801d00d6014c028806f226a0b9c713808906021c54b63807d024605bc4d94123817a25944b9858b0b1e258c2da8956817b1ddc026804f22ce253488081e512865a840ed4089809a022400e806b00e20a4c17b813b0a4a148c05d8cf109c901f603e89c481030a04040409580da0144027806f0fae0e947be408180fa007c040809513a1020603e801f017a048c040899b02df25446ca89aa824727244b28d9514a50206353827300fa009400f812312764074040908b12a9048e1ee8777218a1eec2c596a5148502f634f89f08103007c80e94bf138901f60129200808702f400e4025804a05f44e240258042) (q (ReplayFast.packedGroup 6 0x13cc0c1407f835a0e3c03f81ad17aa30c433f86db09e6166443688ad11c608a43808513276901fe3568732808300a40d686f707a61b44020800f264253c43e78b39199231dc6448a3106aa17e43278281021231fc959900300fe239c829846305220ae2084c79504f61dc40fc404197be003c3e79320805300a45ed8041035a1ecc05bc6f7207101060148b35060e01040d686d907a6171c927873d0e861d141ed810903e242c405b8b99073e2cf49578dcd1742579c79040b783e2247c09e81f7016e0fb41bb4109a9e206b437b83d30212167c61b80cf01464ed4337839f15263eaa084c3db166a0f4c92787590b8e0c1c0d686d90da25b9c1d781b5127a24ec4a1816b11c621ac80e87ef1bbe09cc34081090232585a084c329065a0e2c1c6820b006e0ae417386fd0dfe100422c80e7144a51ca014c029008347543a181ad0f661bdcada9038805306b436c83d30da2087408485f90d5a193c3ae8029045a24fc8a988e31abe1844af58040845b1dbc3d989472dca4d7a084c1ad29e22f54597810907b61d7c1c78b8716b6190495993b4835b06b417982fd190244eca789321045a529c17c42fd835a003a17cca1b143e2ccc638821117b10bce1e98553001d097e12f837284430e641108db2857f162409d428b819e2f5a0d6c1ad206a0f4c10e858905150a9e3c1856a8517495c09d425185020bdc1f680d3221908a62169347098a04ec27480bb20ee57120d6d6212075060e32788e0805304ec01481830dee1ecc3ed86cf2b2e58dc8d581ad029a2c1c6148bd4835b1bdc3d980290fb604ec99096372b2e060c5528a8f07b60a2a0c1c6f70f661f6c0c193211599060e3679637029a2f6a014c13b030600a40d68251045244ec58383db05021b3c83b83d324190946367814d04a108a6acb8a8e835b1b3c59a8bdb22760534566402982761b64367822917b60534566832305020a9c63d87751b9205ac05d907707a6499c0d581ad005207d409342a78f32139461b8f4920b611cc10e859f067e07c405d83d32dd108a609d82290517251c4a187ef1276407449f88e310ba0e3c3af8b5b0c8e19045ab813b05164acc1538b6117aa544483b8aa4854f1b3c0a68109050641dc5c3428b8276285c5eb8c6f0ea641dc56442298db21ecc1ed952f17b60e3c3af956d17824cd410e859f0ea2381a0c1c9e9030608a43678e1d05162cbc1e594df25f21d14b03428b8ebe0e3c3b786d9255e06341a493290c9e58bc5c342298d9e387459a802f159a5444b178b8c830727a41768183031a2b320c1c2ed0d9e38740c68ac7151e1d74327962f071e2d6c1ee8a9882770224607804f2c42304409d8b6d030659bc556951106322c4a09dc13b2a762eda044c04f2c42304436c8089176e08a458992b71256403499c953b16d908a6b1082291821013e0278183976e04ee04482a6809f013c6048c0d057e302c1f58c110dba04ec46d8c0f2c122db499c922b0eb61b743b883dd07121ed4b23919f0c822ab430c8c068277303460582bf07d630440278c090dba1e7c09d878316da0e2499c893d127623743f5919f180e103455695030632303a09dc00f181a0afc1f58c11009e302436e8313018e132c28785310a5e08743db893d11ba0a2c0278c0918160f0c8cd83b903062db409d8389233e301a15fc2a71626013c60487750dba0afca9d8089176d0afe3d98b6d07ba180c14583e72cde0eec5569225181d013e0279621182202245db953b2c4230440448bb7181a1dbc589875f16da0f7414580cf07ce2ff41dd91090dc21a84607404f809e0a9eb108c10809f02245db877f018e0c4c02791fe84530224abc8bb6844b1b64153408987521ecc3018229044a190404492b3181102261148225181a19143238c070112302a112cc0d0ede0f6c46e969d1626089415f42c587a20d2a15fcc0d0ede302c852876b127e303c471803f22762ab2114cc0d0ede1ecc1d4860307b624f486290a318121b848698bfc844b30340448c070eba1dbc46e878906fe276c4ec86f704222c4c3d983a92cc2180a108c75d0ede0f6c183838f1e722b9c9d5932d068a0544445891b04220ff4b4e80e50caa2192044c3db044a1d6406387671626303c0448c0c844b0ea43d9822518120afc6194225845208741ed83a90f661b74862893b203a1fac1628c0f0b1628746c68927001e2c4c556816b03e20f3430c8225035606a43358603016e07cc6d942c592764074179422987b60ea43d9822912760be41628c0e85f30f6c1d487b30e52431460482bf18661d640638b13181a0c1c3b7964e84530f6c80e87eb05f2303c4938a1d0b0e05ac5898aad045255fc246858485f31d9c179d56f162623f48ea8aac858b0b148628c08858b5ac415fc7810c050a0e54c8109159908761b182c5043a588463082f30656317210ec28318c20be4162821d18bd0a0e1628c5f05f2316c357836317a21b6414189331256238c8068b1b170636341ed8ac3218a0a0487e8c5885070b1462f82f918b60afc1b18bd10db24adc5958d8d05050be62d78c61058a317c17c8ac30d7a0d8c5e88c5d0cba421c49583db201a0d9217cc2f90b5e318217cc2c518be0d8c17c8606858b3174b108c61057e0f44595836317a20f6c1628ac30ede0e3c9d5875f07260d148bc8c56858b0f4c15fc36317a20afc62f898518ae) (ReplayFast.packedGroup 6 0x36bc2d1830a80a700046f285fd0bf606c40dc8d591a062fd40314001800e36bc23280011bd2014c6b68d0d036209246ac81b91a06036c04980c1101e224c42782e51b3a09940328dee80a7014c0008de90a8217346f6405380a637840038daf01ca00046f4805703d620dc45087fd0a8237b40ad85fd0bf6019421a84391bde019c26182e51a0636741328d4a80a700042a28de8800311941378053000102762fe85fb089a045a029c0350066348c66f815501ee008a000c0011bde116c0038daf04b609bc0298d6d01ca119418b8de10a9a37b4099802301e2340c022835c8003014c6b680071b5e04f466582db000236741028de1013a0c5c12c82531b8a361c0ff8ccd1aca080a04ecccb0bf600d401b8a13049a348c6c38633005a0274a6743178096039402b85fd0bf6045a185cded03aa0512126c0370066361c8478cde840b102c268861504090006126800085b7001c6d780531ada039409e80571996019c2268de10816153426886151bda17441028d9d05ca1ff4aef4205a8be18d410284c9087909be0038daf00a635b41378def04e208e2137c24908b600046ce826304730fec6e2400181ca015c000822f9a0607440a2c3f91bb1000602485ff0bf608dc3fe884f0fd2203c00080c080a7119468680fb036235641248157000e36bc2ff85fb0372340c06d9401101e213c45282371b3a098c7258dc502a637ba003c5ff0bf6014c23280fd00be37140038d6d02ae34340368e3d049237bc6ce81451bd2054c47887fd04720d5c0dd8dd8800f014c02f8dc508ca05146f485d7000d051607e815b05b601b471e833080bf09b4185400780a611940a280070316116c02f8dee8317015c2b2405f86fe348c02980571996019c2268de10816185402f8d87062e210c41c968503161254681405f8816134430d9429093e08ba003c55f00a611940a28d231996230c45d8849112e22840a98def00da1c540038067089a0c5c6f08d8708161344a14942b0949001e69180530bfa17ec003843500be037c6f0831719be102c8478d86828b03f402b8155056a01b40118e3d1b8a37bc12482671b3a361c1968de901f31e1422d836b02a5014e07c80531ada37946f481418bb6048622b8d50800f37a402b8d23006a15948a188bd1182001c40c90e907160482029c0f91ada0cac6e28de502b6119c0a08def04de306c0298d0301ea337c2fe85410a8a37b46f08f1d102a512a0a0c15b01ce09740a28d8704ce008c07a8cdf006605020a2c25d006e050207cc32b1b8a03e46f48467043601340a283319bde3b4c1338d9d1b0e0cb601b85fb0bf201940a08a83115103e607c8157065637146f285ff0bf60cb471e80231b3a09241378def02a64a8c478432d8bfa11a422e8def1bc2054c47888a1293606f46f6432b827a45ba185c46501fa0c2a056c843225217e4a60945519be1244056431988a6051a18bc5ff0bf20c9410c42f388d236cc04e826b0c36518a0a9c5fb0bf21e1412e845b0cbd051e2fe85f908350516130804c828315146f0804b00ae0194227947882630fdc6e2411f81ce03946f28daf04c2089a032c5fd0bf615146f0844f0869018e2a28de080b7039c56c405780ae35b40a18d410292348c0a78dc502a237a466584cc80af015c0d88d4102820644691405780ba01942fe8d5900ae37140a981451bd235040de8ded037215146818de10027130c00940579ab2018c69181411a82040c02d80570bfe17f409883230372340c04987df102e047a098c131073d018e098805d00b6015c09f85ff0bfa067466f808d00c60bcc6a08147020e37a43ef87ff286a02ac6ee849b11ca17ac6f242f3833a337c0dc8d03233224bc6d78e131b0d018e0ce8cdf011a04c402e8063027e0d041798d87108a200c05482952ad236ba179c5ff0bf20c8c1a082f2826304f46a081411a460d5402d80570bfe17f40c8819d1ab2337c083808d0fca20a40984313811a0c060ce8cde85fb06446ac42f38432361a172c5ff0bf608da017c02f18ed0aee3b7875f071e0c1c79c8dc9124a0ca20f3c38d03ce0ffa122c6ef048a400cb3482e50882033409142878dae4ca2116d23d043108a60738f2c83f31d7c1ed838f16b507de1ed82772ce50426b4e91a5202502861d48a9e805f182405b802f17be18241988109014202ec14082f724ae5a4c53890e302f30fb465f40a1821218240178331017632145ef8b390d6a1b4c3b292b7126624c449a915310d61fbc14080a1172205e430886410c864acc63f417996721b4c05d8c85256e24c443589350fde0a040508b911256410c183820b2a4e0aec173817903ee0e3c64441f785ce0ca4202811903ca3aba0bcc16b02f20ecc143868509d241f2050c3d907025802017cb390eca43cc645802f15a2084ca9d80a1172106b60be8adc805f00bc08440b7816e322a0c1c5ad05c64d22084c13b0212163464541098c1202de87980290661008601080ec80ff162400740418eb64d2c8e040298da24ab4b379621008200a41e9807f249e56dc630407f816e06b2020c0410b8e06b437b83d30f32162492794f1207204ec3ac962909ca082c1a9807f18e630dc36d84f311c21904ac493b480ff0f4c0208589027658a410590d505ce1e640d686f70b8e40e4379844508e602eca78828124ce139492787590e7a01fc58e8b2f0db6))))) (q (q (q (ReplayFast.packedGroup 6 0x18c02980171bba00046a0804700ae332c06f809d05be37841aa835b040a3672034c063002e3774029846500023504023805702be058c0f9806d1ada03546d7809d03d63784056883880cf018c0008d41008e17fc2fe8107011a56f2031c0171bba014c01a8d23006e361c0198cdf00c6129c2fd8a130002530474d902c80c703dc23281610446008a029cde500a635b40318ded00d2337c0008e471a81018e03381cd00c501a66f280531ada018c0cb8d2300023504080806880cf018c68180671a4600046a0810100a635b46f2806980ae0dec65e406780a635b46f28057032e05dc66f406380a635b40008d411ab2379407385d92891014e0348d5900a6337c019808d00023504083806680a7014c0ce8d2280a7005c6ee80531bd2119c07980691ab2059444d80171bba014c6f484671bca00046a08ded1222018c4168de11112102c9ba9485096e41d429c85430efa199411f82d080d300046a081911a46040401a80470bfe17f448888250fc6064c66f808b0366340a031c5fd0bf604da029c0531ada37940318d2300023504034810705f901a66f280531ada018c691806903220c4c6ac40698002350402385ff0bfa53d441287e300660c02033c0011a82011c02b966a80c700046a08457122220b446285d50315014e0a08de4807317f42fd8434802f00e46f485f90bfa005c229841a808b1f8c88d40398072348c00094071a8100e600b85fd0bf2058401c8def08aa106403280448073058423780631bca01b46d780391b8a0fec0298d6c8073018c6f285fd0bf2005c01c841902c207f407b849d19bd01961a78df280c717e42fe80170072125c20c4045892e379201cc1610bfe17e40338451089237946f0806d1b5e00e46b6804501f6213482988431b0e085c14a8300807305840368daf0072340c7408238807305840368daf08de00046a0803903e614246e2848b1b3900e62ff85fb01ee337c01c8d9d0e3e08da01cc0f719be00046a080570c6a00e428586768073534c016945f06aa36d40974017913a225444f88511016208400b844700ce114c22884551bd237946f780391a46018c07880f71a06437466f4039904600e2031c0011a8217fc2fd816103e614246e292a51b3900e60008d4127ce04741aa8323070246046e24017802e35b444a8823000235040328de901d2348c0b0803901ca039c08f806f1b5e37946ce8d5905a6044c6e2403981d2348c01c889f00ca37a40008d41008e015c034824900c636bc12c82531b8a361c1a0907e80c700046a0804700ae227c01c8069049201946f480e91a46058442a82271bca018c68180ef08de37bc1cb807880c701946f480e91a46058444c8803112a228401c809f1bc2018c07a8a3319bd027e2fe85fb013d03a644a8823000224446a0409f897a10ca03cc2c91b39019600b8d6d113e20840008d4100ca06fc691406f81be065c66f4065912a005c6b680651ab2005c6b68899119e215445e88390002350402b86870cfa1cd40cb8cdf0bae127419d85950b224504463941480cb208c00089391a81018e44f889d0002350402380570bf617e42308d3d049201a406e80e91a0636bc60d8e3d00de099c6f78d9d1b8a2a0c6c340538bd615c2022c0011a8217ec229845108aa11246f48de51bde37840b280fb11d2058c8298d9d1b8a184c6c34017913e20840008d41002e4a846914017912a00e4003c0011a82011c2ff85fd033a064466f8d59011a041c3ef400180ae17f42fc80011bba014c6f680071bc215146f484530836215445e85c90ac9001e00380171a4606e468180531bda06c46ac80011bba17f4224801301ae0c0200bc0011bba17f401c80070362356408181b91a0601142ff80930fbe225418c8de9002e22ac2fd8545173e3782029c1bd000f35b40008ddd0bf6001c6f6854103a607242a68de91a0635646f0845301b20edc449948e800f001c2e68d6c800f014c6ac81c51a0600046ee80071bd2114c6b68057028e215441c968480a700046ee80071bd2114c6b680531a46051c95e809e80a700046ee80071bd2114c2fe85fb0bf2014c68181d11bb2018c6f083b71146215420d40639ada332c83c80c708e20ccc098405380a637b40008ddd000e37a42298d6d0072015c66585ff0bfa17e402280d920f20c8c06380131bc215442a584710bbe0ccc6c38dc504aa08b2029c0011bba001c6f4845300ae17ec2a685651bc222ec45083b6800f35b40008ddd0bfa17ec2fc85410a8a37b46f08449076e228c4498855101e235c20c8491000e35640298d032906378425b84bb1bca339c2f48df280a7036479f40078002377422485fb076e224c6b681c51a06130c3974001800e36bc00081b1038e014a000c0071b5e00046f681bd03aa014e0a28d6c800335640008de500a637a422b85cf00c6378403281b91a06130431887e080cb35640008de500a637a42e78457000e36bc07480571ada01940e88d030982024c0618d25101d01960a28dae80c700046f280531bd2173c22b80570bfa526c45088bb0ac9014e0038daf1996014c6b680651ab2018c69184cd047101960008de50bfa07240e28ded0a8a340c6f0944b102a01e2031c0531ada001c6d78063012608ba031c10300a635b401a80011bca015c2ff85fd00ca340c0e98ded00b620dc3ef804b00c501960008de5000e) (ReplayFast.packedGroup 6 0x3b9c0ce8e51093a002c46a8fce8017023408385772831002600180071dce00240c88f0d020e002c2e385eb0bc23f2c7e780110a863f2425d948511ae23644498827116e512c096840700ba561c24894368023000c00481911e1a119c00585e11f9e15dc0038ee70bd63f2c08383b5033a1244728808d01c622fa005c8e50013000c009800700123f3c7e680031dce06443818f0c801300247288fcd0006002c0038ee7020e53d441488110006070486e8e92801706447864009833a000e0038ee71e56000c78680090b8e0054a2440099e5600240058fcc800700247e68f2b0006002e2eb800e80073cac2e38003000e3b9c0e68e93032e441c72840099e56002400a85c7000e3b9ca248f0d032e000c00485dd1f963cac00a85c71ca206ac0038ee7028607ac41c9129291a07347494009801e058479585d9008d000e7958fcf0b9a003c0038ee71e56050c00a81eb107244a441b882300120584a2482df27463c3407f8003001600440cb85f51ca250d45068fc70922561c0938e9b2a360c8c24894551f92589482286092b0e00b441c88431076001c2ae877f002e009c95c82191fa251847a8402786aa092411982471ed900262f98fcd1e563f3c0038ee7028604840048fcb29ea24e40058f0d032e394419d80df1072283477891290922127422d802701523f1c7e894291c6a0b8200ac0e7006a3f2a003c04d1f9e001c79580151f9a1744022401582b600540038f2b009a3f3c02285d3008f2d247e54045801e005600a804d000e17d200ac007009a17cc0038f2b006a171c00a80071e5637dc0a781491f5a133475f4015802a001c795804d1f9e07ac41b880b109616842bb8f0d038a03147494015809a3f3c00a80450a8a3f242618e93038a011a022c007008a01342f94047800e06a2022c0071e5601347e780398b9a003a01acdf701ca037c06c8f891ca23a4c0228046802b0054003804d11a2001c0268fcf1bee15147e484c31d26074426686a4802b001c795804d0b9a3f3a003c1b11e1a01347e78577000e3f342e4903303e204f40dd8b931f8a1f2464883df29522f82009c19d1ca1001e02b846b1a1a03ec09e81b11e1a151c2a28157009a3f3c0dc81bb1d263f1402980071d7e40cc2bb80391f8a3f247d68049043638f49b28fd11eda0d5c3148b94800f3a4c04980fb08d63f2408c8007000a036c0608013101e113c40d8fd102c609ac7d6829f1ea1001e7e4826d0436390471e800726ca3eb47e88f6d22ee0d5c57e4013806a3a4c04982490096030c009880f002a1fdc0a58fad04e2098c7e888531ed9015e0d88f0d0a8a3f240268fcf1f96112c25d81b91d261be446c948480a701347e784c30a8a3f22026c1bd009a056402b8ebf0a823f342a68fc9089a012c795815100a607240ea8f0d1f8a3bc408183f9231e3e2402f806d1f8e3f4404d89250cae159a02bc54f0a9237dc08583430099014e06c81d31d2501360ea86a480930fd4002403984d200e2023c04901a6496436383ef1f92011c002809905663d4412980eb0a32401428d80531f8d012692c8281008e00140758df7057212cc0248fc7009a3f4464b825b07de401428d8fc900a73f342e381f11e5603940a88620809b011c00280eb08da09acb5681c321b2171c795813f01ca0fec0f58fad1072057c0ac88191d7e06fc773404988ca146464b84d50c3650ba023d259052602640758df71ebe0a8c1578f510966392417b82c91fa214641f78f6d1f8e3f240fd94db250e4b8a022c4a109521252021c0d703823a4a01ccf5104c63db40fd804904e23f440428043000a00dc0c8819d1e1a3944170808d06ea200c3ff88451202536c29f83231f8e182483c8ee7020e1f7c20384268057081c71a84e522a9009e22684531f92102c7e340198812112420b4017843a163463e400784ce0132000c0011a82001c6918101002e37a4a7a8825000235040038cad1a45005e0038019002e06ba00cc0191a06005c66f80011a82015c0d98d590382179c6f640198bfa17fc0008d41000e348c0808063008e005c66f808b0089005e0038d230002350400b88ab0455005e00b8ddd00a653046f09477004e00646f7844f0071006602980171bba524c14980f7000e348c0008d4124b6361c00c8847103a04741928dc502ce07f200cc0071a4617fc2fc853f25de36746138dc4800f001c0b0806500a5001e6f48019000e337a00cc053002e37740008d41298206740cb8de11ada356422680b30071001e02980171bba029c0338d87000e09a400c4007814e019c6c38069002e37740008d41199617fc2fd8dc50056001c6f792970c3600b4207840b06725afc6668de108520bcc22680391aca22a46ce88512549001e031805701f2054c2eb88f1000e35b2015c063002e37740008d41008e17fc2fe802b01fe043494b8d591bde02343f3815280d3014c00b8ddd1996092400c8dc504ba09641278def1b5e367494b802b059500660af92d9021a00640d54067802e3774029846500ce094c12a8daf1b8a03f415a406780d2175c6b6819100ce3562034c05700d237bc22d80f91b8a01bc460856480df018c00b8ddd00a611940008d41008e015c8748dc701aa0ad46d7406980c6014c00b8ddd0002350402385ff0bfa17ec0348dc500de35b407d815d0322392c6ac8d9d020e0234ae7861280df)) (q (ReplayFast.packedGroup 6 0x1a6ca01832881531f4c004802919020bb405440f180121f4c64080c700520d243d385c701e203d454e80a9ab86035c05440f58db24abc14240f187b61b6413b8d8b044a1ee4249814d24ee4c5c019890513d6307c20083fd08f64284328865301be3cca063c0290fa6002464086d90b8e26141a4804505da031c07883db04ee03ce11287b9092649dc98b890508020ff423d95d1214103c600490f117b503ae5b3849316e1031e02280090fa63204063818f077205f45cc8dfd05b9031e02280090fa632044c2903717ca32541ed84930fe208d460a40ad80522b32054c0a3157d01160148acd001300a402287d3015200240568aa7130a2b1c3b783b915360e241ee922d15c6031c54880eb0c825a7448d900d10e2428c84286e10462430c55e40eb87ba0e249168ae30ede03ac49e90a30dc2482c55e40eb87ba0e249168ae310ea5b6c84240c7a0de2a9a056c7d3001201144b5896901522614563876f2c420d841ed821115362a4418880c70f621aac05682fb198a2654851404581522614004804500520f6c4a3893f22a62b1c327875d069218441058b5706fe07e45478db30505011601480a9130a00243b78793158e0d243278045018e537c3d8868f01d60c44b38867906962a84872890905f60fb42cb85a917ae078c55140eb81d641bc54b40eb87120f745ab4045815226140048ac701d601141ee90f101f903ae05483b901e502a61e8802900121f4c054962106c22b2c54783db128e24f446e838f0ebe07e407895d70c824acc56440a980121f4c07583cb015103ae07583cb005203ce0048a8b071e1d7c3a88b5b07ae03d41a680f92a9503ae1e587a70f4a002407e80f32a6e24f41ee838f16ae557c07540fd80522a5a079c029151503c61ed8947127a21ac36c838f03f2179432d865913460bbc15d40a980522a9a022d2f90eae2d5a004c009079643c4004c7d3008a0024b10834680133f8407e83d7125202a407e86b30db203cc022800915e630a45c389850e4a0402004c0a901fa1acc17686d901e6011406380ff0d2e1ec4004893f11c603c437e864f170d03fe07e804501e61acc07f8101927e0022054c0fd07ae1acc079804504e603fc49f83bb001343942cb83d70ede1e4c47d800901522d7a07fc0fd07ae1acc17686d901e6011414987d311c61bf4ab886410c9e2e1c364909f13d22f5c07f92ad26cd03fe377954325d103f617680f3008a251c97c8943170e1fbc36483fd071e27a49568af281e70114b10836107b609dc07986d905da251c97c893f170e03c44c240f387b61a2413b962106c20ea4022876f0fa603cc851893f1276407447e8aff255a565c355835103ee357c5bd85b7172d03ce3e9962106c2011436e86e1174e033c5bd406b84320a5a022d62f00d61f4c5ec804505f601ac3e980f3014631240fb9597184503ce1ed90c512764074ae18902808b58bc03587d301e60fb40f88045161a0f6c862893b203a56b4481404581e658bc0358293071e4bec02280fb87b62212022c7d317da011432080fa808b1d7c1c786dd1c0e028c02240fb8ece1b241f686270c3a427c9b3820120ea2642079d62f00d61f4c2e380f300862d3a079c38f0ebe03cc5eb92b321a619045e480450dc2381a079c75f071e1dbc1ed8f3915ce0e4c14e8345262603940a8845b0c820834a3992b314e501ae0358985079601ac4c286b305da1b643b780f3128e395449f86410c8e03c413b832e81e71acc17683d707b603cc07ac04317ad03ce07d957080d71acc3b7806b062203cc327803f058a2422079c0f300d61acc17686d90ede1e4c07a80fd128e395449f893b12862174471901d0fde428427480671b1609dc39b80e1014e11cc7a689e281fb0f6cacb8bba81eb124c07a83d705f6019c5eb803f01f7242447683350c5a03e62168231132103d624986b305da1dbc0338e5481e759c4035d62f0d660bb436c876f2c4203cc035838f0ebe4ca42f283db00cd03ce614864f044a2c1a035cb0b00d61c72078c6b30e3503be5ab92f926122d541c8836e81d700a456340e9a22a1eea06dd6210fa9036613b847b0f264c3439b910112761a3205ec7550636045405e40d78dc23b5206ad6211909032e3c1850e818b1b6c85040c39bc63e8c1fc8f7881832aec2f8409981320b6416a85688167031c0d240ad8c824acc56f40a9819e1bd40f18bd6813f090c5ae8cb080cf190428f832e80a7019c029823d1a7902767a78f590f0a3d6a04dcbe70b322f3a045cb6316ca166c5b5408598d23d0c628407996f241745ce8599170101be3ed800280db1afc77b4043808659a48018289051a0c7468d40698c821b842cf8e0680cf1e0c7ae40658da60ab2031c58d0275017e2c6821c80bb1b14233846f0955015e5e68c8a80a71e0c848404d8886032ca6b404b87aa000a024c3dd06bd011e1ef8dcc808b24b45f1404387da091201ac1f10d3100b6063810e804f0c6c29040258f3a061200ac0250495004e8958c8a8017166c3c640098b3e1982003c46f0a11000e0018ebf000e501c7734003800606440048fc700163f3422980071dce3c341d8800b1f9a004c2e48fce8027001c7738f0d020e002c0048fc700060674728808d1f9a001c77394f5104a44a4021943480170024005846b0006067437d8011a04a04ea005c00303223c340048fc7000e) (q (ReplayFast.packedGroup 6 0x2ac10e406b815240d4004806b2b2e01de10e807f027501ae061806b21e62c1a035c0b707b601ac03b40b784ee1b643dc822510ae190405b40c38db2022c13b87b907b608943f888570c8202dc019408ba1e6022a05ed621194102de16b909e80a30fb42ad824100a205ec06690408157002403f409f89e6131c262809f291d0246081907b0235023e6f180c307ee0fec7c1408b97b6008458340458f2e1b6c13b804480eb09dc3cb86db09e60bb485086b3120e243c80e88590e6e1fbc48183ad2a9211d423c847d08020c3c18696030a1901ae17692f90d661b6413b8d8b044a124c93b931726821fc4048865307fa201c200403b8d660bb43bb83dd1caa1b64a9b893f11c6428422c89430fde24f443a885d2a2247cc01d8d5b00ea1004395827904ea0e1c1c280e706ce1fcc8948843015601aa019c07700661bdc06d800280ef002401987b300df1bdc03740338db202dc0478033170e5444b598b4b07962c2a019c0c701160bb435986d9017a362c11287b9092649dc98b80330c8224141fe840101224acc850812b01ce053c0558459100644a482392b900ee20e452e805b0c5d02f605e8293011e032a063c08f05260f745c380c7019754ec1ea40c787b602f604783cb161600845f7408f87a202f405b808f128e330205ec0b707b60f0c5f8408f92861fbc49d901d127e238c42e80b707a20f0c53480e117e100ee17686b30db21e4c01d80752a6e1ddc1ee8387127e24f48dc885d11c621d4393872b1ab65524850836701c636e40479047258502de17686d9016e2e1c01d8fe100ea54dc1ee8385070e24fc4a188e30fde299453190a10452100205bcd972a762f52045c27717aa0f0c1399541170e3f8416e403d87be52fc80f88f8804358843af80b70ede00a41c78021060e3ce457383db068a4cb4b27820b10ce222c48d832907fa5a7408280e504b61904a779403213e20742e8886315a60bc45ab8ac6804300a401090f31549008687980bd016e40d4004803d01162d8418283dd0b0224f443588750041022e5bb8c18807b02dc05e838f206a002401e808b060a0f740678bd70dba43145d0893d280e21ac076403d817a02dc1c7876f0ebe2d8418283dd23de1604074893d05d60ba4435887511ba03b466c803d2d3902f605b876f2c5e031c05e92fe818f002481a80b72c5e031c1c7875f0196381c98186dd0dc22f5c86992b3178e198c5e440cbac5e0fb401483230c822f5409e909f04be4d9c8da855a818f028c0058c18817b1904322832e816f031c05b8029064602f465f8783027a010c1f68c7f0ee25a74320909f26ce097cb1840c7a1e640d410e80b7123a21a40638bdf0cfe082c84f8797203a246c014875f001246ac9928ad118fe09dc2fd8771076615e43fd40c7860e02f68798bde816f40d4191802f043902a6004800e80cf1dc403340099026002201fcfc10aee3c2a004c03f001207c42d885f4807f43cc01480a9007e1e8405b803f01962f5405e84e901e2031c288850701962f6c23b80a90e7a2f042cf86e10ef22c1c552893f071e0df445692fb0c8213145eb842d236d032e06385070a2202a405e803f07b6032c59a80eb01de2acc60086b90dc20362077cacd03ee30da075cc1f158e07dc62340cb818e141c28886f7007e032c563813b03ee30c2065c0a907b604ec06593ab03ee2c72065c95f12b6084454740c7815202f401f85c701961b3c01780c701d60f6c0a6895f158e256c54780ef159903c600487ad079600fc05e80a91e2e00243d486d12016032e274813b005e031c06580eb960e2f6c5ea8c291549032e1ed8493158e4c2456640c785f2320205ec009211a0872054c009207900fe8d580098fa6002406a90f3007e0024b10802901520dfc1c78cc915a22ce417683d12ade36cc63b820b053102a6054803f0eba0024b10958f247102a601490f3007e0024b108cc915a21acc17680bd00ce02a205ed6210ee202a60218c7e812b58845ef40678c8e0a1a022d68b0e6e241a01fd52d0013032c05484b70fa6002464080450d660bb404a80c70f4e1e9401486d907a22cd4a888b6701d60f5c05e893f11c6428401f84e9063e019c24283c926564d9c11d40bd817a010c5f2894117ad03ae4e689cb0b8e037c8e380bd17c9037e17686d9127e250c47187ef214257dc01f40cb8796031a054c0c70796002404a8bcb001202544e689cb008a1f4c64085c701522f5c06583dd01462d9a065c7750d660bb436c90c51122395449f89430222192c47187ef214257d41fe40a9aada011406387d30012320486980eb2a220a1204ac0090fa632040638029012a2b341ed87a70db209dc3dc8493029a1c9493b8857120a27ac44180e0812b0f6c06387a70fa6002464086d901e2025413b8d8b044a1ee424996b3029a49dc019885713d6307c20083fd23121944329814f01be21e204ac0f1015200a43e9800919020d241ed80c70f4e1b6456a80cb153a1ddc9a08b1b008e3954139890502d6420c27086ff0dde42ac2418094819700a400480a915aa03c43e98c8106920f6c06387a501ea395432092b3210502f699f85a7017a032a07ac77515ca47e499f85a7017903c6014800901521f4c64082ed11f62b52054c3db018e00a43e980091902171c07882ef05da2b1c0548a9d06122c6c023886702da0f4459a82a10eca) (ReplayFast.packedGroup 6 0xf9c07e403187e60f5c01880490e620fb40628005031e0b3402c80a109d203640788137021e043403a84f5129a03e407a81e513a64ef468540d989d2016406c80e32412038403b40e38db25acc0a340e18db2485c2cb87bd127e24ec4a1885d11c640743f780e081b313a406c84f309ea038c07485c1242d028608880a10db21acc37f87b9120903161f9803107da0bb4050404980920bb401883f3022201242e3803107ae031408d86d904ee1acc079411b8db209dc9a083ed023d031636c82770d6616ac0bf858308e649ca024c21b00620fcc02440a1953201261b0811a80630fcc1eb804901421b6401883ed050502861f682ed014101261f9804902f1011651a8a3108020ff4022821d0b1a04ec062956d02c903160a786db018a574c0958228808b05fc99a85ab0b6e160c09d8c3b08e60112024c6d907ae00c410d86d900621abc3bb93590612395449f893d1286238c43a87ef0dfe0d9c4ad804908020ff41c3822884370fb454c415987b61d1a034c6f702b100d6034803481131bdc044417782ee00d201ec03d0069059e0b38034816702cc01a409b813600d20f4c1e90069017602e80348433094401a42179d9600d2108cf690069083616180348417443401a4083810600d209cc1390069081e1588034840b0aa401a42038dee401200dc01b0069080618a803483ff0aac01a41fdaa1200d20fdcc970069015602a8034828b051401a41f9aa1e00d20fbd6110069021e04380348103020401a41f3ac6a00d20f5d5cd0069078e9a7803480e701cc01a41dfa2fe00d20e8d10f0069071e331803481b71bdc06d41c38cd200d20dfc667006906be3888034835b1c3c01a41a58e1200d20cec7050069064e374803483231b1401a418f8dee19c20c6c2f70069062e2888034830b141c01a4127aa06049a0bdc0df26b10596b108c3a80bb11ac02e415fac4204420a8c15f02a100b6271802c81ab0f7434d402787da009a05bc3dd2ddd00d605b8c35030a00d405b8c352c42028c30040b781aa0614b10818b190a02dc0bd859f0b1a02dc0be81f1159648440c69109078e545c5b783d703522c640b281190ec621bc0aa40d5830a062c5ec80d502f6063c1ed91c6831f05ec05b859f12762b2c1ed887f143a05ac03196051665062e06a86e102f6167c05b86bd293e32020c2c17b016e060e2c5800e82f708740bd9621056e0d54300417b843a14b405b817b17163214299953b16662f641ed88fb24d60574007859d186905ee2de8b8a82df16c40f8805187da01420acc15901b61f12028c3112cc204f43c1855b00a2098c1cd81e10aba155c0648d3c81670f9c0bd817d21921d2cb37879f0eaa06b40c381f10b6205bc0ef9259016505ee15b81ad00ed025e0468097053505de37385050d52380a0b7c13303b905461348e3081a305440f580d1107905b62cf877882cf540c034409daa762e646aa933919361b840678c3e811332141ca9089126221ac5c88089167205543c880db1ba6322449888dd1256171c1c191ed1712116c08291428113036c00183cd072a027406d80030112433c1e18bb0813b0c8c84489350fde24c446e80db0006575c8f691fb168a19042af816701120bb4002840503ca17dcaa7826704c202749678f6682cf0f0430c82a4811358845684069ac422b44566875b00d207c4044893111ba24ac80688fb043a1dbcb7280630a221dbc2d8813d0f060fb42f8855f0f1640441bf933107c604e4546408991f608740349013011207c428895c70eb63b3c288901322f62ac40518ab9035a167c552815715ce23743b7848502ce2a3a034ca9907ba4944acd82e72c420d841c488fb043a1d6c3748063035a55b40a280691545059e0f885b102de17c4320842e82cb24d44a1901a81370bfc892400b8016026a0b1c58b0439057650e893b1f8643fc80d4127a0422cd2059c1a7035602cc09341598e9605f41f441578ede24c449e91bf2829055618295ec80af04fc00140098012015a00bc009002d054e0048320829b0024294414b801241420a3c00916fd0516004940882830024651413f80121f5a06dc00901b504de0048a8482630024516412d80122eaa090c00916d1047e0048b9a823b0024594411b80122bb208bc009189d04560048bf68227002464f41118012322a087c009196d04360048bb282170024663410180122eba07fc009189903f60048bfa81f3002462940f5801230aa078c00915e103be00483d481db002458040eb80122cfa074c0091569038e0048ac081b3002456d40cd80122aa2065c009190d031e0048b8e8187002463a40b78012320a056c00918f902ae0048b3681530024567409f80122f72045c009187101fe0048a28809b0134035d6211671013659a836d15ed012e02682e32186482c09985f104ca09fa01ec5070306430c22185ad0579004e00480128053002402540218ec60c1c3c740098012003c03580212b2e0afa010c03d015a00a40108a8e80d740d410e404f84860bbc04f403d807a565c81a800900ed00f601e962116720084644403d815240d410e859b009e022c1ed803d04ee01ac57b8b35243224ec80e83ad0e560c0c03f8b310dba0fb484c837f1ed6175c807407f815240d410e859b009e022c035803d00862bda035d035043a166c01e802101f62e340218c7a809f01acacb804f206a)))) (q (q (ReplayFast.packedGroup 6 0x6740124049ac4202943ce800f027e342c05f8003009236943aa807103fa082a038c0031d5e06940d6857f005238cc0414049891e120c02481fe80df15040ec40698232014c0d34067ac420464029813f03aa3b440d380639d9a040c08c912f001e17642eb8ef31dea3cc407b93731dd61244972853d1ddd014eb1081bd038207b409f8003206e014c0338e6b1cce1b340318e9e80cf5884001813f03da06dc0de806700d23aa40378ef500ae0684030406fac42040c049813f001e533440b881d105e20140b98f4b00ae068471d4069ac42000c09f81ed036e06f40338093001e041c02b81a100d201bc99e94f5104a44a43668f4b1c7101bea038ec680d307b4030c06100ed019e7668ead0d9a3c54031c57100ba01da029d62100a3067c02b404fa25220c47a5817480972d7c3bc8b66808f588409f8e94807703bc7d44011896a0042018ca93073e3c9c2eb8fbc804f000c059401585024e0409a40038006009c00a80ab011600c404f8069022259bca9d80a92a22031a018c15f060e1b6c03f83db0062003c2ce96d7036a0ebc49d8943115a238c80e87ef1bbe079c340868b009d00c61ed85c711f607c410e847b0b3e035c8e3816b127a21d401895bb018d00c61ed81b5115a1ddc06a921510c2512200ac003004e02acb1081110db200540f885b3009602b43ba8031015259bc04f830707b63724938816b10ea034c05181db043e031a018d51101f6031ca9d809e802b588400a82930e62003c00181110db2009c055966f013e0c1c06980a30062031c09d838126820354023858904fa2e8200ac731004e000c01480a9002a43c2013c0030076022cb1080270146002201dc003004e027c098807f007602a4028821d11f6003c03a83db02bd0146013809f04ee1acc23d931702bd00ee001802700760116b108008807700ec299821c80770c440018027013e588408883db238e24fc471966106fe032c5ab80c300e201f4466813a80071abc81b962100061b6c01d9089126624ac471900d00a6009c0319537043a162cb7283cf008a1dd45b0805117ad018eb108053004e00ec844893311c6000c357806302de3322031c06f001e0f3487a824280a740dc10e818300a6588481b821d1672018c001803b211224ac821893311c607c41aa8a310db61abca9d813d0b622f7cad38ad107da01440ee8c7f00ce3222031d037043a060c02996212aa60e7c0444053a06e000c01d8053211224ac806953700c6024431c815917310246001803b211224ac8069537206e014cb3790f11532036c00a4063a01a5494b724053a11224ac806953b00a60f3c0b68bda80a754ec844892b201a24cc47188ef0d5e014c0218bd721ee10545f24053a11224cc47186db0d5e0f6c5f587a304e643f436f4051850243f201dd6210ec601442c5803b00a601145838b391b2e2a3a022c045001d014e01d800300a2162c312800f00c61d84b02807102d65bdc06b8326807759bc01380510ec61d84b10858d16722a3c01d953b15ed000e0018051a06e0872001c1830142588461d81830b62060c02883ed03e256ac0c180910502014405183ed03e204f40b780db03c2000c2f980c9033615bc2b680530bea0a447218a090405014604880510306028404b816b17822dd46fd858d0276581458e40979782011c5ba409180a2060c04b816b013a0284048804717810286ab68062813b028c04e4097830607c4add8096813b2f046cb8ab8812f01440c19621008a01440c181f10b8e03bc0d480970b6641e46cf40978db21abc04895370eee0f7449e91b910ea1cac3b18367151a260406f40919532365c5af4051830607c40be966f2af24874afc90f101b600540288a8c804f545c013405194462a62018c0bb209a1392013c0312441001e0f883ed027a078406495ab00a21e0cb6280030052009c0fd81f7000e33e2033c16b04f5016609d805f0195008e0e181bf004501260d38eaf2ae900de7918ed92d0900ce2eb8e9e800f15bc0034015852600a4a9d805905260bb4002818f233200a403483a9152605f4785801507ba3224088877315260bb435981270c4a24cc498893510ba21ac46e87ef080a26b404b809102aa2ce200ac29305da00140c79199152600a402c817d219206247a78f0b1ba6005454983d7006e04040768cb5009200ca01bc6d9006e0a4c014817d21920c0c54982ed000a063c8cc8f0b1ba6375c35981270c4a4d344988257014a019c59a8af90ede02c4a4f40678db252c417689350fde1014073892b201a4d3422c86b30e46052403389af013a162ca39406781ce1b643b7949f229a173c5d4401582fa4324181874507ae0a3c0c38a9300d20bb41d483e11606322408688870426049c42f872310622e1c4998bad02061bbc0678171002a2e0413c8b730db631e202cc29305da00140c7919900520f9c5498fb080930a4c001951105da001401486b30db205f486487450e96062454981010ebe1dbc99480670c8204b4ab091b6808b05bc2e38045154a270c5ef89bf2a5e05ec5b04045808a365c0ac8acc808b01140b7952e808b2b4417686af0a2a223448380448063012401883f307ae0f9c1f68bdf0fda1d1c8f98b66805b034c37a84df0a8600b2024c03107e6036c1f38049019a0f5c1f681210d660bb43bb8e550c82001416782c723e22f5c32381148093) (ReplayFast.packedGroup 6 0x2e42d6813903e232a4a2d856f0419004600280030d76028c2db86410646004401e819512564034013858d001a291c05e4011800a000c084803d0049003e2e380048017057c37086dd00450016008800f000a012c0b14005800a028c018802f0096003c0af800b003100be002802f008a000c00785c102ee013c09285711a09013e09e83550b820c8c025815f001e002c0364045aaf20112017c00f009600142e08003005e08740ef82be809716dc00240418006012400b81271256410c80680b3009605b40208b05297e365457a8043164901060018049002e1dbc0f881850b66028c54985f10abe0102025c0030166012400b81271256410c58494bf05822be40518b1e8093000c059809f002e012c075804703e2057c05183ed00920472025c15f07b6171c183804b0ede1d7c79c838f265a593c433888b06520ff408280e52805012e023811302be07c405183ed022e0126ad680d6808f009c02240398006039c0684017802e009c0b78044805b000c0f94017843a005c0b795790051005e001802d002e00d2016c0030166000c0f885b10072011c02581850059011e00183db0a2a24ec90c829302ce24ac8218577120500e63f691c102de24ac8069043009e00e40b689b90092011a027c6bd00962d9c1ee87ed218e0a2a025cbdb058230da024d503126a1fbc49888dd0eb626ec5af959b016e47ec8f682eb05d20d72023c581126e012a01cc00303e206142d9802d805a17c2019c75b05ea404a011c04301fd005e001801703d604ea00bc017206e124403b4017a06e59bc1e68039007e334481b8003007259bc01f83110066005c1e6822100e607a4140809b004500fe02f8044806700cc81b966f000600e402f815f09220f3404081530d6e1dd402c809f0c8a0f6c66290c48073000c02a813a806740dc019813b00be000cb3783cd008a33441108073042d00ce001805480631704002402f83e2034c0024013ac42004a006d621001900aeb10802e805358846644025ac42083a00fd62102890076b1081408023588409f4009ac4231fa002d621027e00140048011003a04ec03b849d09364b147f58e9b1ff10076b10800526b6124409f80110012029c00e80610266058477b94071d910076b108005002204fc0078ffd1a0a58840088009000a04fc00e81b91dee1b340288ec8803b1a4c7504019873e0092008d6210022003c81b821d0b32162c07c4011a06e003c005c59b04390026b108005027e003c0048011003a3cf47228bff1a0a3b4407b937326b6021400c83232af232740058eb106c2065c43d8078803358840078005027e34145ff80f726e602ec00f802902fa006200ed621000a04fc00781ed006239842e485cb003a397a008d621000a04fc007801103de06ec0d8802b244200cc0188e531c7e17242e585771cbe39749b9935b027a0032018d621006100ceb10813f006500aeb108011000a04fc01580339cc200c60d08056805700440d8967b2c4206c4002813f027a16fc1cf803f04390046b108005027e003c5ff88811a0900260088008803b2d2472e4009ac420794002813f001e2ffc682846b00123cc49bf80b5007238ac77b85450a76104c09e8547003a3d14012ca931f810046b10800f027e0014008805703360022008d62102520794002813f001e015c0088019ac4200140ed81dd027e003c5ff8d05034e339c05d83e70296026419182088023068c004c5cd1cc10016b1085b9002214dc0028009027e000c007807702c601748d19407019634cc75e838f071202ac15380c6802358840088009000a04fc007940720e50046b10800900a604fc758940700090026b1080112c42014c00280090032049409f80032af2165c0078e45004a15cc2c5807700c2027c088808b0196342c79d836107b61dbc23d85630ac213a4041812f115e09244d440258b72087200cd621027e003c00f8e45004a066400c8efd1e4e041c0468a9306aa33744129129106205c40b983a90b1200a414980ae804b588409f8003035634540e781cd03a200a200fd62100210026b1080090023068c02b4009ac4204fc00f805303560064004800f002200cc0eb80248033000c19e8d83073e278400c81fd2a8100962eb8ec48033000c19e8d8302a2278410880288023588409f88e502c22d240084009ac42007c002812900a604fc00780bf03b200241d483e52af20e7c5498f0b1c9e041c027946a801316e4b10813f000a007c0048143001e38fc2eb8939132e397c41285890a7a239442a8e590032395a004d621027e0024092800f0bae01dc0308491140a3c5200fd6210332015a004cdf100510016b108053027e001400481c91da2007c7544009ac42001409f80091d52014c768801f801e17642eb8ef3042a3bd2004c05303a60754037962103aa04fc007813d0a9e00c46a7801f2a5d001600480252c4204fc0e980531cf20754023813d02660fe41fb80052ad23a42012d621027e002401280531da2018cb10813f0012046402981a7004b07240e68e6a80135884029813f0012073c0e48ed11dd20fe40029621027e014c768800f0bb2175c7798ef505a60fdc7714009ac4202fc08c8053027e003c03381d900d201bc012821d027a153c2c58031003e0022012d621001e04fc6858003004a021c03d4025ac421e74007813f1a1602fc00180490056)) (q (ReplayFast.packedGroup 5 0x1204091965703f1003e000800b00d5003600080ab0017001400481f502d100260028009206e005a004c001004e0132000c003000a00040058009031607a2005c00511f60124002813b11f6017a000c00511f60004191800c8003002c1dc8003000a012410e8035000a012400e80010006163409d80090326007c1738005204224cc42e86bd0ec607c404a83070f7e09dc0b594b3053500060018005204224ac80689310b1a04ec0c580010ec6002c00483230326007c173800f065e1dd487b85970aea24540f8830301825722007c005204224cc42e86bd0ec60c1c3df827702d60a6c0f894b2801b009c077400b800602cc0078003000a0054008800b06462a4c1cf8009032607a40778fa31f4a004c0f888fb1e4200342c6813b00723e9c0f140158022075c0018323073e2a4c00881cf002a02cc0104015800a003c7818e8903e2075400a8f208023006400d81cb00160c8c549839f0046004483c80270042003c7818f211dba56547d24023800a07c400c81a907ce0086001800b00120c8c0f480ee80370014007800b06462a4c1cf8009004607c40ed907900363c1c7478f2512f23ae200dc0050006003c0f880211cda3c1477d8eab1e120374260814908b2006a010c00f000600940148eb71d7603742608021164d00a6002800f012607c40818029006e15dc7bf40298206024c593880d10621692012c00503e23a347398e65284a003c5d440238006003c005832315260e7c004817d03d203bc01d8e891f563e9426080dd0e92008622c90148033000c002801903e202cc001800b06460e7c00481e901de023a00cc003001e0064005832315260e7c0048021004606cc0e2817d03d20b240778f211f4a0d6476e80e705bd008e0018005001607c40ee85f102b615b41034021804600140018a93073e07c40be81e10be215140ad856d0302081401480ef0d220082011d69100090086549839f1f45006e8a7805a8033000c00d8004802b25bc0a18edc802307c4002400b800600140c5813b11f6009c01f4009801254b4004800b0eee1dd400881010086042a008c027000a23ec10e800b0eea1ddc004801117b60f6c0ae859f1896010c5be400b8012002c013802117b5002e065800980221904004815f1bf2246c806802700160f6c04f400b82be1dbc85186e100160532004c00500060e3c320832300121dbc6fc8033123a246c09d87eb201a062c0b39415238602ec33d869d214606341eb82010029002600288fb043a0c8c0158003000a190447d821d0b1a04ec0e380050006062c004891d0fd607e40b34009ad3a1dc400440118146011c0028003002204ec0c8802d217a) (q (ReplayFast.packedGroup 3 0x140248003000a000400b806a8007000400280030b6207c4003805f0276062c2f880170ada2cd40208035017608141008064800f00142b780090016000c002953b0b62001a005c00300020014005800d0c4a2cd40048011027623ec35d9013125640340078185035e01ac0008003000a1dbc02080352cde4acc00a80130ef100560008b0509622c92009c0010b3e1b845f58b08801f0014000800300162cd400680110276404c4959043201a23ec00481f50be2165c00780410ef224dc01a802704322c12008c001000a000c0058b35001a18940fa818b0be2165c81b8191090a0024007876f02ae010446e80352386) (ReplayFast.packedGroup 0 0x511f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35155 : (runProg 6 (evenMask 217) (s35155,get4 s35155 0) p35155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h46 h64 h78 h79 h87 h96 h106 h107 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35155 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4548,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5660 u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6598 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3593,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4726 u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1903 117),(R (R (R Z5783 u42 42) u106 106) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),(R Z6972 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3809,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1234 u96 96),Z5325,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2059,Z6058,Z2059,Z2059⟩,⟨(R Z2884 u64 64),(R Z7342 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4269,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1395 32),Z5463,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2344 u110 110),Z6350,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z3040 121),(R Z7642 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3420,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z901,(R (R Z4576 u42 42) u106 106),Z901,Z901⟩,⟨Z1750,Z5697,Z1750,Z1750⟩,⟨Z2609,(R Z6669 u64 64),Z2609,Z2609⟩⟩,⟨⟨(R u65 Z212 65),Z3642,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1103,Z5103,Z1103,Z1103⟩,⟨Z1954,(R Z5836 u124 124),Z1954,Z1954⟩,⟨(R u117 Z2747 117),(R Z7035 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3861,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1280 121),Z5366,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2080,Z6126,Z2080,Z2080⟩,⟨Z2910,(R Z7434 u30 30),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4330 u42 42) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5493,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2423 u15 15) u43 43),Z6418,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3158,(R Z7687 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3488,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z954 87),Z4628,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u107 Z1805 107),Z5732,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2666,Z6781,Z2666,Z2666⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3729,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1128,Z5146,Z1128,Z1128⟩,⟨Z1986,(R Z5860 u124 124),Z1986,Z1986⟩,⟨(R u117 Z2780 117),(R Z7144 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3885,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1328,Z5396,Z1328,Z1328⟩,⟨(R u107 Z2222 107),(R Z6193 u30 30),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z2932 121),(R Z7500 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4382 u42 42) u106 106),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1531,(R (R Z5532 u42 42) u106 106),Z1531,Z1531⟩,⟨(R u107 (R u79 Z2445 79) 107),(R Z6490 u64 64),(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,⟨Z3247,(R Z7731 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3547,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1002 68),Z4680,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),(R (R Z5767 u42 42) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2692,(R Z6882 u64 64),Z2692,Z2692⟩⟩,⟨⟨(R u4 Z346 4),Z3776,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u87 Z1179 87),Z5182,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2026,Z5994,Z2026,Z2026⟩,⟨(R u53 Z2820 53),Z7246,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4152 u42 42) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1364,(R (R Z5421 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2259,Z6286,Z2259,Z2259⟩,⟨(R u57 Z2951 57),(R Z7577 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z756 79),Z4488,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R Z1579 u15 15) u23 23),Z5559,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2487,(R Z6541 u30 30),Z2487,Z2487⟩,⟨Z3318,Z7801,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3380,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z859,(R (R Z4562 u42 42) u106 106),Z859,Z859⟩,⟨(R u1 Z1663 1),(R (R Z5667 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6618,Z2560,Z2560⟩⟩,⟨⟨Z175,Z3613,Z175,Z175⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5073,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1911 117),(R (R (R Z5787 u42 42) u106 106) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2732 53),(R Z6982 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3828,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1248 57),Z5332,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2065,Z6074,Z2065,Z2065⟩,⟨Z2895,Z7351,Z2895,Z2895⟩⟩,⟨⟨(R u79 Z638 79),Z4284,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1401 32),(R (R Z5468 u42 42) u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u46 Z2350 46),(R Z6362 u30 30),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3074 u64 64),(R (R Z7651 u30 30) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,(R (R Z4581 u42 42) u106 106),Z913,Z913⟩,⟨(R Z1763 u106 106),(R Z5706 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2623,Z6702,Z2623,Z2623⟩⟩,⟨⟨(R Z249 u14 14),Z3649,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1114,Z5113,Z1114,Z1114⟩,⟨Z1966,Z5841,Z1966,Z1966⟩,⟨(R u117 Z2752 117),(R Z7052 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z493,Z3868,Z493,Z493⟩,⟨(R Z1311 u30 30),Z5371,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u57 Z2100 57),Z6142,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2917 57),(R Z7444 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4350,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1447,(R Z5500 u124 124),Z1447,Z1447⟩,⟨Z2429,(R Z6446 u64 64),Z2429,Z2429⟩,⟨(R Z3205 u110 110),(R Z7694 u30 30),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3495,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R Z4640 u124 124),Z970,Z970⟩,⟨(R u4 Z1822 4),Z5743,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2672,Z6798,Z2672,Z2672⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3735,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u87 Z1161 87),(R (R Z5152 u42 42) u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2004,(R Z5867 u124 124),Z2004,Z2004⟩,⟨(R u117 Z2784 117),(R Z7171 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3950,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1335,(R Z5405 u124 124),Z1335,Z1335⟩,⟨(R u107 Z2228 107),Z6210,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z2937 121),(R Z7512 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4396,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1535,Z5538,Z1535,Z1535⟩,⟨(R u46 Z2455 46),Z6498,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3261,(R (R Z7753 u30 30) u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3564,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z4687,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z5771 u42 42) u106 106) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2699,Z6914,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z353 4),Z3784,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1193 32),Z5186,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2030,Z6010,Z2030,Z2030⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7264 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z595,Z4173,Z595,Z595⟩,⟨Z1369,Z5429,Z1369,Z1369⟩,⟨(R Z2267 u43 43),Z6302,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u121 Z2979 121),(R Z7588 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4502 u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u87 Z1594 87),Z5568,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2497,(R Z6549 u30 30),Z2497,Z2497⟩,⟨Z3327,(R Z7807 u64 64),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3386,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z879,(R (R Z4568 u42 42) u106 106),Z879,Z879⟩,⟨(R u65 Z1698 65),(R (R Z5671 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z6634,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z182 1),Z3619,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u117 Z1069 117),Z5084,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,Z5822,Z1924,Z1924⟩,⟨(R u117 Z2738 117),(R Z6991 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3833,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),Z5352,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2070,Z6094,Z2070,Z2070⟩,⟨Z2902,(R Z7382 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z679 78),(R Z4302 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1409,(R (R Z5472 u42 42) u106 106),Z1409,Z1409⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),Z6382,(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7664,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3443,Z35,Z35⟩,⟨Z917,(R (R Z4585 u42 42) u106 106),Z917,Z917⟩,⟨(R Z1787 u43 43),(R (R Z5711 u42 42) u106 106),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2645,Z6716,Z2645,Z2645⟩⟩,⟨⟨(R Z254 u14 14),Z3689,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1119,Z5132,Z1119,Z1119⟩,⟨(R Z1974 u110 110),Z5845,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2756 53),(R Z7081 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),Z3876,(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1316,(R (R Z5377 u42 42) u106 106),Z1316,Z1316⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6166 u64 64),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2921 57),(R Z7467 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4360 u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1471 u30 30),(R Z5507 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 (R u79 Z2434 79) 107),(R Z6454 u30 30),(R u107 (R u79 Z2434 79) 107),(R u107 (R u79 Z2434 79) 107)⟩,⟨(R Z3209 u110 110),(R Z7704 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3505,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),Z4652,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R Z5751 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2678,(R (R Z6847 u30 30) u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u87 Z323 87),Z3746,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u87 Z1165 87),(R (R Z5156 u42 42) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2009,Z5962,Z2009,Z2009⟩,⟨(R u117 Z2788 117),(R Z7201 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4132,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1339,(R Z5409 u124 124),Z1339,Z1339⟩,⟨(R u107 Z2235 107),Z6234,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 Z2942 121),(R (R Z7530 u30 30) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4416,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u78 Z1545 78),(R (R Z5543 u42 42) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2461,Z6526,Z2461,Z2461⟩,⟨Z3298,(R (R Z7768 u30 30) u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3572,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),Z4694,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1865,(R (R Z5775 u42 42) u106 106),Z1865,Z1865⟩,⟨(R Z2714 u124 124),Z6934,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3793,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1205 u23 23),Z5192,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2034,(R Z6028 u64 64),Z2034,Z2034⟩,⟨(R u117 Z2846 117),Z7280,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4180 u124 124),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1384,(R Z5451 u124 124),Z1384,Z1384⟩,⟨(R (R Z2294 u106 106) u124 124),Z6314,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3001 57),Z7615,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z4514 u42 42) u106 106),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u79 Z1598 79),Z5575,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2502 u110 110),(R Z6562 u30 30),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3341,(R Z7826 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z888,(R (R Z4572 u42 42) u106 106),Z888,Z888⟩,⟨Z1735,Z5692,Z1735,Z1735⟩,⟨Z2601,(R Z6652 u64 64),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z202 65),Z3635,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1098 u30 30),(R (R Z5092 u42 42) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1937,Z5827,Z1937,Z1937⟩,⟨(R u117 Z2742 117),(R Z7021 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z440,Z3854,Z440,Z440⟩,⟨(R u121 Z1274 121),Z5359,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2076,Z6110,Z2076,Z2076⟩,⟨Z2906,(R Z7410 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z684 78),Z4314,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1422,(R Z5485 u124 124),Z1422,Z1422⟩,⟨Z2403,Z6402,Z2403,Z2403⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7675,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3470,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z941,Z4621,Z941,Z941⟩,⟨(R Z1791 u43 43),(R (R Z5715 u42 42) u106 106),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2661,(R Z6747 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z269 78),Z3696,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1124,(R (R Z5138 u42 42) u106 106),Z1124,Z1124⟩,⟨Z1979,(R Z5854 u124 124),Z1979,Z1979⟩,⟨(R u53 Z2760 53),Z7125,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u107 (R u79 Z532 79) 107),Z3881,(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1322,(R (R Z5381 u42 42) u106 106),Z1322,Z1322⟩,⟨(R u107 Z2217 107),Z6178,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z2928 57),(R Z7478 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4377,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1496,Z5525,Z1496,Z1496⟩,⟨(R u107 (R u79 Z2440 79) 107),Z6470,(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,⟨(R Z3233 u64 64),Z7720,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3528,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z987 4),Z4672,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R (R Z5763 u42 42) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2683,(R Z6868 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z339 4),Z3754,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u87 Z1175 87),Z5171,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2013,Z5978,Z2013,Z2013⟩,⟨(R u53 Z2808 53),Z7227,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4148,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1347,(R Z5415 u124 124),Z1347,Z1347⟩,⟨(R u107 Z2239 107),(R Z6253 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,(R Z7560 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4473 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1554 32),(R (R Z5547 u42 42) u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2469 46),(R Z6533 u30 30),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R Z3314 u96 96),(R Z7786 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3585,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1033 53),Z4706,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1883 53),(R (R Z5779 u42 42) u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2718 u124 124),(R Z6945 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z377 68),Z3800,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u87 Z1215 87),Z5319,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2053,Z6042,Z2053,Z2053⟩,⟨Z2878,(R Z7292 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4254,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1391,Z5457,Z1391,Z1391⟩,⟨(R u46 Z2302 46),Z6330,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 Z3036 121),(R Z7633 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z811,Z4536,Z811,Z811⟩,⟨(R u32 Z1614 32),(R Z5585 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6570,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,(R Z7841 u64 64),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4552,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5664 u42 42) u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6602,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3594,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R Z4728 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1905 117),(R (R Z5784 u42 42) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2726 53),Z6976,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3823,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5326,Z1235,Z1235⟩,⟨Z2061,(R Z6061 u30 30),Z2061,Z2061⟩,⟨(R Z2885 u64 64),(R Z7343 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4274 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1398,(R (R Z5465 u42 42) u106 106),Z1398,Z1398⟩,⟨(R Z2345 u110 110),Z6354,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 (R u107 Z3041 107) 121),(R Z7643 u30 30),(R u121 (R u107 Z3041 107) 121),(R u121 (R u107 Z3041 107) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3422,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,(R (R (R Z4578 u42 42) u106 106) u124 124),Z903,Z903⟩,⟨(R Z1760 u106 106),Z5698,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2610,(R Z6670 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z218 65),Z3644,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1105,Z5104,Z1105,Z1105⟩,⟨Z1957,Z5837,Z1957,Z1957⟩,⟨(R u117 Z2748 117),(R Z7036 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3862,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1288,Z5367,Z1288,Z1288⟩,⟨Z2081,(R Z6129 u30 30),Z2081,Z2081⟩,⟨Z2911,Z7438,Z2911,Z2911⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4331 u42 42) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1444 u124 124),Z5494,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R Z2424 u15 15) u43 43),Z6422,(R (R Z2424 u15 15) u43 43),(R (R Z2424 u15 15) u43 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7688 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z88,Z88⟩,⟨(R u87 Z956 87),Z4632,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u107 Z1808 107),(R Z5735 u124 124),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2667,Z6787,Z2667,Z2667⟩⟩,⟨⟨(R Z303 u15 15),Z3730,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u87 Z1157 87),(R (R Z5149 u42 42) u106 106),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1995,(R Z5861 u124 124),Z1995,Z1995⟩,⟨(R u117 Z2781 117),(R Z7157 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3886,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1330,Z5399,Z1330,Z1330⟩,⟨(R u107 Z2223 107),(R Z6194 u30 30),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z2933 121),Z7501,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4383 u42 42) u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u78 Z1532 78),Z5534,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u107 (R u79 Z2446 79) 107),(R Z6492 u64 64),(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,⟨Z3258,(R Z7738 u30 30),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3548,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1004 68),(R Z4681 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R (R Z5768 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2693,(R Z6883 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R u4 Z347 4),Z3778,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u87 Z1180 87),Z5183,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2027,Z5998,Z2027,Z2027⟩,⟨(R u117 Z2833 117),(R Z7247 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4160,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1365,Z5423,Z1365,Z1365⟩,⟨Z2261,(R Z6290 u64 64),Z2261,Z2261⟩,⟨(R u57 Z2953 57),(R Z7578 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z757 79),Z4491,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u87 Z1590 87),Z5562,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2488,(R Z6542 u30 30),Z2488,Z2488⟩,⟨Z3319,(R Z7802 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R Z4563 u42 42) u106 106),Z864,Z864⟩,⟨(R u65 Z1689 65),(R (R Z5668 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2575,Z6622,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z176 1),Z3614,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5074,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1913 117),(R (R Z5788 u42 42) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2735 53),Z6985,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3829,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),Z5334,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2066,Z6078,Z2066,Z2066⟩,⟨Z2897,(R Z7352 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z639 79),Z4288,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1405 32),(R (R Z5469 u42 42) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u46 Z2351 46),Z6366,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3075 u64 64),Z7654,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3428,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z914,(R (R Z4582 u42 42) u106 106),Z914,Z914⟩,⟨(R Z1764 u106 106),Z5707,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2634,(R Z6708 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R Z250 u14 14),Z3651,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1115,Z5114,Z1115,Z1115⟩,⟨(R Z1971 u110 110),Z5842,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2753,Z7057,Z2753,Z2753⟩⟩,⟨⟨(R Z514 u15 15),Z3873,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1312,(R (R Z5374 u42 42) u106 106),Z1312,Z1312⟩,⟨(R u57 Z2102 57),Z6146,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2918 57),(R (R Z7452 u30 30) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4352,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1461,Z5501,Z1461,Z1461⟩,⟨(R u79 Z2431 79),(R Z6448 u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3206,(R Z7695 u30 30),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3498,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),Z4644,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),(R Z5744 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2673,Z6823,Z2673,Z2673⟩⟩,⟨⟨(R u79 Z316 79),Z3739,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u87 Z1162 87),(R (R Z5153 u42 42) u106 106),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2005,(R Z5914 u30 30),Z2005,Z2005⟩,⟨(R u117 Z2785 117),(R Z7172 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3954,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1336,Z5406,Z1336,Z1336⟩,⟨(R u107 Z2230 107),Z6214,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z2938 121),Z7514,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4409 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u78 Z1536 78),(R Z5539 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u46 Z2456 46),Z6502,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3263,(R (R Z7758 u30 30) u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3566,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),Z4688,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),(R (R Z5772 u42 42) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2704,(R Z6916 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z361 68),Z3786,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1196 32),Z5189,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2031,Z6018,Z2031,Z2031⟩,⟨(R u117 Z2843 117),(R Z7271 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z599,Z4175,Z599,Z599⟩,⟨Z1372,Z5430,Z1372,Z1372⟩,⟨(R Z2268 u42 42),Z6306,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2981 121),(R Z7595 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4503 u124 124),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u79 Z1595 79),(R Z5569 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2498,(R Z6550 u30 30),Z2498,Z2498⟩,⟨Z3331,(R Z7816 u64 64),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R (R Z4569 u42 42) u106 106),Z882,Z882⟩,⟨Z1706,Z5680,Z1706,Z1706⟩,⟨Z2585,Z6642,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z186 1),Z3620,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1076,(R Z5085 u124 124),Z1076,Z1076⟩,⟨Z1928,Z5823,Z1928,Z1928⟩,⟨(R u117 Z2739 117),(R (R Z7000 u30 30) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3835,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R (R Z5353 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2071,(R Z6098 u64 64),Z2071,Z2071⟩,⟨Z2903,(R Z7387 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z680 78),Z4308,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1410,Z5481,Z1410,Z1410⟩,⟨(R u46 (R Z2372 u14 14) 46),Z6394,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7666 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3445,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z926,(R (R Z4586 u42 42) u106 106),Z926,Z926⟩,⟨Z1788,(R (R Z5712 u42 42) u106 106),Z1788,Z1788⟩,⟨Z2648,Z6719,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z262 78),Z3690,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1121,(R Z5135 u124 124),Z1121,Z1121⟩,⟨(R Z1975 u110 110),Z5846,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2757 53),Z7115,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u107 (R u79 Z526 79) 107),Z3877,(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨Z1317,(R (R Z5378 u42 42) u106 106),Z1317,Z1317⟩,⟨(R u121 Z2126 121),(R Z6168 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),Z7471,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4364,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1472 u30 30),Z5508,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u79 Z2436 79),Z6458,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3211,Z7712,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3506,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),Z4656,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),Z5752,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2679,(R Z6855 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3749,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u87 Z1167 87),Z5165,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2010,Z5966,Z2010,Z2010⟩,⟨(R u117 Z2789 117),(R Z7217 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4134,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1340,Z5411,Z1340,Z1340⟩,⟨(R u107 Z2236 107),Z6238,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z2943 121),(R Z7538 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4418,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u78 Z1546 78),(R (R Z5544 u42 42) u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2463,(R Z6529 u64 64),Z2463,Z2463⟩,⟨Z3304,(R Z7775 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3574,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1023,Z4695,Z1023,Z1023⟩,⟨Z1871,(R (R (R Z5776 u42 42) u106 106) u124 124),Z1871,Z1871⟩,⟨Z2715,Z6935,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z371 68),Z3795,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u87 Z1209 87),Z5313,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2038,Z6030,Z2038,Z2038⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7282 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4184,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1388,Z5453,Z1388,Z1388⟩,⟨Z2295,Z6318,Z2295,Z2295⟩,⟨(R u57 Z3003 57),(R Z7617 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4516 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5576,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R Z2503 u110 110),(R (R Z6565 u30 30) u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3351,(R Z7831 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,(R (R Z4573 u42 42) u106 106),Z895,Z895⟩,⟨(R Z1736 u42 42),Z5693,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2602,Z6654,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z206 65),Z3637,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1100 u30 30),Z5098,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u46 Z1939 46),(R Z5829 u124 124),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2743 117),Z7024,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3858,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1276 121),Z5362,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2077,Z6114,Z2077,Z2077⟩,⟨Z2907,(R Z7424 u30 30),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z686 78),Z4316,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1423,Z5486,Z1423,Z1423⟩,⟨Z2404,Z6406,Z2404,Z2404⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7677 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3471,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z943 u23 23),Z4623,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u107 Z1796 107),(R (R Z5716 u42 42) u106 106),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2662,(R Z6763 u64 64),Z2662,Z2662⟩⟩,⟨⟨(R u78 Z274 78),Z3725,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1125,Z5141,Z1125,Z1125⟩,⟨Z1982,Z5855,Z1982,Z1982⟩,⟨(R u53 Z2761 53),Z7126,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u107 Z535 107),Z3882,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1325,Z5390,Z1325,Z1325⟩,⟨(R u107 Z2219 107),Z6182,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z2929 57),(R Z7482 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4379,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1497,Z5526,Z1497,Z1497⟩,⟨(R u79 Z2442 79),Z6474,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R Z3234 u64 64),(R Z7722 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3530,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u4 Z989 4),Z4674,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),(R (R Z5764 u42 42) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2684,Z6871,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z340 4),Z3756,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u87 Z1176 87),Z5176,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2021,Z5982,Z2021,Z2021⟩,⟨(R u53 Z2809 53),(R Z7237 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4149 u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1349,(R Z5416 u124 124),Z1349,Z1349⟩,⟨(R u107 Z2240 107),(R Z6254 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u57 Z2947 57),(R Z7566 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4475 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u32 Z1557 32),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2472,(R Z6534 u30 30),Z2472,Z2472⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7790 u64 64),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3586,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1041 53),Z4708,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),(R (R (R Z5780 u42 42) u106 106) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2721 53),(R Z6958 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3801,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u87 Z1218 87),Z5320,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2055,Z6046,Z2055,Z2055⟩,⟨(R Z2880 u64 64),Z7296,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4256,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1392,Z5460,Z1392,Z1392⟩,⟨Z2308,Z6338,Z2308,Z2308⟩,⟨(R u121 (R u107 Z3037 107) 121),Z7637,(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4538,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1623 32),Z5586,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6574,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,(R Z7842 u64 64),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3376,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z849 65),(R (R Z4558 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5665 u42 42) u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6606,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3596,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),Z4729,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1907 117),(R (R Z5785 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),Z6979,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3826,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1239 57),Z5329,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2062,(R Z6062 u30 30),Z2062,Z2062⟩,⟨Z2891,Z7347,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4275 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1399 32),(R (R Z5466 u42 42) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2346 u110 110),Z6358,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3072,(R Z7645 u30 30),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3424,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R (R (R Z4579 u42 42) u106 106) u124 124),Z908,Z908⟩,⟨Z1761,(R Z5699 u124 124),Z1761,Z1761⟩,⟨Z2611,Z6682,Z2611,Z2611⟩⟩,⟨⟨Z225,Z3645,Z225,Z225⟩,⟨Z1110,(R (R Z5105 u42 42) u106 106),Z1110,Z1110⟩,⟨Z1962,Z5838,Z1962,Z1962⟩,⟨(R u117 Z2749 117),Z7038,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3864,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1302,Z5368,Z1302,Z1302⟩,⟨Z2082,(R Z6130 u30 30),Z2082,Z2082⟩,⟨(R u57 Z2914 57),Z7441,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4332 u42 42) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5498,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2425 u15 15),Z6426,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3197,(R Z7691 u30 30),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3491,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z961 87),Z4636,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1814,Z5737,Z1814,Z1814⟩,⟨Z2668,(R Z6792 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3732,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1158 87),(R (R Z5150 u42 42) u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1998,Z5862,Z1998,Z1998⟩,⟨(R u117 Z2782 117),(R Z7162 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z3934 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1331,Z5403,Z1331,Z1331⟩,⟨(R u107 Z2224 107),Z6202,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z2934 121),Z7510,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4384 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1533,Z5535,Z1533,Z1533⟩,⟨(R u79 Z2447 79),(R Z6493 u30 30),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3259,(R (R Z7740 u30 30) u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3550,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),(R Z4683 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),(R (R Z5769 u42 42) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2696,Z6890,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z351 4),Z3780,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1181 87),(R Z5184 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2028,Z6002,Z2028,Z2028⟩,⟨(R u117 Z2834 117),(R Z7248 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4164,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1366,Z5424,Z1366,Z1366⟩,⟨(R (R Z2264 u42 42) u43 43),Z6294,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨(R u57 Z2955 57),Z7586,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z758,Z4494,Z758,Z758⟩,⟨(R u79 Z1591 79),(R Z5563 u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2489,(R Z6545 u30 30),Z2489,Z2489⟩,⟨Z3323,Z7805,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3384,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z875,(R (R Z4564 u42 42) u106 106),Z875,Z875⟩,⟨(R u65 Z1692 65),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z6626 u64 64),Z2576,Z2576⟩⟩,⟨⟨(R u1 Z180 1),Z3615,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5077,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1914 117),Z5817,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),Z6986,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3830,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),Z5336,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2067,Z6082,Z2067,Z2067⟩,⟨Z2899,(R (R Z7361 u30 30) u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z640 79),Z4296,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1406 32),(R (R (R Z5470 u42 42) u106 106) u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u46 Z2356 46),Z6370,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3077 u64 64),Z7657,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3430,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,(R (R Z4583 u42 42) u106 106),Z915,Z915⟩,⟨Z1765,(R (R Z5709 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2635,(R Z6710 u64 64),Z2635,Z2635⟩⟩,⟨⟨Z251,Z3684,Z251,Z251⟩,⟨Z1116,(R (R Z5128 u42 42) u106 106),Z1116,Z1116⟩,⟨(R Z1972 u110 110),Z5843,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2754 53),(R Z7067 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z3874,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R Z1313 u30 30),(R (R Z5375 u42 42) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6150,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2919 57),Z7455,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4354,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1469 u30 30),Z5502,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2432 107),Z6450,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨(R Z3207 u110 110),(R (R Z7696 u30 30) u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3500,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),Z4648,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z5745,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2674,(R Z6828 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3741,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1163 87),(R (R (R Z5154 u42 42) u106 106) u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2007,Z5954,Z2007,Z2007⟩,⟨(R u117 Z2786 117),(R Z7187 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3963 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1337,Z5407,Z1337,Z1337⟩,⟨(R u107 Z2233 107),Z6226,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z2939 121),Z7520,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4411 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u78 Z1543 78),Z5540,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u46 Z2458 46),Z6510,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3292,(R (R Z7762 u30 30) u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3568,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),Z4690,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),(R (R Z5773 u42 42) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2705,Z6921,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z365 68),Z3787,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1197 32),(R Z5190 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2032,Z6022,Z2032,Z2032⟩,⟨(R u117 Z2844 117),Z7275,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z618,Z4176,Z618,Z618⟩,⟨Z1375,(R (R Z5444 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u107 Z2273 107),(R Z6309 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2999,(R (R Z7596 u30 30) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4508,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5573,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2499,(R Z6557 u30 30),Z2499,Z2499⟩,⟨Z3337,Z7821,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,(R (R Z4570 u42 42) u106 106),Z885,Z885⟩,⟨Z1712,(R Z5684 u124 124),Z1712,Z1712⟩,⟨Z2598,Z6646,Z2598,Z2598⟩⟩,⟨⟨(R u1 Z187 1),Z3632,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1088,Z5087,Z1088,Z1088⟩,⟨(R u46 Z1929 46),(R Z5825 u124 124),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2740 117),(R Z7008 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3837,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5356,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2072,(R Z6100 u64 64),Z2072,Z2072⟩,⟨Z2904,(R Z7391 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z681 78),Z4310,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1412 32),Z5483,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u46 (R (R Z2374 u14 14) u42 42) 46),(R Z6398 u64 64),(R u46 (R (R Z2374 u14 14) u42 42) 46),(R u46 (R (R Z2374 u14 14) u42 42) 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7670,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3446,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z938 u23 23),(R (R Z4587 u42 42) u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1789 u43 43),(R (R Z5713 u42 42) u106 106),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2649,Z6725,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z263 78),Z3691,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1122,Z5136,Z1122,Z1122⟩,⟨(R Z1976 u110 110),Z5848,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2758 53),(R Z7117 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u107 Z529 107),Z3879,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1319,(R (R (R Z5379 u42 42) u106 106) u124 124),Z1319,Z1319⟩,⟨(R u121 Z2128 121),Z6170,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),(R Z7473 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4368,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1476,Z5521,Z1476,Z1476⟩,⟨(R u79 Z2437 79),Z6462,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3231,Z7715,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3521,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z984 4),Z4660,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R (R Z5761 u42 42) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2680,Z6860,Z2680,Z2680⟩⟩,⟨⟨Z334,Z3750,Z334,Z334⟩,⟨(R u87 Z1169 87),(R Z5169 u124 124),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2011,Z5970,Z2011,Z2011⟩,⟨Z2806,Z7220,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z574 68),Z4136,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1341,(R Z5412 u124 124),Z1341,Z1341⟩,⟨(R u107 Z2237 107),Z6246,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 Z2944 121),(R Z7551 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4420,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1548 u96 96),(R (R Z5545 u42 42) u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u46 Z2465 46),(R Z6530 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7781 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3575,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1030 53),(R Z4700 u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1874 53),(R (R Z5777 u42 42) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2716 u124 124),Z6940,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3797,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u87 Z1211 87),Z5316,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2044,Z6034,Z2044,Z2044⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7286 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4186,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1389,(R (R Z5454 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u46 Z2296 46),Z6322,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R u57 Z3010 57),Z7620,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4524,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u32 Z1611 32),Z5583,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2504 u110 110),(R (R Z6566 u30 30) u64 64),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3352,(R Z7832 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R (R Z4574 u42 42) u106 106),Z897,Z897⟩,⟨Z1741,Z5694,Z1741,Z1741⟩,⟨Z2607,Z6662,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z207 65),Z3639,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1101 u30 30),(R Z5099 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u46 Z1942 46),Z5833,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2744 117),(R Z7026 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3859,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1277 121),(R (R Z5363 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2078,Z6118,Z2078,Z2078⟩,⟨Z2908,Z7428,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z689 78),Z4322,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1441 u96 96),Z5487,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2409,(R Z6409 u30 30),Z2409,Z2409⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7681 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3472,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z948 87),Z4624,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u107 Z1799 107),Z5725,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2663,Z6767,Z2663,Z2663⟩⟩,⟨⟨Z277,Z3726,Z277,Z277⟩,⟨Z1126,Z5144,Z1126,Z1126⟩,⟨Z1984,Z5856,Z1984,Z1984⟩,⟨(R u53 Z2762 53),(R Z7127 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u107 (R u79 Z538 79) 107),Z3883,(R u107 (R u79 Z538 79) 107),(R u107 (R u79 Z538 79) 107)⟩,⟨Z1326,(R Z5394 u124 124),Z1326,Z1326⟩,⟨(R u107 Z2220 107),Z6186,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z2930 121),(R Z7487 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4380,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1498,Z5528,Z1498,Z1498⟩,⟨(R u79 Z2443 79),Z6482,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R Z3235 u64 64),(R Z7726 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3531,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z990 4),Z4675,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R (R (R Z5765 u42 42) u106 106) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2689,(R Z6873 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z341 4),Z3757,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u87 Z1177 87),Z5177,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2024,Z5986,Z2024,Z2024⟩,⟨(R u53 Z2817 53),(R Z7238 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4150 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1358,Z5417,Z1358,Z1358⟩,⟨(R u107 Z2241 107),Z6262,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u57 Z2948 57),Z7567,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4476 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 Z1560 32),(R (R Z5549 u42 42) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2485,(R Z6537 u30 30),Z2485,Z2485⟩,⟨(R (R Z3316 u96 96) u124 124),Z7794,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3589,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1043 53),Z4716,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1887 53),(R (R Z5781 u42 42) u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2722 53),Z6968,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3803,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1221,Z5322,Z1221,Z1221⟩,⟨Z2056,Z6050,Z2056,Z2056⟩,⟨(R Z2881 u64 64),(R Z7306 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4258,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1393,(R Z5461 u124 124),Z1393,Z1393⟩,⟨Z2321,Z6342,Z2321,Z2321⟩,⟨(R u121 Z3038 121),Z7640,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4540,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5653 u42 42) u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6578,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,(R Z7847 u64 64),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R (R Z4560 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R (R Z5666 u42 42) u106 106),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6610,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3608,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),Z4732,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1909 117),(R (R (R Z5786 u42 42) u106 106) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2731 53),(R Z6981 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3827,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R (R Z5330 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2064,Z6070,Z2064,Z2064⟩,⟨Z2893,Z7350,Z2893,Z2893⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4276 u42 42) u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1400 32),(R (R Z5467 u42 42) u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2347,(R Z6361 u30 30),Z2347,Z2347⟩,⟨(R Z3073 u64 64),(R Z7646 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3425,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z911,(R (R (R Z4580 u42 42) u106 106) u124 124),Z911,Z911⟩,⟨(R Z1762 u106 106),Z5701,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,(R Z6686 u64 64),Z2613,Z2613⟩⟩,⟨⟨Z228,Z3647,Z228,Z228⟩,⟨Z1113,Z5111,Z1113,Z1113⟩,⟨Z1963,Z5839,Z1963,Z1963⟩,⟨(R u117 Z2751 117),Z7042,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3866,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1310 u30 30),(R Z5370 u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨(R u57 Z2916 57),(R Z7443 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4346,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5499,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u107 Z2428 107),Z6442,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3199,(R Z7692 u30 30),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3493,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z967,(R Z4638 u124 124),Z967,Z967⟩,⟨Z1818,(R Z5740 u124 124),Z1818,Z1818⟩,⟨Z2671,Z6795,Z2671,Z2671⟩⟩,⟨⟨(R u87 Z310 87),Z3733,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u87 Z1160 87),(R (R Z5151 u42 42) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2001,(R Z5866 u124 124),Z2001,Z2001⟩,⟨(R u117 Z2783 117),(R Z7166 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z3935 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1334,Z5404,Z1334,Z1334⟩,⟨(R u107 Z2225 107),Z6206,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z2936 121),(R Z7511 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4392,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u78 Z1534 78),Z5536,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2454,(R Z6494 u30 30),Z2454,Z2454⟩,⟨Z3260,(R (R Z7747 u30 30) u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3563,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R Z4684 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R (R Z5770 u42 42) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2698,(R Z6900 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z352 4),Z3783,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1182,Z5185,Z1182,Z1182⟩,⟨Z2029,Z6006,Z2029,Z2029⟩,⟨(R u117 Z2835 117),(R (R Z7256 u30 30) u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4172,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1367,(R Z5428 u124 124),Z1367,Z1367⟩,⟨(R (R Z2266 u42 42) u43 43),Z6298,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨(R u121 Z2977 121),(R Z7587 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u32 Z777 32),Z4496,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5565,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2490,(R Z6546 u30 30),Z2490,Z2490⟩,⟨Z3325,Z7806,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3385,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,(R (R Z4566 u42 42) u106 106),Z877,Z877⟩,⟨(R u65 Z1694 65),(R (R Z5670 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z6630,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z181 1),Z3617,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1067 117),(R (R Z5078 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),Z5821,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),Z6989,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3832,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),Z5339,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2068,Z6090,Z2068,Z2068⟩,⟨Z2901,(R Z7369 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u79 Z641 79),Z4300,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1407 32),(R (R Z5471 u42 42) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u46 Z2362 46),Z6378,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3078 u64 64),(R Z7659 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3441,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z916,(R (R Z4584 u42 42) u106 106),Z916,Z916⟩,⟨Z1771,(R (R Z5710 u42 42) u106 106),Z1771,Z1771⟩,⟨Z2639,(R Z6712 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R Z253 u14 14),Z3686,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1118,Z5131,Z1118,Z1118⟩,⟨Z1973,(R Z5844 u124 124),Z1973,Z1973⟩,⟨(R u53 Z2755 53),Z7071,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z3875,(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1315,(R (R Z5376 u42 42) u106 106),Z1315,Z1315⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6162,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2920 57),(R Z7460 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4359 u124 124),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1470 u30 30),(R Z5506 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2433 107),(R Z6453 u30 30),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨(R Z3208 u110 110),Z7699,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3501,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),Z4650,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R Z5750 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2677,(R Z6838 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u79 Z322 79),Z3745,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u87 Z1164 87),(R (R Z5155 u42 42) u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2008,Z5958,Z2008,Z2008⟩,⟨(R u117 Z2787 117),Z7191,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4128,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1338,Z5408,Z1338,Z1338⟩,⟨(R u107 Z2234 107),(R Z6232 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z2940 121),(R Z7521 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4412 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1544,Z5541,Z1544,Z1544⟩,⟨Z2459,Z6514,Z2459,Z2459⟩,⟨Z3293,(R (R Z7767 u30 30) u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3570,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),Z4692,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),(R (R Z5774 u42 42) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2713 u124 124),(R Z6931 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3789,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1202 32),(R Z5191 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2033,(R Z6026 u64 64),Z2033,Z2033⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7277 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z619,(R Z4178 u124 124),Z619,Z619⟩,⟨Z1381,Z5450,Z1381,Z1381⟩,⟨(R u107 Z2275 107),(R Z6310 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u57 Z3000 57),(R Z7604 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4512,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u87 Z1597 87),(R Z5574 u124 124),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2500,(R Z6561 u30 30),Z2500,Z2500⟩,⟨Z3339,(R Z7822 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R (R Z4571 u42 42) u106 106),Z887,Z887⟩,⟨(R Z1734 u42 42),Z5687,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2600,(R Z6650 u64 64),Z2600,Z2600⟩⟩,⟨⟨(R u1 Z192 1),Z3633,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R Z1097 u30 30),Z5088,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u46 Z1935 46),Z5826,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2741 117),(R Z7015 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z436,Z3841,Z436,Z436⟩,⟨(R u121 Z1271 121),Z5357,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2073,Z6106,Z2073,Z2073⟩,⟨Z2905,(R Z7397 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z683 78),Z4311,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1418,Z5484,Z1418,Z1418⟩,⟨Z2401,(R Z6400 u64 64),Z2401,Z2401⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7672 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3469,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z940 u23 23),(R (R Z4588 u42 42) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1790 u43 43),(R (R (R Z5714 u42 42) u106 106) u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2660,(R Z6730 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z268 78),Z3692,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1123,Z5137,Z1123,Z1123⟩,⟨Z1977,Z5852,Z1977,Z1977⟩,⟨(R u53 Z2759 53),Z7122,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3880,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1320,(R (R Z5380 u42 42) u106 106),Z1320,Z1320⟩,⟨(R u107 Z2216 107),Z6174,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z2927 57),Z7476,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4374,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1495,(R (R Z5522 u42 42) u106 106),Z1495,Z1495⟩,⟨(R u107 Z2438 107),Z6466,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R Z3232 u64 64),(R Z7717 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3527,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z986 4),Z4668,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),(R (R Z5762 u42 42) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2681,(R Z6862 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z335 4),Z3753,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u87 Z1172 87),Z5170,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2012,Z5974,Z2012,Z2012⟩,⟨(R u53 Z2807 53),(R Z7226 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4144,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1346,Z5414,Z1346,Z1346⟩,⟨(R u107 Z2238 107),Z6250,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 Z2945 121),(R Z7556 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4472,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1553,(R (R Z5546 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u46 Z2467 46),(R Z6531 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7784,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3581,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),Z4704,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),(R (R Z5778 u42 42) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2717 u124 124),Z6943,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3799,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u87 Z1212 87),(R (R Z5317 u42 42) u106 106),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2052,Z6038,Z2052,Z2052⟩,⟨Z2859,(R Z7291 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4188,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1390,Z5456,Z1390,Z1390⟩,⟨(R u46 Z2299 46),Z6326,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z3012 57),(R Z7622 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4528,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u32 Z1612 32),(R Z5584 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2506 u110 110),(R (R Z6568 u30 30) u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3353,(R Z7836 u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z899,(R (R Z4575 u42 42) u106 106),Z899,Z899⟩,⟨Z1744,(R Z5695 u124 124),Z1744,Z1744⟩,⟨Z2608,Z6666,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z208 65),Z3641,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1102 u30 30),Z5101,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1951,(R Z5835 u124 124),Z1951,Z1951⟩,⟨(R u117 Z2745 117),(R Z7030 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3860,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1279 121),Z5365,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2079,Z6122,Z2079,Z2079⟩,⟨Z2909,(R Z7433 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z690 78),Z4328,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5492,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2415,(R Z6410 u30 30),Z2415,Z2415⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7686 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3475,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z950 87),Z4626,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u107 Z1802 107),(R Z5729 u124 124),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2665,(R Z6778 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z281,Z3727,Z281,Z281⟩,⟨Z1127,(R Z5145 u124 124),Z1127,Z1127⟩,⟨Z1985,Z5859,Z1985,Z1985⟩,⟨(R u53 Z2763 53),(R (R Z7136 u30 30) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z546,Z3884,Z546,Z546⟩,⟨Z1327,Z5395,Z1327,Z1327⟩,⟨(R u107 Z2221 107),Z6190,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z2931 121),(R Z7488 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4381 u42 42) u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1499,(R Z5529 u124 124),Z1499,Z1499⟩,⟨(R u107 Z2444 107),Z6486,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3237,Z7730,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3534,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z999 68),Z4676,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),(R (R Z5766 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2690,(R Z6877 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u4 Z345 4),Z3775,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u87 Z1178 87),Z5179,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2025,(R Z5989 u30 30),Z2025,Z2025⟩,⟨(R u53 Z2818 53),Z7242,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4151 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1363,Z5420,Z1363,Z1363⟩,⟨Z2242,Z6274,Z2242,Z2242⟩,⟨(R u57 Z2950 57),Z7576,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z755 79),Z4484,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1566,(R (R Z5550 u42 42) u106 106),Z1566,Z1566⟩,⟨Z2486,(R Z6538 u30 30),Z2486,Z2486⟩,⟨Z3317,Z7797,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3591,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1044 u23 23),(R Z4724 u124 124),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u117 Z1900 117),(R (R Z5782 u42 42) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2723 53),(R Z6970 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z387,Z3806,Z387,Z387⟩,⟨Z1224,Z5323,Z1224,Z1224⟩,⟨Z2058,Z6054,Z2058,Z2058⟩,⟨(R Z2883 u64 64),Z7340,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4266,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1394,Z5462,Z1394,Z1394⟩,⟨(R Z2342 u110 110),(R Z6346 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 (R u107 Z3039 107) 121),Z7641,(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4544 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5657,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6594,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3372,(R Z7852 u64 64),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35155 ok35155)
