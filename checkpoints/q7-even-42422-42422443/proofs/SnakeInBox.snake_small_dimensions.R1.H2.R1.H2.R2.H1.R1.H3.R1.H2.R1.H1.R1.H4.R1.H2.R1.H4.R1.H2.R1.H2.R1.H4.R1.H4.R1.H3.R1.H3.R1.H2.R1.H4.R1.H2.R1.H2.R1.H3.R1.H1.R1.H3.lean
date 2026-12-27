import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s31782 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 981886984891613228) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 140754334449752) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 7674674284960909033504) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1384601) (lf 3416479) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 1135002771931463726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418185) (lf 7010483402019495477262) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718383) (lf 990906278371524646) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 981883683873701940) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 1144046259230720112) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 792714902304587796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 999906882167013438) (lf 8121147495) (lf 8121147495))) (node (node (lf 120957017735316) (lf 1080981567373705302) (lf 120957017735316) (lf 120957017735316)) (node (lf 17248542881) (lf 1144037459111116896) (lf 17248542881) (lf 17248542881)) (node (lf 53332287299617) (lf 1153030366324899862) (lf 53332287299617) (lf 53332287299617)) (lf 3211529))) (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 981879284820557868) (lf 15637815465) (lf 15637815465)) (node (lf 59928820162629) (lf 999887087601975308) (lf 59928820162629) (lf 59928820162629)) (node (lf 909411) (lf 1153029267484344352) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 102266125197356) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 963869284357554228) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16175079633) (lf 999895883829346318) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363537) (lf 990896383437815856) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5838659603) (lf 112162668904455) (lf 5838659603) (lf 5838659603)) (node (lf 16577454247) (lf 8855446073854818779212) (lf 16577454247) (lf 16577454247)) (node (lf 8120901657) (lf 1153040261795479572) (lf 8120901657) (lf 8120901657)) (node (lf 13872496542763149099064) (lf 1153049060707205182) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1318945) (lf 1144034161180262490) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 138003608616974) (lf 13624729795) (lf 13624729795)) (node (lf 141302345474265) (lf 7305631313796454940698) (lf 141302345474265) (lf 141302345474265)) (lf 3162391))) (node (node (node (lf 122887) (lf 3359079) (lf 122887) (lf 122887)) (node (lf 26941055131661) (lf 9297969756748374245422) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 990896381021896716) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 792723698397610020) (lf 1941613) (lf 1941613))) (node (node (lf 9961448974183116652550) (lf 1135001673158066220) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702697) (lf 963882482926272588) (lf 11879702697) (lf 11879702697)) (node (lf 14430134467) (lf 1153030365788028942) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464106941382832) (lf 972878680487854136) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5973155865) (lf 12483338360) (lf 5973155865) (lf 5973155865)) (node (lf 1515701) (lf 8855446079352376918102) (lf 1515701) (lf 1515701)) (node (lf 122610379350227) (lf 7010483406417541988374) (lf 122610379350227) (lf 122610379350227)) (node (lf 1153060609606975724) (lf 122060556337232) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 801734203301724323) (lf 126451891093509) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12027736550504384708614) (lf 91266109374502) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 811043) (lf 972862187813437466) (lf 811043) (lf 811043)) (lf 3309863))) (node (node (node (lf 598033) (lf 3506545) (lf 598033) (lf 598033)) (node (lf 130303739076749) (lf 8855401021365870575662) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730767) (lf 7305586271203111387150) (lf 16040730767) (lf 16040730767)) (node (lf 15906480301) (lf 140752387866660) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456911) (lf 1035923578652311557) (lf 11879456911) (lf 11879456911)) (node (lf 1532083) (lf 1035947773545726042) (lf 1532083) (lf 1532083)) (node (lf 12618104419557713788950) (lf 1153003977911222292) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056403) (lf 972881979022753852) (lf 2056403) (lf 2056403))) (node (node (lf 12550627467) (lf 1035940073541779532) (lf 12550627467) (lf 12550627467)) (node (lf 8523341871) (lf 8855473103149164445786) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 1153018271696814102) (lf 16980353243) (lf 16980353243)) (lf 9408965512754617893054)) (node (node (lf 56628003282983) (lf 139646433427463) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286981) (lf 118753900298300) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 7010501426313609642016) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326265)))) (node (node (node (node (lf 155659) (lf 3539277) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 102266125090860) (lf 3825541157) (lf 3825541157)) (node (lf 1679563) (lf 17181925598) (lf 1679563) (lf 1679563)) (node (lf 13282196226605859799080) (lf 855771894291857440) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 1006739467) (lf 3539325) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155307) (lf 963872586918969396) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192721) (lf 990879888481452046) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 999917875672842278) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 1035926879268028468) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319140) (lf 8043744298613848326220) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061472918) (lf 1153022669609173012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 990906279982137406) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813719) (lf 1135024762163740679) (lf 2214813719) (lf 2214813719)) (node (lf 17248428193) (lf 9372026979807314968678) (lf 17248428193) (lf 17248428193)) (node (lf 1585320401054597152) (lf 990910675344359446) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326217))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 1008900882584829996) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386380) (lf 1153011673955860492) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 109412288176133264657432618) (lf 1153035864554209312) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887797105876965343236) (lf 963864887183458348) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715618958) (lf 981883682867068980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579145) (lf 855761998687207438) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856689) (lf 1153030368069730352) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429642899) (lf 117660227125255) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974287270054) (lf 9371981929517390020684) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123709622509721) (lf 1153049057888632852) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072827) (lf 140752253911108) (lf 2072827) (lf 2072827))) (node (node (lf 1319065) (lf 1080987064931844192) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 140754333892628) (lf 1613893) (lf 1613893)) (node (lf 141302345474209) (lf 999887088541499418) (lf 141302345474209) (lf 141302345474209)) (lf 3293463))) (node (node (node (lf 1171591) (lf 3309929) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 981886985025830958) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132676) (lf 990910674673270796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501005) (lf 990893084097576996) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973581) (lf 810743599364210734) (lf 1140973581) (lf 1140973581)) (node (lf 11879686289) (lf 1080976073238118476) (lf 11879686289) (lf 11879686289)) (node (lf 981902380672499858) (lf 990910674807488526) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974947) (lf 999903583229427768) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 138550948364295) (lf 14563877015) (lf 14563877015)) (node (lf 1515673) (lf 8855473100950141190230) (lf 1515673) (lf 1515673)) (node (lf 122610245066907) (lf 990879889018322966) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 1044956074325377112) (lf 2089087) (lf 2089087))) (node (node (lf 10773096719422698307588) (lf 1135033558861054054) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127008023060679) (lf 882802290632196144) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580581) (lf 999903581216161818) (lf 16443580581) (lf 16443580581)) (lf 3408175))) (node (node (node (lf 79791760605869320014184452) (lf 3424627) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062946280693907596) (lf 8855419035764380090414) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845511) (lf 999881590177972238) (lf 16040845511) (lf 16040845511)) (node (lf 7584210991) (lf 8560081975002093977638) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940557) (lf 95666438078510) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1144034164602814554) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 6789122476433113088020) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 140750642249788) (lf 2007157) (lf 2007157))) (node (node (lf 981886983751221386) (lf 1080976069815566412) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564847) (lf 1080983765390327898) (lf 1564847) (lf 1564847)) (node (lf 16980353229) (lf 972859988790181910) (lf 16980353229) (lf 16980353229)) (lf 17249067233)) (node (node (lf 10847144904496058220550) (lf 6641611587432091074604) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047159881) (lf 127550328954940) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777063) (lf 8560036935707285307424) (lf 131407277777063) (lf 131407277777063)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 8043699245025388494892) (lf 11342766245) (lf 11342766245)) (node (lf 1663171) (lf 6051198665889813790732) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 1044923081459990560) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812062219) (lf 3441023) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155279) (lf 1080966177230815284) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716473473078755344) (lf 738668408241160206) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129454063665) (lf 140752387883046) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3556941843) (lf 98965107179572) (lf 3556941843) (lf 3556941843)) (node (lf 12416606359) (lf 963882478497087564) (lf 12416606359) (lf 12416606359)) (node (lf 8120901719) (lf 140747420958740) (lf 8120901719) (lf 8120901719)) (node (lf 16577781975) (lf 990910678028714046) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128791) (lf 1035947767908483077) (lf 4228128791) (lf 4228128791)) (node (lf 140750240481440) (lf 1144046255204139120) (lf 140750240481440) (lf 140750240481440)) (node (lf 123710025212065) (lf 122060555862038) (lf 123710025212065) (lf 123710025212065)) (lf 3293453))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (node (lf 11611234443) (lf 1080958476622889004) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849541) (lf 7969786150348663422988) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941675) (lf 122060555943968) (lf 1941675) (lf 1941675))) (node (node (lf 13758472331) (lf 1008900883591462956) (lf 13758472331) (lf 13758472331)) (node (lf 62125695688721) (lf 9298167918430513791028) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353737) (lf 140747018305550) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314385) (lf 990910677089189936) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2214797335) (lf 126456320278533) (lf 2214797335) (lf 2214797335)) (node (lf 1107989973884518550) (lf 1135019264605880396) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311374549144) (lf 7674539171474529533974) (lf 119311374549144) (lf 119311374549144)) (node (lf 2072701) (lf 990910678565584966) (lf 2072701) (lf 2072701))) (node (node (lf 15100813457) (lf 1135030260326170720) (lf 15100813457) (lf 15100813457)) (node (lf 918844288368394372) (lf 84669039607834) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 141302345375905) (lf 7969741122048971030554) (lf 141302345375905) (lf 141302345375905)) (lf 3277089))) (node (node (node (lf 57349) (lf 3457387) (lf 57349) (lf 57349)) (node (lf 90673421238059478307651596) (lf 102266259308590) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 140752387670028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980517101) (lf 120957285400612) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214731789) (lf 102266259431470) (lf 2214731789) (lf 2214731789)) (node (lf 8855234388183685070992) (lf 981902378993926230) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1531287650886631444) (lf 122060555796494) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 111830139851395718072385586) (lf 1153035866164822072) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942553) (lf 139650460008455) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998078634) (lf 9298239994716249522262) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956933029609626) (lf 7010501420816051503126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1720444884832075838) (lf 127558248792168) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 99517413499043) (lf 131950321795184) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503909063) (lf 140754334122032) (lf 15503909063) (lf 15503909063)) (node (lf 134156258181316) (lf 999917874867535898) (lf 134156258181316) (lf 134156258181316)) (lf 3260721))) (node (node (node (lf 1646727) (lf 3424633) (lf 1646727) (lf 1646727)) (node (lf 34637904994347) (lf 8855446057362144362542) (lf 34637904994347) (lf 34637904994347)) (node (lf 1071978771065159878) (lf 7305604285601620901902) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175194343) (lf 1153022670817132582) (lf 16175194343) (lf 16175194343))) (node (node (lf 7674638256168252850316) (lf 1135002772669693998) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638579221) (lf 1135030263882940512) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 1153009475469443092) (lf 135804250415303) (lf 135804250415303)) (node (lf 1024117) (lf 140751447654460) (lf 1024117) (lf 1024117))) (node (node (lf 10403094669) (lf 1135019265344110668) (lf 10403094669) (lf 10403094669)) (node (lf 17114325179) (lf 1144034160576233562) (lf 17114325179) (lf 17114325179)) (node (lf 15101321431) (lf 7969849206241004863510) (lf 15101321431) (lf 15101321431)) (lf 1157564759124345056)) (node (node (lf 15503532199) (lf 783720901215895596) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 138003609010238) (lf 15638012103) (lf 15638012103)) (node (lf 1108016365787996358) (lf 7674638256163890004000) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 9371864818334892130348) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 999881590043754508) (lf 14698504331) (lf 14698504331)) (node (lf 909421) (lf 990896382364074016) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 117656804573189) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 7896125296833490157620) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948557) (lf 1153012773601722382) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488242360368) (lf 1153022671488221232) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147957909) (lf 1144013269854748679) (lf 12147957909) (lf 12147957909)) (node (lf 16577405079) (lf 8855419052257054507084) (lf 16577405079) (lf 16577405079)) (node (lf 6510288969) (lf 1153029266679037972) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164312) (lf 122060556189758) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228079631) (lf 119855828107354) (lf 4228079631) (lf 4228079631)) (node (lf 4765294659) (lf 76972458213388) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 140752387751958) (lf 141302345490641) (lf 141302345490641)) (lf 3195157))) (node (node (node (lf 1220741) (lf 3440993) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 9372080991117006307372) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323589) (lf 1153022669072302092) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056395) (lf 140752387833888) (lf 2056395) (lf 2056395))) (node (node (lf 7527046280383705464964) (lf 1080958476085460999) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 9372026952319524274228) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 712787) (lf 999903580410855438) (lf 712787) (lf 712787)) (node (lf 9445818464107210014928) (lf 140752253747248) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3825410069) (lf 131953878499333) (lf 3825410069) (lf 3825410069)) (node (lf 1405154423310975000) (lf 8855419057754612645974) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1558312547387064394) (lf 1153006177068728342) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1711436586065690684) (lf 140752388145222) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 11476967587) (lf 1144037459715145824) (lf 11476967587) (lf 11476967587)) (node (lf 12027664485213765386246) (lf 138003474546720) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9445746397715736690848) (lf 1153018271965249562) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3260709))) (node (node (node (lf 598023) (lf 3408241) (lf 598023) (lf 598023)) (node (lf 95119232770189) (lf 8265060175009817395246) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966988999) (lf 5903633721598635327502) (lf 14966988999) (lf 14966988999)) (node (lf 1941709) (lf 1153025969217847332) (lf 1941709) (lf 1941709))) (node (node (lf 5436088337) (lf 981880385204600878) (lf 5436088337) (lf 5436088337)) (node (lf 1482931) (lf 117660227403862) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 1153049057485979662) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 122060556140600) (lf 2007219) (lf 2007219))) (node (node (lf 6107127827) (lf 981896878013235276) (lf 6107127827) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 8855446081551400173658) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 1153012774138593302) (lf 139103322218715) (lf 139103322218715)) (lf 141304358756543)) (node (node (lf 12148088997) (lf 1144046255673950320) (lf 12148088997) (lf 12148088997)) (node (lf 5436416071) (lf 104460248924220) (lf 5436416071) (lf 5436416071)) (node (lf 134156257886372) (lf 140752387784730) (lf 134156257886372) (lf 134156257886372)) (lf 3211577))) (node (node (node (lf 1646725) (lf 3187075) (lf 1646725) (lf 1646725)) (node (lf 34637904994319) (lf 8855473078959908634670) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065127054) (lf 999883789201260558) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114718439) (lf 1153025969352065062) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 918833288956182580) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 1135033562417823846) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 1153011674492731412) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 14899970108) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832378005) (lf 1008923973335646294) (lf 14832378005) (lf 14832378005)) (node (lf 12819308705) (lf 1080987063925211232) (lf 12819308705) (lf 12819308705)) (node (lf 17114587355) (lf 999906879482658838) (lf 17114587355) (lf 17114587355)) (lf 3416479)) (node (node (lf 15503581351) (lf 810742498980167724) (lf 15503581351) (lf 15503581351)) (node (lf 14564335817) (lf 140754334384208) (lf 14564335817) (lf 14564335817)) (node (lf 1908841) (lf 8560081971703559094304) (lf 1908841) (lf 1908841)) (lf 3162439))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 1008908582655885356) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 16846143708) (lf 6107537483) (lf 6107537483)) (node (lf 13282160193960348811304) (lf 999900283083882528) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1646745) (lf 3441021) (lf 1646745) (lf 1646745)) (node (lf 91277957880799342247591950) (lf 1144009971320422446) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192781) (lf 7305631307199385174030) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958063) (lf 999913477626265638) (lf 1958063) (lf 1958063))) (node (node (lf 10403111059) (lf 1008905281503756340) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 138550948364408) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 1153018271562596372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 1153029269497610302) (lf 8121147479) (lf 8121147479))) (node (node (lf 120957017735308) (lf 117655797940229) (lf 120957017735308) (lf 120957017735308)) (node (lf 12416589985) (lf 9372081019704308629600) (lf 12416589985) (lf 12416589985)) (node (lf 193520556769360) (lf 990906277297782806) (lf 193520556769360) (lf 193520556769360)) (lf 3227913))) (node (node (node (lf 1335435) (lf 3473751) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 9298140892434703007788) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 1153009474932572172) (lf 44535388872717) (lf 44535388872717)) (node (lf 909387) (lf 1153030366995988512) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 102266124468231) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 9371909858729212428340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206673) (lf 1153018271159943182) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363505) (lf 999903582692556848) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10256777027746147745798) (lf 112162669387852) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454231) (lf 1008918474770874444) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769417) (lf 122060555845652) (lf 66526963769417) (lf 66526963769417)) (node (lf 1024123) (lf 1153030369411907652) (lf 1024123) (lf 1024123))) (node (node (lf 6509830169) (lf 1035951066443415557) (lf 6509830169) (lf 6509830169)) (node (lf 14161600707) (lf 140754333843470) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 7674566195271317061658) (lf 123709890961569) (lf 123709890961569)) (lf 3211543))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (node (lf 33538124898341) (lf 9371756733043346669614) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793800333) (lf 999903580276637708) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 7969786163542802956324) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745239183) (lf 1144008872278605868) (lf 11745239183) (lf 11745239183)) (node (lf 11879702673) (lf 981896881435787340) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 990906276760911886) (lf 14430134419) (lf 14430134419)) (node (lf 9445818463007429755056) (lf 120958627577912) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10268893333) (lf 12483354744) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 1008923972329013334) (lf 12416622761) (lf 12416622761)) (node (lf 122610379350219) (lf 7305631311597431685142) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153060609606975708) (lf 140752254009424) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1351717) (lf 126452763656294) (lf 1351717) (lf 1351717)) (node (lf 118210990497987) (lf 138003608813606) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906709701) (lf 140747823611930) (lf 15906709701) (lf 15906709701)) (lf 3326247))) (node (node (node (lf 335897) (lf 3539313) (lf 335897) (lf 335897)) (node (lf 792728653582860428) (lf 963865985822670894) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966939847) (lf 7674521152677973508110) (lf 14966939847) (lf 14966939847)) (node (lf 1957999) (lf 6789194543922755797030) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 1035923580867362862) (lf 14026940559) (lf 14026940559)) (node (lf 1466531) (lf 1080983769819512922) (lf 1466531) (lf 1466531)) (node (lf 12618104419557713690646) (lf 999883789603913748) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056371) (lf 120959030247484) (lf 2056371) (lf 2056371))) (node (node (lf 14698111115) (lf 1080976068271767557) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 1035947769116541018) (lf 1564859) (lf 1564859)) (node (lf 139103322218701) (lf 999900282412793878) (lf 139103322218701) (lf 139103322218701)) (lf 141304359002337)) (node (node (lf 56628003266595) (lf 139647037456504) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047028805) (lf 14764761148) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 999889287967440928) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244349)))) (node (node (node (node (lf 286731) (lf 3211601) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 1135009372222488620) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 6051171644292049518604) (lf 13758980291) (lf 13758980291)) (node (lf 16175145191) (lf 972865486348320800) (lf 16175145191) (lf 16175145191))) (node (node (lf 1812045835) (lf 3359103) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510351) (lf 981886985428484148) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716473473078755400) (lf 999887087736193038) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856716849) (lf 1153040263003439142) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161240211) (lf 1080962875541815348) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319124) (lf 8265105227498765598796) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798001593970114710) (lf 855765297222090772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 999913479236878398) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214813711) (lf 1135024762902249558) (lf 2214813711) (lf 2214813711)) (node (lf 104465954111648) (lf 1135033558257041510) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025212121) (lf 999917874599100438) (lf 123710025212121) (lf 123710025212121)) (lf 3195149))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 9298167914032467279916) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 999890386136907788) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958125) (lf 990910676015448096) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017446539126980612) (lf 981879285692973100) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 9298140896832749518900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353741) (lf 972855590743670798) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347153) (lf 990906279042613296) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 963853893275631750) (lf 119859250413573) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1107989974287270038) (lf 1080976068808933452) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123159866687688) (lf 5903651740395191353366) (lf 123159866687688) (lf 123159866687688)) (node (lf 2089211) (lf 140752388128836) (lf 2089211) (lf 2089211))) (node (node (lf 1319057) (lf 123154228772960) (lf 1319057) (lf 1319057)) (node (lf 11953832472922519257092) (lf 82470016352278) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141302345441489) (lf 1153009475872096282) (lf 141302345441489) (lf 141302345441489)) (lf 3490079))) (node (node (node (lf 1237127) (lf 3342697) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 1008908582790103086) (lf 33538124849165) (lf 33538124849165)) (node (lf 8117504253868195217548) (lf 1153040261258608652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389500973) (lf 1153022670682914852) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214731791) (lf 102266258702341) (lf 2214731791) (lf 2214731791)) (node (lf 16174686381) (lf 112162669264972) (lf 16174686381) (lf 16174686381)) (node (lf 5973254165) (lf 999917874062229518) (lf 5973254165) (lf 5973254165)) (node (lf 974931) (lf 1153025970560024632) (lf 974931) (lf 974931))) (node (node (lf 12416393365) (lf 138550948454524) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 1035945570093285462) (lf 12416622761) (lf 12416622761)) (node (lf 122610245001371) (lf 999887088273063958) (lf 122610245001371) (lf 122610245001371)) (node (lf 1720444884832141422) (lf 140752254074968) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10773132748219717271556) (lf 1135033558995271782) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14430036163) (lf 138003608895536) (lf 14430036163) (lf 14430036163)) (node (lf 15637979301) (lf 1153025968546758682) (lf 15637979301) (lf 15637979301)) (lf 3457327))) (node (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 981880384332185646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966907023) (lf 1153003977508569102) (lf 14966907023) (lf 14966907023)) (node (lf 8523735143) (lf 1153018272770555942) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879587985) (lf 95665565057031) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 1035951072080609376) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 720657308266528788) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389599349) (lf 140750776483900) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805797013) (lf 112159112495180) (lf 10805797013) (lf 10805797013)) (node (lf 2089151) (lf 9298239996915272777818) (lf 2089151) (lf 2089151)) (node (lf 1135030266232520908) (lf 122055857504278) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 17249050865)) (node (node (lf 10847144907794660253702) (lf 837765199745630252) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13490512069) (lf 17180680252) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 1153012774809681952) (lf 128108608413863) (lf 128108608413863)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 8265060173910305767468) (lf 11879653543) (lf 11879653543)) (node (lf 1794251) (lf 6493920523659648335884) (lf 1794251) (lf 1794251)) (node (lf 16175145161) (lf 140748226265120) (lf 16175145161) (lf 16175145161))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 131404458762415) (lf 102266661961780) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716473473078722576) (lf 7010501416418004992014) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992464) (lf 1153049059096592422) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182836929063844724740) (lf 1135006071070359604) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308711) (lf 9298122895628379537484) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769431) (lf 7969849205141493235732) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023655) (lf 999917877283455038) (lf 2023655) (lf 2023655))) (node (node (lf 4228128783) (lf 1035947770123173978) (lf 4228128783) (lf 4228128783)) (node (lf 1153025970560958624) (lf 9372081028500401651824) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 123710025179345) (lf 1044956069896192022) (lf 123710025179345) (lf 123710025179345)) (lf 3326221))) (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 9372026947921477763116) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 999895883695128588) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056431) (lf 1044956070567280672) (lf 2056431) (lf 2056431))) (node (node (lf 11611021453) (lf 1035922479140667397) (lf 11611021453) (lf 11611021453)) (node (lf 62125695672337) (lf 1035926878395613236) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353681) (lf 7674701296663068655630) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314353) (lf 999917876343930928) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3825410071) (lf 126456320532582) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 1144026463994839116) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 7969687076654419230742) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1711436586065756268) (lf 8560262136579375169606) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2617548835) (lf 1135030259721961479) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 138003608715290) (lf 1630279) (lf 1630279)) (node (lf 8302034753247350751392) (lf 999890387076431898) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178789))) (node (node (node (lf 139271) (lf 3506539) (lf 139271) (lf 139271)) (node (lf 90673421238057828838834188) (lf 1135009372356706350) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 999880490666328078) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177933) (lf 140748494700580) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473613) (lf 918829990421299246) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1008923976758198358) (lf 1466419) (lf 1466419)) (node (lf 12544308436063285182484) (lf 140752253468686) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2023669) (lf 990910677626060856) (lf 2023669) (lf 2023669))) (node (node (lf 14564139161) (lf 139650460082302) (lf 14564139161) (lf 14564139161)) (node (lf 1126004372998078618) (lf 1135024762164019286) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224362949183415074970) (lf 999889287296352278) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902529086) (lf 17181688028) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11611185315) (lf 131950456012912) (lf 11611185315) (lf 11611185315)) (node (lf 8486466154191170060422) (lf 101161714024504) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134156258181284) (lf 1153040262198132762) (lf 134156258181284) (lf 134156258181284)) (lf 3309873))) (node (node (node (lf 1187973) (lf 3449251) (lf 1187973) (lf 1187973)) (node (lf 26941189349391) (lf 1008901982096457774) (lf 26941189349391) (lf 26941189349391)) (node (lf 999913480043151502) (lf 7674539167076483022862) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114734831) (lf 122056931246118) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 1144009971790233646) (lf 1204243) (lf 1204243)) (node (lf 33538661834789) (lf 1144037463137697888) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441649815) (lf 6493992585651732906004) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 120960775290940) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832328853) (lf 1144026464464650316) (lf 14832328853) (lf 14832328853)) (node (lf 140200551866543) (lf 9372081016405773746266) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603743) (lf 990896381692985366) (lf 17114603743) (lf 17114603743)) (lf 3162371)) (node (node (lf 11745419427) (lf 9297942734051098345516) (lf 11745419427) (lf 11745419427)) (node (lf 14027399365) (lf 140750239850558) (lf 14027399365) (lf 14027399365)) (node (lf 1108016365787996326) (lf 7969786161343779700768) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3260741)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 963864886311043116) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 1153003977374351372) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 999903581618815008) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 126452897726469) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 8265060178308352278580) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432081) (lf 7010555459613533536270) (lf 14027432081) (lf 14027432081)) (node (lf 13577312604388730732592) (lf 972874282441343024) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 810731505810817156) (lf 1144013270459334708) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819259543) (lf 981896877006602316) (lf 12819259543) (lf 12819259543)) (node (lf 8120967257) (lf 999907978860085268) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164280) (lf 1044956072580546622) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228046863) (lf 1135026961791287386) (lf 4228046863) (lf 4228046863)) (node (lf 13356277955) (lf 138003608600588) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 1153049058022850582) (lf 123710025113761) (lf 123710025113761)) (lf 3227925))) (node (node (node (lf 1351813) (lf 3473761) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 837768498414780462) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 855760899175579660) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056363) (lf 1153049058693939232) (lf 2056363) (lf 2056363))) (node (node (lf 1171471) (lf 1080958477629521964) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 1135006070466347060) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 745555) (lf 1153025967741452302) (lf 745555) (lf 745555)) (node (lf 9445818464107210014896) (lf 140752387964976) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5972893717) (lf 131953878671472) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 981902374564741206) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558312547387064346) (lf 6493974572352735019030) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1711436585663037500) (lf 1153049061244076102) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12013838499) (lf 1080990361923141637) (lf 12013838499) (lf 12013838499)) (node (lf 12027736542807803314182) (lf 138003608764448) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9445746396616225063072) (lf 999900282681229338) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3309861))) (node (node (node (lf 204805) (lf 3441009) (lf 204805) (lf 204805)) (node (lf 97318390243469) (lf 918829989548884014) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027382927) (lf 6493929531958414721038) (lf 14027382927) (lf 14027382927)) (node (lf 1941677) (lf 999907979933827108) (lf 1941677) (lf 1941677))) (node (node (lf 5436219409) (lf 981880385338818606) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 1135024766324801622) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587207) (lf 5903633724897170210836) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056439) (lf 140752253812792) (lf 2056439) (lf 2056439))) (node (node (lf 6107127819) (lf 1008918475777507404) (lf 6107127819) (lf 6107127819)) (node (lf 68723570810925) (lf 1008926171352268890) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101305051) (lf 7010555464011580047382) (lf 15101305051) (lf 15101305051)) (lf 9445881521099734106334)) (node (node (lf 12148121765) (lf 1144046255808168048) (lf 12148121765) (lf 12148121765)) (node (lf 5973286983) (lf 107758783856700) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 1153049058291286042) (lf 1892455) (lf 1892455)) (lf 3227961))) (node (node (node (lf 1253521) (lf 3219847) (lf 1253521) (lf 1253521)) (node (lf 25841409253391) (lf 9298194936729743179822) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770662473870) (lf 1153006176531857422) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958119) (lf 999906880556400678) (lf 1958119) (lf 1958119))) (node (node (lf 10134659219) (lf 918833289090400308) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 1144040761672581222) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 999890386673778708) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007221) (lf 17181671484) (lf 2007221) (lf 2007221))) (node (node (lf 14832377997) (lf 1035945570965700694) (lf 14832377997) (lf 14832377997)) (node (lf 17248542905) (lf 9298240000213807661152) (lf 17248542905) (lf 17248542905)) (node (lf 17114587351) (lf 1153029266813255702) (lf 17114587351) (lf 17114587351)) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 9371756731943835041836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 138003475005528) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642343) (lf 1153018272367902752) (lf 66528037642343) (lf 66528037642343)) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3440973) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 1035930180420157484) (lf 7046766631) (lf 7046766631)) (node (lf 6107521091) (lf 17181671523) (lf 6107521091) (lf 6107521091)) (node (lf 13282196222757367775272) (lf 8560118000500578123808) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1646761) (lf 3473789) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 9372080992216517935150) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418129) (lf 7674566188674247294990) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 8560226090190170095654) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 1008905281637974068) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 139650460008568) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 7010591491709087449108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 999907981678657598) (lf 8523800679) (lf 8523800679))) (node (node (lf 120956615032972) (lf 117656804851798) (lf 120956615032972) (lf 120956615032972)) (node (lf 17248493745) (lf 1080990362460094566) (lf 17248493745) (lf 17248493745)) (node (lf 193520556769312) (lf 999913476552523798) (lf 193520556769312) (lf 193520556769312)) (lf 3260681))) (node (node (node (lf 1597579) (lf 3490135) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123428) (lf 9371927868729675431980) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124497688531386436) (lf 6493992581253686394892) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811083) (lf 990906277968871456) (lf 811083) (lf 811083))) (node (node (lf 1155085) (lf 918828890909671468) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 8265123228703135580212) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948497) (lf 999900281875922958) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 1153025970023153712) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893331) (lf 117660227125253) (lf 10268893331) (lf 10268893331)) (node (lf 16577257623) (lf 9371954907919625748556) (lf 16577257623) (lf 16577257623)) (node (lf 103972048137830297584074776) (lf 140752253517844) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1040507) (lf 990910678431367236) (lf 1040507) (lf 1040507))) (node (node (lf 6509830161) (lf 1035951068658057312) (lf 6509830161) (lf 6509830161)) (node (lf 14161633475) (lf 81370504724500) (lf 14161633475) (lf 14161633475)) (node (lf 141302345474257) (lf 7969714100451206758426) (lf 141302345474257) (lf 141302345474257)) (lf 3227927))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 918836590242529326) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886822541) (lf 1153025967607234572) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 1153018272636338212) (lf 7584194637) (lf 7584194637))) (node (node (lf 783705509597364358) (lf 1144008871808172039) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686383) (lf 1008918479200059468) (lf 16174686383) (lf 16174686383)) (node (lf 14698569923) (lf 8560226076996030562318) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 140749836877880) (lf 974965) (lf 974965))) (node (node (lf 10805780631) (lf 138550948364293) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 9298167937122211463254) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350171) (lf 7674566193072293806102) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153060609606910172) (lf 140752388227152) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 29140078370853) (lf 126452897874022) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430052551) (lf 140754334040102) (lf 14430052551) (lf 14430052551)) (node (lf 15906709669) (lf 7969849208440028119066) (lf 15906709669) (lf 15906709669)) (lf 3457325))) (node (node (node (lf 598041) (lf 3359091) (lf 598041) (lf 598041)) (node (lf 1062946280693907620) (lf 8265123225404600696878) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13624729743) (lf 7969669057857863204878) (lf 13624729743) (lf 13624729743)) (node (lf 7584211047) (lf 7969786164642314584102) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715085) (lf 1080959577006932014) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 119859250659418) (lf 1466515) (lf 1466515)) (node (lf 12618104419007622332438) (lf 1153006176934510612) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1728691) (lf 122058541875260) (lf 1728691) (lf 1728691))) (node (node (lf 14698373275) (lf 1080976069681348684) (lf 14698373275) (lf 14698373275)) (node (lf 12819325103) (lf 9298194960918998990938) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 1153022669743390742) (lf 15101305037) (lf 15101305037)) (lf 17249067261)) (node (node (lf 10846892702916925472774) (lf 1144052852743716988) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973352521) (lf 14898978876) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 1153011675298037792) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277117)))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 1144016571477245996) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 639588116927201292) (lf 14698520779) (lf 14698520779)) (node (lf 15638257865) (lf 120957016965152) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 97318524477583) (lf 1008908583192756276) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396644407632368042000) (lf 8560009904213916385294) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129722695761) (lf 122060555993126) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7748434236364146507923) (lf 98964972961844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 8486466156383682871372) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 972858889278554132) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 8560226103384309628990) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228128795) (lf 1144031962157006934) (lf 4228128795) (lf 4228128795)) (node (lf 140750240546992) (lf 9372081023002843512934) (lf 140750240546992) (lf 140750240546992)) (node (lf 123710025212113) (lf 8560262110191096102934) (lf 123710025212113) (lf 123710025212113)) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 9371954890327439704108) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531337228) (lf 1153012773467504652) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056429) (lf 999917875270189088) (lf 2056429) (lf 2056429))) (node (node (lf 9887797121270329483268) (lf 981879285827190828) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 9371927873127721943092) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 120955809005582) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347121) (lf 999913478297354288) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1253401) (lf 119859250413575) (lf 1253401) (lf 1253401)) (node (lf 1107986675349635222) (lf 9298239989218691383372) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1008925627905540248) (lf 7010456384819777716246) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056411) (lf 1153049061109858372) (lf 2056411) (lf 2056411))) (node (node (lf 1843361) (lf 123154362990688) (lf 1843361) (lf 1843361)) (node (lf 13758931139) (lf 138003608682518) (lf 13758931139) (lf 13758931139)) (node (lf 123709622460577) (lf 999889287564787738) (lf 123709622460577) (lf 123709622460577)) (lf 3211553))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 1035930180554375214) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 122060555780108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 855774093315112996) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473615) (lf 102266259415086) (lf 3288473615) (lf 3288473615)) (node (lf 16174686377) (lf 1135019268766662732) (lf 16174686377) (lf 16174686377)) (node (lf 1531287650886631492) (lf 8560262105793049591822) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 811091) (lf 999907981276004408) (lf 811091) (lf 811091))) (node (node (lf 14563877013) (lf 139650460008453) (lf 14563877013) (lf 14563877013)) (node (lf 12416622745) (lf 9298194958719975735382) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 8560009908611962896406) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902529086) (lf 140752388292696) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10773132750418941878276) (lf 1144040758115811430) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 15503777987) (lf 140749300326448) (lf 15503777987) (lf 15503777987)) (node (lf 16443613349) (lf 1153035864151556122) (lf 16443613349) (lf 16443613349)) (lf 3211569))) (node (node (node (lf 1253511) (lf 3375481) (lf 1253511) (lf 1253511)) (node (lf 1062946280693858444) (lf 9298140893534214635566) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040648847) (lf 5903651735997144842254) (lf 16040648847) (lf 16040648847)) (node (lf 7449927727) (lf 999900283486535718) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027071633) (lf 95666572296238) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286643) (lf 1080987068354396256) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804653084887) (lf 990879888884105236) (lf 135804653084887) (lf 135804653084887)) (node (lf 991349) (lf 120960238354492) (lf 991349) (lf 991349))) (node (node (lf 10805797005) (lf 112159246712908) (lf 10805797005) (lf 10805797005)) (node (lf 17114325167) (lf 9372026973210245202010) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195735) (lf 140747555176470) (lf 123710025195735) (lf 123710025195735)) (lf 17249050849)) (node (node (lf 11342766243) (lf 8043564137036567134252) (lf 11342766243) (lf 11342766243)) (node (lf 14027399367) (lf 17181925436) (lf 14027399367) (lf 14027399367)) (node (lf 131407143297191) (lf 6789194540624220913696) (lf 131407143297191) (lf 131407143297191)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 8855355984270085161004) (lf 12416524455) (lf 12416524455)) (node (lf 1663115) (lf 6789068428839538032652) (lf 1663115) (lf 1663115)) (node (lf 16175145129) (lf 7674701306558673305632) (lf 16175145129) (lf 16175145129))) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221903) (lf 1135009372759359540) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432137) (lf 1153011674090078222) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488510992432) (lf 828759092486406192) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268876947) (lf 1135006071204577332) (lf 10268876947) (lf 10268876947)) (node (lf 12819308695) (lf 9371909871923351961676) (lf 12819308695) (lf 12819308695)) (node (lf 53332287348761) (lf 999903580813508628) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023639) (lf 8560262132181328658494) (lf 2023639) (lf 2023639))) (node (node (lf 1812127759) (lf 1080983766262743130) (lf 1812127759) (lf 1812127759)) (node (lf 140749837828256) (lf 1144052852273938552) (lf 140749837828256) (lf 140749837828256)) (node (lf 141302345490649) (lf 140752253534230) (lf 141302345490649) (lf 141302345490649)) (lf 3162383))) (node (node (node (lf 565253) (lf 3375457) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 1135001672419835948) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849485) (lf 1153018271025725452) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958091) (lf 140752253616160) (lf 1958091) (lf 1958091))) (node (node (lf 13758505101) (lf 1035922479140667399) (lf 13758505101) (lf 13758505101)) (node (lf 11215841098488869093392) (lf 9371981916323250487348) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8855446076609772716176) (lf 7969849201842958352398) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132506789224625) (lf 1153040263674527792) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893719) (lf 126456320278535) (lf 5972893719) (lf 5972893719)) (node (lf 66524279119913) (lf 9372081008709192351820) (lf 66524279119913) (lf 66524279119913)) (node (lf 123159866572952) (lf 990876590483390486) (lf 123159866572952) (lf 123159866572952)) (node (lf 14020088513050675347516) (lf 1153040265150922822) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3422871587) (lf 1135030260460388448) (lf 3422871587) (lf 3422871587)) (node (lf 56630687899719) (lf 140754333941786) (lf 56630687899719) (lf 56630687899719)) (node (lf 9445746397716005191840) (lf 1153012774407028762) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195173))) (node (node (node (lf 204807) (lf 3285391) (lf 204807) (lf 204807)) (node (lf 97318390292645) (lf 1144016571611463726) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989003) (lf 1153002877996924942) (lf 14966989003) (lf 14966989003)) (node (lf 16175177901) (lf 7969849213937586257956) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957261) (lf 963865986695086126) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 1035945574522470486) (lf 3557187619) (lf 3557187619)) (node (lf 1531287650483863572) (lf 1044957168870948878) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 2056437) (lf 999917876880801848) (lf 2056437) (lf 2056437))) (node (node (lf 7969822190145161576596) (lf 963882479369502796) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998013082) (lf 1144031961552978006) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956382669815962) (lf 1153011674626949142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358953183) (lf 140753059414120) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12148056227) (lf 1135039056419192944) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 138003608961080) (lf 1646665) (lf 1646665)) (node (lf 129757942939812) (lf 122060555894810) (lf 129757942939812) (lf 129757942939812)) (lf 3326257))) (node (node (node (lf 1253509) (lf 3473785) (lf 1253509) (lf 1253509)) (node (lf 34637904994343) (lf 9298167915131978907694) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074081079438) (lf 7969687072256372719630) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974511) (lf 140748628918310) (lf 1974511) (lf 1974511))) (node (node (lf 1543675923) (lf 1144009971924451374) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 1080990366889279590) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 7010501419716539875348) (lf 135804250415255) (lf 135804250415255)) (node (lf 958517) (lf 122060286918716) (lf 958517) (lf 958517))) (node (node (lf 14832328845) (lf 1144026464598868044) (lf 14832328845) (lf 14832328845)) (node (lf 17114325167) (lf 8855473106447699329120) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 999903580947726358) (lf 14967070935) (lf 14967070935)) (lf 3195139)) (node (node (lf 127005338427555) (lf 9371729710346070769708) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 138003474939984) (lf 14564270277) (lf 14564270277)) (node (lf 1108013067185733798) (lf 990888685782564896) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3293509)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 8265123224305089069100) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 7969687071156861091852) (lf 44535388921869) (lf 44535388921869)) (node (lf 893003) (lf 1153025968949411872) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 139647037456389) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 918833288083767348) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206729) (lf 7674638246268285353998) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074449) (lf 140749300006960) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 112162668904453) (lf 1237015) (lf 1237015)) (node (lf 12013854871) (lf 9298140910026889052236) (lf 12013854871) (lf 12013854871)) (node (lf 6510288921) (lf 1153035863748902932) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543863466033208) (lf 140752253861950) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1288063580436119574) (lf 1135026961925505114) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 13624713411) (lf 140754333827084) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 720660606801412122) (lf 141302345490593) (lf 141302345490593)) (lf 3277077))) (node (node (node (lf 1613957) (lf 3490145) (lf 1613957) (lf 1613957)) (node (lf 6862972516324592599178) (lf 8043591159733843034158) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306960662733) (lf 972854491232043020) (lf 130306960662733) (lf 130306960662733)) (node (lf 1663147) (lf 1153012775078117412) (lf 1663147) (lf 1663147))) (node (node (lf 3154255887) (lf 94566926450732) (lf 3154255887) (lf 3154255887)) (node (lf 11879702701) (lf 1144013269855305780) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 1153029266276384782) (lf 6107619411) (lf 6107619411)) (node (lf 8892402629997261095088) (lf 1153049059767681072) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825475609) (lf 131953878499335) (lf 3825475609) (lf 3825475609)) (node (lf 1405189058262794264) (lf 9298140915524447191126) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1558312547386998810) (lf 6789122477532624715798) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 141304224719069) (lf 990910679236673616) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11476983971) (lf 1080990363332509798) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 140754333990944) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 1153022670011826202) (lf 843875) (lf 843875)) (lf 3162407))) (node (node (node (lf 335877) (lf 3457393) (lf 335877) (lf 335877)) (node (lf 130304007577765) (lf 9371864819434403758126) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845521) (lf 675618013457858574) (lf 16040845521) (lf 16040845521)) (node (lf 16980484301) (lf 1153040262869221412) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731956877) (lf 1008901982968873006) (lf 9731956877) (lf 9731956877)) (node (lf 12148170915) (lf 1144031965579558998) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 6789077440436839301140) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 140752388030520) (lf 2023635) (lf 2023635))) (node (node (lf 12550627475) (lf 1035940071326973957) (lf 12550627475) (lf 12550627475)) (node (lf 173731159187500) (lf 9298167939321234718810) (lf 173731159187500) (lf 173731159187500)) (node (lf 139103053766861) (lf 990888685111476246) (lf 139103053766861) (lf 139103053766861)) (lf 9445881521099734106302)) (node (node (lf 6641602578041397330052) (lf 138547391594616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 108858295500860) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 6789140497428692369440) (lf 57731273252903) (lf 57731273252903)) (lf 3277113))) (node (node (node (lf 1384593) (lf 3375485) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 1080959576134516782) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 6493974567954688507918) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 1153029267886997542) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 963869285229969460) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 131953878564976) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068439) (lf 1153012774004375572) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 17181687868) (lf 2023543) (lf 2023543))) (node (node (lf 14832279693) (lf 1035945571099918422) (lf 14832279693) (lf 14832279693)) (node (lf 12819243169) (lf 9372026976508780085344) (lf 12819243169) (lf 12819243169)) (node (lf 1144037465621479638) (lf 990900779739562006) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3383707)) (node (node (lf 1384489) (lf 918836590108311596) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 122060287008856) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243881) (lf 828750296393383968) (lf 62129454243881) (lf 62129454243881)) (lf 3227975))))) (node (node (node (node (node (lf 286727) (lf 3457357) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 1080966176693944364) (lf 3288670245) (lf 3288670245)) (node (lf 6107521035) (lf 17181925596) (lf 6107521035) (lf 6107521035)) (node (lf 108807751488355205487591464) (lf 1153022670414479392) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7379454317793767374980) (lf 3506557) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 918836590645182516) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192777) (lf 7969714093854136991758) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 990910676418101286) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 1035926877187244037) (lf 14161207443) (lf 14161207443)) (node (lf 828761849185206420) (lf 1144052856300486780) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076770979996205891734) (lf 990893083023835156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 1153030369009254462) (lf 8523800663) (lf 8523800663))) (node (node (lf 120957017686156) (lf 1135024762768031830) (lf 120957017686156) (lf 120957017686156)) (node (lf 17248493729) (lf 9298240003512342544486) (lf 17248493729) (lf 17248493729)) (node (lf 193520556703776) (lf 1153035863883120662) (lf 193520556703776) (lf 193520556703776)) (lf 3293449))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 8855446056262632734764) (lf 1400875) (lf 1400875)) (node (lf 12248998395249496195084) (lf 7969732107153134878732) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 614443) (lf 999913477223612448) (lf 614443) (lf 614443))) (node (node (lf 9887652990688889487364) (lf 918828887084204039) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715651726) (lf 8855419039062914973748) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556937) (lf 1153022669206519822) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 1153029268558086192) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429659287) (lf 117660227510358) (lf 14429659287) (lf 14429659287)) (node (lf 855785096216887446) (lf 8855473095452583051340) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123709622509769) (lf 140752387735572) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007707) (lf 122060556238916) (lf 1007707) (lf 1007707))) (node (node (lf 1297089471455625232) (lf 1080987064797626464) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 945866985711370435) (lf 138003608666132) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 123709890896033) (lf 990879889286758426) (lf 123709890896033) (lf 123709890896033)) (lf 3277079))) (node (node (node (lf 581639) (lf 3211625) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 963872586516316206) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 1153030365653811212) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194605) (lf 7010591500505180471332) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 1144008872412823596) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 1035940076964331596) (lf 11879686313) (lf 11879686313)) (node (lf 14698569875) (lf 1153035863346249742) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 990896383974686776) (lf 958547) (lf 958547))) (node (node (lf 12416393367) (lf 138550948438140) (lf 12416393367) (lf 12416393367)) (node (lf 1515689) (lf 9371954913417183887446) (lf 1515689) (lf 1515689)) (node (lf 121510733373595) (lf 7969714098252183502870) (lf 121510733373595) (lf 121510733373595)) (node (lf 1139548161054703836) (lf 122060556402776) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88253503491431971867082756) (lf 1135033558256893957) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503794375) (lf 96763667513392) (lf 15503794375) (lf 15503794375)) (node (lf 16443580613) (lf 990896381961420826) (lf 16443580613) (lf 16443580613)) (lf 3522861))) (node (node (node (lf 598057) (lf 3391859) (lf 598057) (lf 598057)) (node (lf 8707655931444491223180) (lf 8486484154289517969454) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966939791) (lf 990874390923231246) (lf 14966939791) (lf 14966939791)) (node (lf 8523751535) (lf 999895885439959078) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456909) (lf 1080959577141149742) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1135026965348057178) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 6051252713483388846100) (lf 122610110882003) (lf 122610110882003)) (node (lf 1126035163149123762) (lf 140750239547452) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 120409073868939) (lf 1080976068271767559) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325179) (lf 9371981937213971415130) (lf 17114325179) (lf 17114325179)) (node (lf 16980386013) (lf 855766396733718550) (lf 16980386013) (lf 16980386013)) (lf 17249067249)) (node (node (lf 88859811084653856798556166) (lf 1144052852877934716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 16846143548) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777095) (lf 999890387479085088) (lf 131407277777095) (lf 131407277777095)) (lf 3309885)))) (node (node (node (node (lf 548883) (lf 3260753) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 7896125292435443646508) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 1152999579327774732) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 122056528592928) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033271307) (lf 3408255) (lf 5033271307) (lf 5033271307)) (node (lf 131403519221927) (lf 1035930180957028404) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396716465226405969936) (lf 1153009475066789902) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129722695729) (lf 140752253665318) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 98964099989511) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 8855401037858544992332) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510288983) (lf 120956211658772) (lf 6510288983) (lf 6510288983)) (node (lf 2089207) (lf 1153035866567475262) (lf 2089207) (lf 2089207))) (node (node (lf 2214780943) (lf 1008926172358901850) (lf 2214780943) (lf 2214780943)) (node (lf 140750240546976) (lf 1135039055815180400) (lf 140750240546976) (lf 140750240546976)) (node (lf 141302345490653) (lf 1153040261929697302) (lf 141302345490653) (lf 141302345490653)) (lf 3260685))) (node (node (node (lf 106501) (lf 3473755) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 8855473077860397006892) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 792710504258076684) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 1153040262600785952) (lf 1941707) (lf 1941707))) (node (node (lf 11610988683) (lf 1008900883457245228) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688749) (lf 1008905280631341108) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579089) (lf 122055320633358) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 1153035865627951152) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677910037) (lf 123157785665632) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287171734) (lf 9372026965513663807564) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123159866687640) (lf 7305604289999667413014) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056379) (lf 990906280519008326) (lf 2056379) (lf 2056379))) (node (node (lf 15100813465) (lf 1135030259721961477) (lf 15100813465) (lf 15100813465)) (node (lf 13758963909) (lf 140754333909014) (lf 13758963909) (lf 13758963909)) (node (lf 141302345441441) (lf 1153011674895384602) (lf 141302345441441) (lf 141302345441441)) (lf 3244321))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 1080966176828162094) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132620) (lf 140752253452300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974509) (lf 972867685371576356) (lf 1974509) (lf 1974509))) (node (node (lf 5435957263) (lf 102266258702343) (lf 5435957263) (lf 5435957263)) (node (lf 16174686353) (lf 1144026468021420108) (lf 16174686353) (lf 16174686353)) (node (lf 1531272257321074708) (lf 1153040261392826382) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 811059) (lf 1153030368606601272) (lf 811059) (lf 811059))) (node (node (lf 12416458905) (lf 139650460065918) (lf 12416458905) (lf 12416458905)) (node (lf 105015911211163) (lf 1080981566367072342) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 1153009475603660822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1720444884832141374) (lf 1153049062452035672) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 99517145063587) (lf 1144040758250029158) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044291) (lf 140749300523056) (lf 127008023044291) (lf 127008023044291)) (node (lf 16443285669) (lf 990910675612794906) (lf 16443285669) (lf 16443285669)) (lf 3244337))) (node (node (node (lf 1384583) (lf 3408249) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 9371927869829187059758) (lf 1433647) (lf 1433647)) (node (lf 16040845455) (lf 7010456380421731205134) (lf 16040845455) (lf 16040845455)) (node (lf 8523735087) (lf 8560118003799113007142) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 1135002772535476270) (lf 14027202705) (lf 14027202705)) (node (lf 31339638579237) (lf 123157785542752) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110881943) (lf 999887088138846228) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131061) (lf 122059749982268) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832378011) (lf 1135019265209892940) (lf 14832378011) (lf 14832378011)) (node (lf 12819325103) (lf 1135026961187274842) (lf 12819325103) (lf 12819325103)) (node (lf 15101321435) (lf 7674701301061115166742) (lf 15101321435) (lf 15101321435)) (lf 17248952545)) (node (node (lf 11745435815) (lf 8855220876281263800364) (lf 11745435815) (lf 11745435815)) (node (lf 14564270279) (lf 972881979761164350) (lf 14564270279) (lf 14564270279)) (node (lf 135805189808295) (lf 7010555469509138186272) (lf 135805189808295) (lf 135805189808295)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 9298077842039919706156) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 666609714691473420) (lf 14698504387) (lf 14698504387)) (node (lf 1080992019110232232) (lf 7969849211738563002400) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476770955) (lf 112159246352389) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904807) (lf 1144016572014116916) (lf 105015105904807) (lf 105015105904807)) (node (lf 15101206733) (lf 999890386271125518) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488510795824) (lf 8560118009296671146032) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12147925139) (lf 1144013270325116980) (lf 12147925139) (lf 12147925139)) (node (lf 12416508055) (lf 8486484170782192386124) (lf 12416508055) (lf 12416508055)) (node (lf 66526426882073) (lf 1153025968144105492) (lf 66526426882073) (lf 66526426882073)) (node (lf 66527500640313) (lf 1153040264614051902) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228079639) (lf 1080983766396960858) (lf 4228079639) (lf 4228079639)) (node (lf 1597507) (lf 16845135932) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 1044957169407819798) (lf 123710025179297) (lf 123710025179297)) (lf 3178773))) (node (node (node (lf 1155205) (lf 3408225) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 1144008871808794668) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301381) (lf 828739301277106188) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958059) (lf 1044957170078908448) (lf 1958059) (lf 1958059))) (node (node (lf 13758734477) (lf 1080958477495304236) (lf 13758734477) (lf 13758734477)) (node (lf 91882494582086001678942224) (lf 1080962874669400116) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 990896381156114446) (lf 1728595) (lf 1728595)) (node (lf 141303419117745) (lf 122060556075056) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214797333) (lf 126456320548966) (lf 2214797333) (lf 2214797333)) (node (lf 66524279119897) (lf 8265123247394833252438) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 999883789738131478) (lf 1794139) (lf 1794139)) (node (lf 1711436586065756220) (lf 140752253927494) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11208532131) (lf 1144037459580928096) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 87967574491168) (lf 56630687883331) (lf 56630687883331)) (node (lf 9445746397716005126304) (lf 7969786158045244817434) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227941))) (node (node (node (lf 335879) (lf 3375473) (lf 335879) (lf 335879)) (node (lf 97318390292621) (lf 7896125293534955274286) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027415695) (lf 5682272792713718054926) (lf 14027415695) (lf 14027415695)) (node (lf 2072813) (lf 999903581887250468) (lf 2072813) (lf 2072813))) (node (node (lf 3288604689) (lf 963865986829303854) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 1080981570796257366) (lf 3557187603) (lf 3557187603)) (node (lf 1531287650886516756) (lf 140752387686414) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 2007251) (lf 1153040264211398712) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 963882479503720524) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 9372081014206750490710) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709890977997) (lf 999890386807996438) (lf 123709890977997) (lf 123709890977997)) (node (lf 141304358887647) (lf 140753059430504) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11611218085) (lf 1135039056553410672) (lf 11611218085) (lf 11611218085)) (node (lf 4899528773) (lf 140754334187576) (lf 4899528773) (lf 4899528773)) (node (lf 134155989450916) (lf 140752253567002) (lf 134155989450916) (lf 134155989450916)) (lf 3178809))) (node (node (node (lf 1384581) (lf 3506553) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 9371954891426951331886) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065159822) (lf 990876589946519566) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194287) (lf 999903582021468198) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 102266662068276) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 126456320426086) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631447) (lf 990882087907393556) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072821) (lf 140751984590908) (lf 2072821) (lf 2072821))) (node (node (lf 10805747853) (lf 981902375571374166) (lf 10805747853) (lf 10805747853)) (node (lf 12819308721) (lf 1035951067651424352) (lf 12819308721) (lf 12819308721)) (node (lf 140202699612375) (lf 1153025968278323222) (lf 140202699612375) (lf 140202699612375)) (lf 3227907)) (node (node (lf 15503515811) (lf 837768498280562732) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 138003609157712) (lf 15638012101) (lf 15638012101)) (node (lf 1108016365720617126) (lf 999895885037305888) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 8855419034664868462636) (lf 12416589993) (lf 12416589993)) (node (lf 42336231399437) (lf 1153006176397639692) (lf 42336231399437) (lf 42336231399437)) (node (lf 892971) (lf 990899680899006496) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 783720902088310828) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 9371864822732938641460) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948553) (lf 990888684574605326) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074417) (lf 7674701315354766327856) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5838675991) (lf 112162669371468) (lf 5838675991) (lf 5838675991)) (node (lf 12819161239) (lf 9371927886321861476428) (lf 12819161239) (lf 12819161239)) (node (lf 8120901705) (lf 999917874464882708) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543862660726840) (lf 140752388079678) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1288063580033433614) (lf 1144034161046044762) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 14161584323) (lf 78071969841166) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961617) (lf 7010483408616565243930) (lf 123709890961617) (lf 123709890961617)) (lf 3293461))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 810743598491795502) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 140746884087820) (lf 121510062301325) (lf 121510062301325)) (node (lf 1126030764565676202) (lf 6789194542823244169252) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 3154239499) (lf 1135001673023848492) (lf 3154239499) (lf 3154239499)) (node (lf 132503030849709) (lf 9372080995515052818484) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 990900779202691086) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107209818288) (lf 855785088431390776) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5972959257) (lf 131953878687856) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 9371927891819419615318) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696388194831515674) (lf 720658407778156566) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445872513900345131228) (lf 1153040265822011472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013887651) (lf 1080990363466727526) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504451858438) (lf 90166597746724) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 811075) (lf 936833390257602586) (lf 811075) (lf 811075)) (lf 3211559))) (node (node (node (lf 335889) (lf 3482023) (lf 335889) (lf 335889)) (node (lf 130304007577741) (lf 8043744282121173909550) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966988943) (lf 7010438366023221690382) (lf 14966988943) (lf 14966988943)) (node (lf 16980484269) (lf 140752253648932) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805715087) (lf 1008901983103090734) (lf 10805715087) (lf 10805715087)) (node (lf 12148170899) (lf 1008926175781453914) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788998) (lf 999881590580625428) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023603) (lf 1153049060304551992) (lf 2023603) (lf 2023603))) (node (node (lf 14698111123) (lf 1035940073407561804) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 9371954915616207143002) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 999895884366217238) (lf 14832853197) (lf 14832853197)) (lf 9445881521099197104318)) (node (node (lf 1368103) (lf 138547525812344) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 114355853721660) (lf 5436416069) (lf 5436416069)) (node (lf 65427854647335) (lf 738678303845810208) (lf 65427854647335) (lf 65427854647335)) (lf 3309881))) (node (node (node (lf 1646737) (lf 3391869) (lf 1646737) (lf 1646737)) (node (lf 61026049777679) (lf 9298239972726016966702) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 720654009731645454) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089199) (lf 999907980068044838) (lf 2089199) (lf 2089199))) (node (node (lf 12013707411) (lf 981883683739484212) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 1135039059975962736) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 6789194534027151147028) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 140753058463804) (lf 8523817079) (lf 8523817079))) (node (node (lf 87971266199692) (lf 1080981567239487574) (lf 87971266199692) (lf 87971266199692)) (node (lf 17248542897) (lf 1135030259722158176) (lf 17248542897) (lf 17248542897)) (node (lf 1843297) (lf 999907978994302998) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 2751782949) (lf 963872586382098476) (lf 2751782949) (lf 2751782949)) (node (lf 8560262142083443769540) (lf 138003609223256) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 7010591498306157215776) (lf 66528037642313) (lf 66528037642313)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p31782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8e47ae4f738e5e1b9417382e9202a15527b8c83d1ee62aa47b8872f0ab605942a8854f0c7a1b941ac4f719ee62aa40b2835f107a40f47b98aa91efa2aec41e872f0e4a3e442ab8a9d0de21924399887d0efa222c3a787071ee13e467b98aa90e5e3e427f4c77910fd3df641e872f0ab23df27b9d03502ae1cbc7b98fe8a0031c9c201864920013fa641e89f9208e2a74326876d15763fa47bdc3631ef63c62823c83d0aca27e481a81570ede2adc8228a3f055e3dec75b837f1e314116397823506ca0d52821c2350c7d3fa639390411fd220a2820c565153a40fe2018f6ca07b1da455e5035907a1da43b7876d157a2adc55d902d8c86199c7b5c727205a40d47b5503b892e16ca81bc661206d40e61179037816e09a281ac8290e961df4362900b90fa1cca7ccc88d10513dae393853d0a76188c80541678e5e059c20c8f991ed540ce39287509ed71cbc11d816706ad20f641e872f1ed62aa42b081651efb153c2a886d70c5e1d1a7b5c83d0e4e3df454e84031f4e3dac41e882b0ef2223c3b58ab71ef61d9455e86670ea140c61e88f5a9efb20f4397865d0ad23df27c7c72f1f1d20f641e8f7b06c63c7a817c6730ebd3fb61b18fec9ef70d7c7bd483d86c620f47f6c72f05c20d4a7f4c77d10fa3d9a41ecabb02ae0594554902d107a1c8c7f686630ea23fa2816c7231116223c3be877910fa20ac8164fed907a40bc78c817518863b94397890d05c23d641a88771045e08e44fc824904963a8c72b82cd03b920f68178f7a8ef71dec41e4f7b8e5e3dec51f8361157a0b847f68f58a05f0d7c0ab8abb0e460d9c55e8365147e19bc3a8888b111e1df43bc887d10560594554902d8a7a14ec30e86c70e6540ae28784e0a0530ccc39cc2ad071514be32587390e9514ae29580830a5d14260b28aa88a07142436e8502a04f19d431f5025882a104401650238e4a1ccc7f0874d8e4a1c14335874c8bcb16f42f24f719ee22a82810c67b07a21c442fb473b8de21cea39ccfe10e71407e10b82110ba54076427874a835f06bc1a4838e909b1df4426862890631dec418501b8e5e1d1a80cc8811055405e20c9015882e00b2809c40f081600b2808c36506a1403e3a58f9b9f3620aa806c8431121402e365874a900f217c40345638ac619743a250098d2a216643f888110b1401e7b18856a00b19847df500388061c94800c88f0ef220ac445877d10fa1ccc36385389fff199c7fec7250e993fee1b28a3e9ff3196c7df4fe19fc2222a7fbc2e11fd9210e43988429feb08a415782809fe718dc31983509fe31d4c7ef82809fdf18a4417885f10a13fb631b863306c60d427f5c0b704d53fa633f8abc9fcb18ac7f24fe7897e15323a5c7250e953f9637b85d29fc720a47f0c88d10f91f2e42f87ca9fbf1f2c42f88929fbb03ec08d4fdb867a01a43ee878590aa1e127ecc2e50dce041c195430f809a17a414781fa860f0c1c36c830e81ff040407f86e680bb017c02e808b014d3f5e16d83509fab1c540954fd385b20caa7adc7131eb53f4601c814b010d3f3e2f6863e9f9b06dc0ee8fcb8df60c2a7e4c04d045608b40fd4fc7842608441324297852e0d3c7e2c1bd04793f0e2318fc107a611641cd84489f830fac1f684489f7f1cbc117863e9f7b19ec204863e9f77013410a80869f73082c19c40018016000410481c69f6f152c31f4fb5881a18fa7d9c87b0f993ec602783f1010d3ebe71d86911c513eb61bd83771bf53eae1fd86b10c2d1ed643d87b48ff321e43fc44a7894e021a7d4c68106da1d727d3c7290cae1bdc3a04fa587f6021a7c0c72d0ade3e027d1c07b0a593e8625c850f09bd3e7e7c385829f3b223441a4f9b8ef2223a7ccc6e50aa93d767ae85549f2f197c1344f9585b60c327c9c50f0b053e4620985509f1f0d4c1aa86d90c621d1a7c6c7150dcd3e2e396840d0aa53e26394865d081a1d1c36b8552945f28bc5c24f879ec620d27c2c3ad00593e0e39684bf0aea3e06209854c9eff1cb425f8575082615525c4c6f30c960d6c39a4b4985c20d42517c6ed145e2e1c3948b8915ea2d241af836114f20b8411a835096932e2437f87250e9e222c3be886d106a2bd45178b870e52146c38e833306c60b841a9858503420e3c5a4816516c13df637b8746945f2e2437f8725145e21f43be888b0e961d3c337835f14f22bd47bdc2351eeb0b84593c72f06a128be3758b890e4a1ccc324864b164e28bc7ba8af49ef30fdc30b4f758e5e3dd41178b61081a05942af8f609eef1c947bc4f758dd62e2437f87251eea3ddc7bcc82910561df43bc887d111e1ccc30c874a9eef1cbc3928f7711161df443e87330c3a192c29e8a2f02ae08bc1aa4f778e5e1c943a582e10c4619bc29e8a7902ae08d41ac4f7586c62bd27b9c22f05c20d5a5a4c2e106c61cbc5a483509ee3104c25f85549edf1c9433782290e9a213e314888f1102213a7b6c7271ed712ec29c4f63911a222a5a4c72f06a6055c1178a2f0c6e1c9c7b18b870c963da443e877d105214f45a4853a9ed3192c7b3c6f10e652d263118727097a1b1c3658b490e6621f43be888b0e962e24386857b0ec13d8e397835302ae1c9c7b18f65897614ea7b1c23514f220ac3bc888f1ec61d945c44f638cde1d2c37f8b849ec3154c37283569ebf154c7aec4c5098e00b27adc67d03f217da7acc70f0ec1) (ReplayFast.packedGroup 6 0x3f321a8c72b06a121ae321900290cb013c7e1485f8e5e3d8242ec5bd21611d4e392875290ab16f483f48538caa425a428c7251ee1212e3348ff4908319847f5483f86f23eb2089c031022517862de85e0839300cc0e441cb8066072a0e3c033038d0eae01a83aa815700bc05540a7805e029a054c02f015102b601780ac8247010c09140c1808203020f3c04503cd07a602281e883cb01140f241cd806607320f5c04503d50eee02383ba877b011c1de43b9808e0ee21e0c04707810efe02383be8e9f1c943a745e38b7a178a40ac88110291b4644686d0903b2234420480f911a20723f9c8550fe51ee642a87b88f1f21543c747d190aa1f423fec855101d004643580108fe321ac3f847a590d61e923cdc86b0f351fae43587fc8f8f1fac3e34825907e209240dc83f10351eae41f87aa9093217c428483390be217240bc87310e11fde43988168fd31fa43fb48118fd2212a400c7e910211fbe3f488008fcf20cc42447d390661f9a3e0c8330fa51ef641987c08f7720cc3dd477590f61dd23c4c87b0fdd1dce43c87728f0f21e43de46d190ca1b42314c8530c5101a63c480688f031e1c034477f8f0201a23bbc77f00d100463bb80108eeb1dd400847338e461cca29ec7270a7914e639385388a771c9c29d453f8e4e14fa846c72b2119429e24c90a6a0db194c83650398cc240e27f3c72d1fcd41861159060a05f1cac81745438e52150a7eac04b1fa90c3e109830e9fbb00e47ee45638e52158a7ebc72f1fad0a5e05082969f57088c7d54fa98e563ea20fdc04d03f50f4e02783d28ebb1cac3ae475f8e561d7a3adc72b0eb51d8639587609eb31cac7ac45518e5a15422a7c72d0a9d0d6639783588aab1cb42aa454d8e5a15322a9c72d0aa53e262ae8f888e871ca43a1412b809604aa062c049018902e601b80b8823700e408d41dd807607721d8c03d07610d4e397835286ab1cbc1aa43578e5e0d5a5c4c72317111d1e39487468e8b1ca43a247418e521d0239fc7290e7d42b639190aca1571c8c85550c18492091461447738ee6004283ec3d920f942fe062809d013e18fa85ec06902261e643c04db59b6a37ac0c58c98a1770f4c1d186e6a17308ec11c86e7216f1304261802ca16b384c77885811ded42ce0c38181012a02e2858c66b0bc542be024804d054942b63938ae6a1571c9c3928b729e5b013c28147538cda1c143a94b4d8e0a1c1c5a64e7d9cfa3cb2854c66f0cd629ea853c675214b102423b4de39bc633bc17c8e02a147012c0268330a143369c6a48195191141b633a84990d7d3e3e33a906c90ff3e3c43f509f82723f6a39ac7230e691f1642f87c4a13b394c68882f91d891cde3918736a13719d425086bea13300e401b80150026061c0bf8f238a8a05a273ece7d0bba3c8a84bc2cb04d93e5601c803b1f29425631b86bea12712dc37350918ae216e283dd07b00d1423e034907b01594236339875ca1170d8c19550898cea128435c50878cea1aea842c6710be5420e33b82c50d7542061708328a0ff19ac2f0478390d61e0c034507d892641a68348068a0d701a483581c69f67051c04347a190f21e82433c88110ce1b423ccc87b0f311e2e3c58fb3057541ee83a8780a0f31ebc0d344b38966021a434c87310d21b423cac8790f2941de382866b08ea0ecc3a9900d0bc141d643d878aa0e705440758086a0e303b4043506f893215aa836c4a50d7d41ae3da8780a0d31e0c435880c8f6f21ac3db506781c6021a832c153010d418e16782cd010d418615f905f8cee0a9a82ec133028213827b6cf6d0de21874399505b86620ca4081814702553f9e2098fe6a0b3154c31f84c7098a08c482bc22d0059415617482e72025414e395870b0cf21d727cec58710533e744144b499526142455e8b490c6218b4315836706a30d443ae482190e62082828c0ef010d413e15e82a6908b217c422504d8a1e3d325a4cb49157a1424549504b8e0e1d2a823c87d11172234445874aa0231d9455d4ffb906e16127fcc695055a0a8a5a4cb4915253dc625e853a969318c47b887590c5a2d227c7c881106d3da6382866b0e953d96209863e90571a0c31f47798e5e08d417090108a13142451f82350e5e2d242848ffa8a8719443b587408a13150c28487518a86055c39287510ef220ac7b2475186c219bc39287509ecf126423a4751911e1d4241ec40908911df61fb80868a87150c55483610cde1c94397875111161df443e883d1ece2aec8008a9d1ed227e41178661016e0d540c1837d04d13da63928f689ecf20f41b18f8e907b0d8433787250ea2223c3bc882b0a862aa441e8abb097614e42018569153920f61b0866f0e4a1d44445877d10fa150c5549001153a10247b3454386c219bc392883d1222243480b8543208e2aec3a8888b0efa21f47b3cf670c96190c4fc8ab70cea3fe2823c90d1222158480b504188fa17e435c50178e5e3d7c1ab8f6105ce0ba480b47858f0a01a27afc72f0c7a08e411d8f5e9ef71ebc3edc86b0fb520f641e8f7a8fbf20cc3ef500b897a13827bec6530d710d4636f8350907b411c55d8f7d15521c9c41e90410aca20a454e877d0de2192480550498cce1d2a823c83d0ace3dea81ac6770d7d21464288628a02b19547c8c413204d3df60b2883d0e5e3df420c855b0aa13df648689111ee61cbc1ab872f0c7a)) (q (ReplayFast.packedGroup 6 0x22548e7873d23a5475633d871107a217c28e9c2e106c61c548518b2721ca42e44e889d911ca474637f91c8a39f14dc8e6c57d235b0b841b18ff70e2a453c1a98b2721ca428c31e8239047605bc0ae838f07220d1c168807301c203bc0169193879611d2513c8790a6e289c8e691930afa46b457f5193897614e42019192a35b438c44791aca39b0b841b183532397055c8d551c986c21d3a513c879144d46b65808aed1ed228bc1e88f5b149e2e1e1b08b86944f289c8d68afea38f0d048e2c2d91f952e1e3379032944f289c2c78770944f20c4443882d104220bc3e58a270b1a16442b88b8717262d4425e8b8f0e0e0d8c170851109be0ecc7fb8b2721ca0e44113863d14fe0ab423a83610cde02ec14251c386c645be1a0838e970f0b841b1914f0de215948b74a278a6e20c444a857d144e2e4c5c786ff1ed21d3c5c3836107a23d6c53f4a2786c60b8438a90a3229e14dc2b58409164e0d4c3188239047605d40ae8a26a35b2c048d08afca2df461c399516d8eca0d9c8b6916f0e8121e68da8879235a1d9457f4fa98e1e3ea28e0c70110d146be37c874090f31cc429b91b50b1e15ac3ac91ad0e1e15ec25d8879235e14ec56b8aed15fa438c287870321ee207c8dcc189201546be378882d10623e643fb8887106a1ccc320864b237121e625d86f105a646bc29c862515ae2bf43818878a37f08ac13451bd8df61b9a8ddc2ad03420e2a8dcc537140e2bb457e84bb016e146c86984d1099a161423e810f07520684226817f0c7a103c1348169070a040c19551af8de220c444387330c9619047cc8835105a1fdc17182e5235d46de115863ea35f24ec49f8a0715da2bf480984bb016e146c8d751b58e1e46c61b59174a35b46b48d851b38e1e45d28d8c2e106e23fcc2c785370eca2dec2b58b8f09761bb428d8353164e055c0ba86310c7a14ec4168f990fee20d48d7c4cd235e434a8d6c2e10e1e0dc485191ad1fe546be23e83a9089946b6398858f0a6e15ac1a98b2702ae05840ba815d0c6218f411782392356289e37888311f32221c41a87330c96289c45b8a3121a600b423e83ad08993fce1b882e10e1e3fca8c3c649230d46ae25d853aa353076c186475f8cfe1d7a8d3d0250c7d43be37d90eea34b1ccc8d1cfe10e9d468625d9144a33f1c44373513d8cf644f28cec65923371bec2e851998c4a14e28afc68122bd465e3258732a32b144c38e51938aca2b2253cc66f14f145f61b2917ca3230af41c8518f8a2213828c6c5110999462e16d8356a313076c2e951878c9628528c2c2db06a5460e11d8354a30317e42f9517f845221328bec2351fad45ee05b866104560af41345179831206346b848798e4612ec43c86d110f940e61569038a2ef02140408534a2eb19fc3ae502b897240aa8b9c6eb21b545c631e8268a2df18ac3188350a2db1b4c36c8ff39fe61d728b5c681046a0d428b4c6210e95459e33f8760a2cb01ec25a516385b60c2a8b0c36706a5332e6c5818f19953f9e7a38fe70a55457e1b68760a21712e4885515d8f321dfa8adc1db0cb617620b3c1671ee60d4a8acc07b0a69455e37890db1fc640fa8aac40d2265454e32f8746a2a31c1c287874f1f0e16128a7c22f164d4536206855f0aa5452e3fb881710d21344178871ca2930f9c1079069a0d2123a8a3c831112a1d3a8a2c6ff0dd63dda8a1cfe90e65450632e85690e8d449e25d9126a18f1034863513f892e155c2db513d87a211c289dc6f10e0e143c89cd12d0b0944be2f885f9225d44de1cf83b0a26b0d9487251338cc202dc227513185a61bd443451278de23dde8718f770a72223c893512f8dfe1c64437886d10ee40647b1877b0a7a1d3c0c68584a25b20dc41a8fe91ec644ae39986190e9544a67b18539224f188c3a551258bf20ecc2f85123906214ea890c5f90a1a1c6288fcfe10e6906ee0dd81dca02f059480b511d9036221a88dc18909c144660c48d76a22f040c7ea51158996349a889d0190a7144461d98470a21f06b42dc510d8de2436a885c51109bd442632b8744a20f220423a5105903a21b2881ce2f1c4613746a751018cb20ebc2e850e18cae438287fc09b018943f67f4886ea1f7054c29a50f9845e0d5a87bc50f1ff7438c7fd50f58dd6146c871886f0e3943ce3e08780a1e338ec71787171c0d0ae63c087c1057143be0ed8308a1db223c80c903ea1d73f8c39a50e98c961cd2873c5650b75439611a8b26a1c740647f488788f43048c3d08776a1c31bdc2e850df892e102423842c385860b0404350dd9052161286dc6490e6543663868fa8a18b104c86250d78dd6435632490cb1fc61cca2acc4130ab21532869c51b0b0543462b4865d0e89433e2758532a19b1dec2c150cb897a43262018538a18f155c2a6475b8cfe15cc3ad50c58ab61532861cc8f032231aa85fc70d0af63faa163c2c9058e021a858c7f71059425e376851b0e31423e201853ca0ff1e043e082baa0fb192481150778ada416e25f854ca0b3144c38c50038ba2175436a86fb043218fc12a81dc9f8702f47e144738c6a11ca7face8b0bba3cd27f8c39b07a53fae33f875a9f9b09ec4244fc38ee61dda7d6c5110e313dc639290769edb011c83e4f61805e423a7aec72d20b122363928ff08a5f1c8c2974881809242fa43dd0a320b521e63918f6c90e71cb47ae48718076) (ReplayFast.packedGroup 6 0xbe408952f380560f340fd52f184060ce2977c14909de04aa976c7810fbe0ce2975c04507ba17743c092e98f7a07a2973c4f7020e04aa7d1c07f1f454b962098552a5c707ec01180c4a5c307fc0d981caa5bf088c10d85d29f4b03bc7d252dd806a0f843c252db8846035405652d985ee04e408952d787f214d296ac7b525a71f6419c47418cbe1dac3a052d185f647fa967c0dd259b024c06252cb807600dc13552c98f0a1c5c3ee833ea58f0344962c08b014d4b0e0a68534a0d706cc83552c18f061dfc3c6922b8f3248aa95fc15307de14d295ec0d720fd4aee25e853aa5731f9c3c052b787e603a421d84b4a47f03a491f50f3a1e60ad295ac21303f54ace37b8746a563058c0af802ca55f199c37f8ffca3131bec8c452ad821205a2475c04311d631aa955c7810fbe3ee2954c62b0c620a9a487c65b0ba123ae47586fb008e330448792a7199d243e9518c55099632f49518c5511d6171c66c88eb008a326418b8ca70e2e243c26582f9197a173c64a48eb808e330447592a7829213cc912c3ef0a61414e209847689ff13e427f86e691d7011464c804719822e8c47584f909fe48924f0c7ad0f32044a475cccf008a32640238cc1254e17ac66c831f062e07e465d9053194e1c5c475836113c14a9e0228c99008e33045d192a7063e0c9418b8fd902554a9e04183d307460c9491252a59faa4892951c1431fb94a860db81dca41312f4904529f85c21c4c19542e785ce08e4593529d8bb208742e8529b8cb20eb42ec52998cc209aa94bc38f0d6e0e2a92bc51b0dfe495c2c2529581be43fa949c6af0d4a18fa948c40d0aae15427b9c6e51ee54a3e31e8239047621ca946c4bd0a7d4a2e16586ba9117222c4365289881a1532943c51b1ff54a16436871c9eef1c1c25e8f76a507447c3a546c3a0c61b06361862b0d814a0632984ab0d7131fe0cd8c7e9ebf051409543598dca15042a48f5f06b149fe381851324fb1ccc87e8718a4f7178438c83b30a1a1402938d2710d25207640e887ca4f3221441986929ee7155420c8f72a4ef12fc280527587a21c4428050798f0641e288acf2b222a3d32513c72f144d49ce44888170e31431e2b690c68f9b034c15a80a720ea1f32938c81710b549be30586710d7149b69008ffca4d744dc1d8839b0a0149a641c8582a4cf0b6437352658cce19142418692a4c717e41568694a4c31c4c373525f8dbe0c2292ec1db0cb60992906d20d1121218e3e38862a4b70b7c08b830aa4b317e44198694a4af3e1c3a55255a00e1d2a929c5dd1ea9494625f914ca313196c8c4524f8de21cca5baca2f16e9493625a80e308f53ef67de83d2a497041c08286e6a36f102434191b6a45319f41514453829248a2225c4530c5e112a924c447086a18fa923c11306721f7c3cf5245901a1232353c6310c7a113a34ec3fb096a1a9c34e863ea4870c0c08d44798c9e185a239c47308f135fe02380431afd1d8633c8760856f1e043e082b6a48316047a647938fd21e4a7fac0ef09693d3e7fa8f4ea47f10fc25a51558abe455291ec62b0c6a113a91dc51b0a1e286a8dbc661236d3d5e3488f56a013190c804523987ba1e0a91bc7130cfa07e42f952358df21d1a919c42f088218fa197c2090066010c0998784864f0cbc36f8326a4631024227521581ba4852917c1090dcd48b62cf852c8f77172407f479180ca018403381c70f761e7c3c8922b82260024053522989e604aa913c31906221b9a912c31d0dcd488e3db92218f1a029a90fc39b076148760e587b383d21e1c3d9521b836607a290cc65b0c7e09642e940c181120302804d0090e6547d681291f4a42f1bc439b477d807a1df290ac0930171484e20492118aca44ca907c4bf0a09483640b871aa417209443b52098e06144c26f4df1819a032c6f8449181b2033c63e448b891601842484eab9bea3ac42c08eaaa40f1bb437a8abca40b42dc28252038e0a1d3480688549fe30fac7f85201902e22428ffc1b3038d47f681991f99f0e161a271c4e30a8a3fb28e6c3b309c91cf639782e11f1914de25c84d089c7138c29b91cd0b1e15f439e91f8a3f719ec0fb85f68e7b265c4ca873ca3f347342c784e30ee147de08987990f45473629b84e316da47dc2b391cca3ef2dac17087791fda0d8c8a78a6902de287c1b091c30c962a9c5b486f310f147d633d863ea3e7083483f51f1840241fa8f7c66f1ff947b60ca8c8089c745b42b9857909c546b6170832a89c714dc5ac8b6b06ce0b84387914f143e192c2bd8ff316721d5c5b486eb0a261c0c3998883110e208440b877b0e3a1c642c283330bf20684194832b023a1de427191cf07160ecc11c82130be207ea39ec72f235a0b8438a83630e7a476a8f5c6eb0e6d47a637890e8a2c30b848b051e78a1e16128f2c78f0f39478e1d184c8a3c3100c21551df8dfe1d3a8b5c37322d54776287851b169d476e85c8b26a3b307e419851d3820604aa897c6cb0c4614e2849c895110e40cc3a786190d8a1cca513c2e10dcd21e637f91a48a6f21e429b8a2721263e9c2c7857d0ad2474c5808569106222547b4871515da2b2457e8af50a36100c376867b07a244ba8ebc65f0e81474e81f8ac8a127159c849488d8cde22328e7c2e106c62c9a849c5370afa473c8d687290e7a0b841b1871506a6055c849853aa39f14dc2be87291062))) (q (q (ReplayFast.packedGroup 6 0x508634184130ade153c119863e8beb1c4c2fa53e98dda4fa28c6c4b92319219e37688669ecb1a0c7b2541f83f20ca291ac65d24693eb63818faca83b1f14128541b8e1221a2a0cc7cb10660a0434a918183be4602a0bd2a708e550560ef83330651219e2de870110cd43e616e90f88be719e438585f2a8270ccc88254118a221342a07c0fd023550361fa83b084cb074c13253f588064fd2a05c57322cd43e611690f8a81318bc31e826aa7a74f4c0b45407807600dc131540582d203f40c354038d020dd47ac5401816a02c406253ff883a1a5a1cfc39f27fd463e381918ea7ff0fdc1d853fd892e48c29fdc02902d148be9178168a3531bec8d44fb58ca63ed29fcc71121094fde07380b8a7eb3fbc84753a982e209aa701ce032752358a947c5fb0d293dce11a83548ba74a3c7b98356888b1bec2e944338866111431f53f38c564fc631a8448a7df19a434a4f85830e039c85945d38cb217447c285d2a7db4f449eb83b0a7d70e741d84801900201a29f4c7030a221c729f3c14d02354f9602783cf00594f8e10a81faa7c30f3c28053df9fde14fa9eec6830545441e31b863d220d48a60a4812aa3b307e491444c98e2647621d2c3a509914f6e30b85d2a53b0ec47f2d29d0c2e17422f4d2a10bd23f929ebd3d1010a0fdc9eb53d9a03e07ea9ebc1dd0ba5441638086650bf6178c882871aa7ab191c12853d3804a1322433c7270976219a7bcc5d31ef217627c2c1d51f094f462ec929d03b94f3e42285e4a227412c25e9113111d4f3616586550d7d4f2e72c824b1889497e369925ea793051c09552638cfa0a8c93185f2a78f17e434a53c5846607cc0e053c38ab6153e9de92b10a9e154426393c1883200b29dfc1f703814ef626284170a994eee20680b72773198422850f983a20702256c2db21f1129e25684a6a41b48349574ff98cfa48dc0fc85f91ff14ede1178f74a76b08ac32a863ea427125c90953b38ab6405a88fcb891fc22e1a863c4bf218d22263e388888967447c7fe44b1896212ca9c9c2212725476e39791da9ee316f47b8484f8e4a213a9d5c63927554bae10292ea85ff052c17f52478272491a85cc72f217142ee02790baa71f05049c753498dfe4d222b1c76d0ac521c61088870a71308849c45071809641c29b1c34126c50aa610f82a8a5eb04e497a45e9842e17a2055c0cf01554b460ff92d088f30ff423c53b18446185a89fc56f227d4ebe1fa8530a567196495953ad82864c3a182c3f5060947fe0ff91fea487052c921526f8c9e49ba8fdc71323f5030606480c09be3033c6f8449181b612428c3c643230d15662b7855890bb1c1442e48558e0a2152966c0dd259923ae02088ea8ec31c2c3b0515b8df6456a427c5bd109e1d329d5d22f014605a29d4c18f19494e9e1b88f74a6e30b7c9b85055a02641540ae8356a56715a49595057816e10347ae84510c7e057c0b183ad20ad4a6e15f91be90831bec0ed8841253608c4116802d05be045c18653a58ac24d7a9d1c6f70a854e867cd8ffca73f0b641a090eea73b1c4c2fb539b87fa14d2832c21f20c94e6610c81dca66f4cdc1d8539787ca036c3bb539587f214c29c9d0630c2d4e4634190fea71f1c5c19e538d8e2217d29c5c043026a1e0a8cdd19b03b907260d981c8a7131aa49c3c25d05a11e4e033805f015a1e4c1d553858d0611d29c1c1410f054e0632a86bca6ff038487f537d8c6e18f423d537ba0ea4ce299fc0e9267d4de621d931e9f4b08847d253778146028431f537581de088435a82d0a6e703b425a537185ba00b29b7c6750812194c31f536d8c92100c2125071828a41c29b5c70d211948d62b49234a6d30a549b3c0e111014d9628d871d0d96133242cc8590d2d4d8e16c83088553086c13142a1855218dc15053618cd20a12426c5bd0cca21329afc65725654d767eb86f90c621d1a9adc2e106c6453a9a9c14526a604ac263854ca6b3074c0e053578cb2113a9aad0491f0e16229a9c14526a34b9c8e985528aef12fc2bb854ca0bf0b1482f534f8dba0caa9a6c3411fa54d2e36c832aa6931bac94153479faa4b9c373534589f604aa413c767211914963c288270a494d0e1d8931f073a11c29a0c0d920f14cfe21d80b8a67b10ec1d8533b81320f4a917c10b245d4ce604480c901514cde32c85d284b3096431f533583660792999c3ef010d2006400848ca6631fbc03443bf8eee1fe41df532f87de054427585970a594cb63c680a92657106c1d8507b8116035483d931a84db168c0a8853484c7098c318826ca653009c0fd926185ca49822f4c5e903f619dc30b49e18b0227840d343b987320ee2993c3f107a54c960a9932387fa14c2990c01b002a0fcc83851bd85b246f298fc39b07d60ec298ec3f50a594c6e06a842301514c66386857b22cd4c5e1ec83b8a62b088c0435313a49604aa988c31b06461b9a987c0fb02554c3610e8fb0a473011c91c530b802a006c043530980260064043522ba0ea48aa182c44307610bfe08d82ff060a1b9a04cc67b0be5025e04b80990c7d4c1e2779302a5430844950530580fa021405c8025076102ae044842301554c0e0a491d2a60300dc0728086a5ff115c230863ea5fb11cc2048471247a4b3634192cca5f7193c84452f99f4e15aa232c46508da18fa14ac28b052a18fa97bc0e9085e026405c52f581ee) (ReplayFast.packedGroup 6 0x14fc3128405080e21a416a82d700221dd43d787a3033a1364288852b0afa3c4a0cec123033a02f40cf428190b61ce45c186ff15e20d8ca69917d1fae461453a822702ae47243378361112622543e587ab0501067609181a70339284e7c1816f1efd1e263a78b8285030a0438a852b168a15f42888f1285030d0416c934d065204740ef819d23760a0239cca1306c6284c39c885b0f122bcc37f835f0e461bb41b48a4b151a19bc7fe8891111e1fdc40b8fe921b62e245628a030abe4eec1d4918f0a562b4c25c851127d2134c17882f72991463e2af8f82954b18dc134478990b6284c57986ff05d60d7c3768aa50e9e224444787f71042205c7f493e91f5a436c3c44aa5954a2b4a82ec55f25111e2610787030a2212e4376918f09be417409083dd0672491c3ec84d30f120e641d551a38e5a12fc856c71523792fbe32785d0953707cc1944a1d8dca508c20b855494271ce4a6993a70a5642b437f87390dda284c56984b90a2228741b08a8d1496497c86d8b89158a45ec5014a1d8dfe1c8c3768f1117de46943a7855f0c9222448a58a9a942742b49d386ff0dda284c1b08ad3149612e4288925f0e66192c9cf8a02942742b437f91a3274e1ce442d86ed21b61ccc3259499143a157c9cf8a12a9334e9c9a6930fa61e471a92fc88310fa20847b19498943b0d0416c86d30dba1c4c92f830b261e0c9c0db821103f6104c2a9816b071e28741c55491a7ca509e1d683a68a431bb429083370e394f069de93c10a994e9e39c94d3274d10660b184190aa94e9e39c90ad0dfe1bb49d3855f158a192486d887d1ec6509c1b08a4b20623da45755427a0463ff4575866f07a23d6c5255121a3aa448493a53a79f061ce2856c73910b6534c5794b378caa09a2552c7150e7212fc39691bc945718dc81b4a1d858a1dc239cca2b06c628ac42d873905c21bb453284bb228a453c50e4a658a562d7c59b85110ef229942be83611e251ce6515885b0e71179633585e48e731c54376873909764514170914f0dda2876516864b06a61ccc0ab94c08e730b848a78b5f143a1bfc3258f750ef20d4c1138a650cde0d842598ffd06b6224c55287cb06820ca40ef9427050205ac39c4b7b857a0e2a515d49110b7534485683710e1e209c5bd935b1456191c4d882e121464e9c3bc916105ce3fdc11d8a7502ba00b433482af299e2d1443d944d25e653542f894cd0bf2216aa68d0ad29a65342a6ac77905ce07eaa69c1651fd9534685683710e1e209ca6882e10dda1de48b082e71fee055c0ae887b289a07eca6986430e66220c43e94cd1f3246ac59b54d396b22d048d594cd1059513604083472899534685694cf86e24c62955c20b255542b61b590ac8aef10342bb50ada15a1c3c87654cd8e06144425c8821102e137c8928faca9974a8c0bf54c98dda12e4288870317c221a2a63c5fb286a40a434a54c58abe4eeaa61cf992355476611582bd23b153067f191aaa15b52cc1b59319215a2bc43768aed0c862b7c25d90e30e6621bc441887d0fee3e6429c91ab0c4a2b4c28887031f5a4fa4268914b0c0252fe07b9246a97b06040c3809502d14f6e0ee93d727b552ee9eb9465010d52e607594b784260b42a5ac36b263152ce387836b104d508e1719422a9633bdc77f87171d8952be07190fea59718f420b8419259600b2a56c5111e9952ae0b28f7e861b00ec01c830ca95315847c150ed8af2459a427c66b109d356e876874e993737bc6ad818f1935529e44390daa01f403c81f54a58c164752a51c831207d52866928f4b09963ca2a4fc55d0e8d527643490192331526e33a84990d7952667b484df15d60ecc7ad50858e264212a4bc21103f552562be8f4c944f1bdc51354939dee3ba42658d10a9232b7c57891a115e54ed633b93b4a91f0fd429a548d816e060a821c72b0d02410aa45c165230952262bc9402a90f38bca42cccf031e363aa41c5791fd5520640b8faca8ff182c35e547d8abe51e42bc947ba802429aa16c40d229a1314263942d0c7d51e63298499246151de16d946ca8eb32dc6b9818f1c3151ce24c94718812113286ed0dd235551bea048450a8db0dcc872546b85b204641a2830aa8d319e42f8546788fa11caa32c03d00761762a31c10f034205fa414c829207d518606f8880a8bf12ac908541189725042708c7171c21517625c918ea8b71034227541da83a2212908c40d2421043609484c3021951663898328a8af182c91b51c18b7a4702a2ac5111f5a514ea2384cca1731c5485c50efa3121acc877542f8ab650baa28c67b0be14c3e08c930ea8371bc439184b92835498e20985509df33be42c7859d1c193be670785a91df107d60fa9262a89f1964226544d82560caaa25c3e70f0551263418476a88f17e41d485d0a88b013402785f6a51f1994947544382ae14ea214c403085151060c585390c4e0a12a1fc1b7065950f60db81fa8bc719942fd87010bc550ee07b8112a87300c401a84d4a86f20343f883aaa86b17ec380871aa86719642ea5431948e4754526541b8b7a506a9e2c2e3278950be209856f0aa150b611b8233005921364268856a857043c2685429899638aa353c0b70d4e40daa13c871060d4b7e25f86e6a1df1bec8ad918903b646a487792df07ee098c0598fd0a84b00ac1d693d0a8470b940164fad8dda3eb242dc85b0d29)) (q (ReplayFast.packedGroup 6 0x224c4198933126e497450292110cc211f42cc869727860ab41168264a4bb0d6c92e8a8ea8bf1dbca8e5421a2222b54a8e90410e0e137c563912715c2155c3a5888f1fd21bc494191e90c862814a2f8af48aaf155c3968933126e199c3378af5149a194ca10525da2222b54a8e904109be2b1c3b78af715ea2bcc4488659238e1bec92e551d89be2b1c8888ad529062bec383912715c206b489f54838ae6549a888d4832a3a137c56390c722222b82a41c4df158e431c57090412223468457b50418ed22bea26fd10d10fa3e6426f903f15c1137e82093cf15aa4104886887d1ec615bc26f911129062bea888c70720922bd43b784a11e89137e56a84df0a222bda26fc47d208215bc2098ad50972443443e8f6311062084a418afb0e0e1d2c26f86632221520e3b4870f2905410688688870ef6220c41086490de22baca9c8ad51f26479c2418af50cea193c57b870328ba41040c88767234a2beaa9ccaeb221a221c3bd887d1ec624cc49b84130aea3dfca5a8afb170e29341b486832a6a160c23e848308e22bd41e582c5256254de0f98233054554d628d8af6aa670b2c81b553185962cda849d00121261d3c41886cb219154be43f8586aa5b4ddc917552b820654a604d8168aa4f0dac3af531587f64c52a92ccd7031e36623a2c5610e89519e2c183b328cd44b689686eb15ed3fae3b38feaaa4740cca90d0e3111d547e37687f7102e1334a798718aa3b42fc57d551b878a11caa8cc76515f1429623e90a496831bb43218b411f59156625f8558a0d707fc83555179d6a340c2658ea6aa2b388471784cb19e1544e25d84ccaa23102424c84489efb126433a8f7c905708d441554a79062529a3e0c7c10569543e2018848a84b1964a124fb58e5a3ed29c7c20f271d51fe327947e96bb1cb45ae51d986d247622f2c7050bc951ce3299472a77f0b8c9df53b187fa4ec2a7fc56102ca0d5c36c94ff10bd452e377914a968b12ec5a287350c36187442d54698e1651a235dc2cb0d754fc63bd93f0aa1b1d9c817550b84320e523b1c7632a13159c88447438ace1d0aa83c83521a554163fb881714e1540e32b94648d7740dc31b86ba9457501c396855f1455540630585d4a2b301fc8ac54ff8c5e1d1aa76c76d29d949c633285fb24e153f641b8582a10717e484154fb8cca1a4a820c51b1106221c40b877b212e41042c154f9816e098aa7bc36d263153d632b86f70a361bb43fb881728a553ce1d485f921c153c63b490bea9df1d9485f5271a4e2425a81dc5712075514ea299096a9b7159ca6d450b8e22142aa76c5670e8953ae15f9380a9d319d423a54e78906191434b54e58cce1a4aa71c645142d538622e863ea8ff19c4a3f54dfa25a160a8d3c675234d537620985549ecb1cb47b2549f835a527a37cc6f90a85536e3b687438df21d0a58bd1d5162d53662b387a2a7e3120c2c152818ca612ac1fe83f527e24a02a6bc4a10b720e5484d86c10c5e44f423cc22308f1527e250949ea9a3144c2c154c987d21e0aa63c63d0549527e2ad949e8a170f4428550838ca21dac841549f8ade16daa4ed48d02a616d2a4cc4670c7d52460d68390a91b16d49ca85b6a8ab095412e863ea8a33f440c3544781fa4f9a1e4c60f0e2219c41e485f0a85b42dc80994910059103e058840f089d4eee32c9013277600b2a0ac165285d504633294c690ab17ec42a53cf8ab63e0a9ddc3ad089129c63768a70a74f08a4157824ea37704540aa50b1803642c235dc653059646ec35d44078ce2101a98bc767217d497e32f8744a4bb043c2694a2b9456415a8ddc55f016e4eec8cfc5cb10a546662af948ca30b19c4a6645f7a7ca17da8bac561202d413e37694108d031a0482751438c861cca858c06d02353fbe2de866d1fdd412e10f8fd0a06b01ec1684f9b8c9a4fd25c1c3cb074d2df629a850696bb12fc8cf455d881a15744d986d70a992d669989316968f15843d14b45910621f44348f992331208e9e7882283eb08cc0fa4b41a28621ba203c64f080d2c96115925c96430ba41a94af38dfe4122576c66720952b7e393874b112252744474ab1a63e29de389945094e312e4a2a4a65902e1fdc37684d7288e1c6252cc12b064d26ce32e949e935f19c438994cc8e730b1481a44d38a2212e437687f7102e134ca238fac833b299425d819d0e721bfc4d98667135e15a48078a5894cb067439c874926be1bdc32b94650ac22b7c4c791cf06c60b8485c8a6494b32b147f682e1226a055c52c91c91f3614ea4d9c19d0e7226cc9af856914e129d6337900e94e31bdc32b94650a8626a45768b21239e0b8489a8403217229c45a0866f222528b6170834102e60c2a4d9c19d274a4e8c5ac49afa6be067242dc869105a14e23d5c4d1216214e23d1c6510ed61d1239cc739136e26e40ce8af305c24d6ca6991351fda473c5168b5f14ee055c11386310e4e1bdc2a190b90e8e2df42958b470afa15a432386690a222c945fe93f48f130b641a083288e730674312c70f06d61d948ba4521a82a50d2203c60b0d75101608791c685af19dc396865328590a061658390833b1ce40ce836315e1067e16282a0833b067439c885b17060d84578877914e9067642d873917061bfc1408ab10f12224440b8521112a1eac447901915e20b8439289b3135e1bb4a698b5d0ef20d4c25d8a7502ae) (q (ReplayFast.packedGroup 6 0x2cac81f8831112a29f45574b4fa6be28c255bc62514632e3c5bf8ab7169e28c45c08b91170a2bf25c0c6f315fa08bc1b3835502ae2e0429e8831110e27441b3822f06aa2c9c084816113a60b9c01686e50db21ccc86d8641165654ec1d680b720aa0e9c22683ed1fc92d3e5bf8ab7171e2e2443e8f9906b630ec6b38b4f15f930ee5c88c3b14fb29f457e4d67a6320d9c57e4b4f969e12f4620d0a50a752dfe5c78b7f1462192c57e82db18820d9c1a98ca982ae2baa620cb91170b29f45c24c3b97222abc7f09216970b54845574b7f96fe2e3a5c0c40108062cac33f900496ff2dfc8ab8b2a96ff274c4e8884096f30d9c3afc5730ebd2dde24e85b296b7087c16841d18df607449b14b43818a43fc8c14b23831632e2577c67f08f529f63bc836114f92abe819874f0e9a19bc3838b8514fa40c45a7475f8ed21d7a539c409289128b60fb939c885b474c0c04427885a18742134a298c9210a2185c30b15dd26b6321873493571c1c7fe430b9fda0c2c0b28b5a904f1dc41ca44af85c21bec1a08308888b32a4704818f1acd0d366b6818f19610c2e5bb8b2326b62d0c5c0916d16fe0d9c4d689ab02ba0584173802d2026209c0528a2d02de05cc378830b0cb250941d686d30dae11341d3845922cd0c2e4d689ab06ce0b9c809802d22da2dfca21935b14521bec16d94771fae0c2c53986310c6e0d2c1a683ad088a11341fd9375010e0e442578fab16f21c2c8c04a2d814a510c9ad8a291dc60d6c5578fd70c620eb42284827a2da2dfc1b3944326b628a44138c3b06b62abc16d8a2d188205c41a0830a98773b8c0ba8c3a904f4d6c514916d16fe192c1b386d30db21bec413946d164e2abc5bc8a73044e0d6c5c482af28392dde5a18b8122da3e1c5bf4b4382ae510c8d58831112a40cc3a78f690cde1c1c5bb8a7320622d0aa21c35f135a26aca218aaf0df60b6c7eb917d14e60d845c0870f068242e49a693ad22c5510ea9e953f16fe4d6c514835f26322d0c170870f21da2d6c5c484bd10fa3e64a218352aa8751a4aa0c5c7074d54fe8b6953d97021de41b08a72aa770d9c173865b045e1cbc8fa4fcd84fe3f328a3d1470a794b7e39692deaa733d6c0fc846b054154d6a008b810a1e2d52a82c64f2a09460633486430e6622143e582af10964604804551f86d64d32a8ecc870336351a3e7cca71aca063c70342b5840e0ad43e787b70f06001c0e3506b808a41aaa37c66128dd546622c83a6a9df1dbc2dc50598e06416294dc655253506960d181a525d953060dc823ca4f71c0493d528b8caa4a2a885c703221541de2ad9076a8bf21bc7f4924ea4bb533492e54218cea11c22d7c5af0b5616b471c45af9e8a16bc71351299f3244a2a00c51b03394e861e584709fcf15c47f34f7b827a069c7bd8338a6cb3c640c98cd0a5734754132525d9106493a908cfe1206514de2878536a3ef142c1e8913d23f604a481251e786ce209a873c4ab21cd456e1d4912d897244b289cc0f5025e47da896c50f0999208e3dc87dc89cb208c27244858562121434b51218a1e2d4a888c707224d44263339032a1fb21fc8f350c590fe3e4a852c1571fd941062b28efa9f6b19dc7da4fe78dd21b5c8904f8782ae2be257dc643249d2be68478fe322192bde36c86d3283d2bd6018803509ad2baea60924e95c343f4886475b8ed21d6a56ac7691f512b1e2b790c4951f19dc16286bc949b190c399887d1ec64122502c4ef0a5524de38086430bf649f240ec6430bc62074399485181be031235dd3a110a1181e1a081ad0715137e95c860684cb137c575826515f2186e2b3876d2211137e1328af90c36197426f8afb15ee146c37f86bb15ea2bcc44887f7102e1bdca8f8a71097624dc56a46bb84ca2be43b586ba926b3e1c3a746bb8c3609948688af88c37137c57d826515f22b1c57b851b0aae4e8c57a455795e6120c7cf44df84ca2be43b2855715c2137c56a861b15d6143c29585791e99155e2ab84df15aa12e430d8aeb0a1e099457c8af70a561c0c7a58569158e40fca7a882c8c3709943b18af88aaf0994a8c44df84ca53bc57c42658aae099457586f10e46137c35d8afb217e2b5425c850f23ce20e441b87f71fd2133439991970752186c5028af722b61c0c8a58a8e8d77137c132893515d5137e7f3855704ca2bac26f8ac70d76160444790410abe3d2c7a990a51e3a29341b58afa949b2e1c1b48a4ca14b06340c88dd7260e3652820cae10976410457d914515ed41062ab91b49fcf099457586bb106e54d42c149318326334a35dc55709be2b1c3788fe921c61ccc8cb8ae10c86281435d8af48aaf0994575855715f624c449acaf712671bc428d86ff227124c62ab8afb04ca2bac26f8ac70de224d449881a3034a24cc23e8fe70d0a194c57b86ff224e2b84206855f22aa112450283a9232e220c3fb881726ca452484b4fe784ca155c3988770926f463c570493384ca2bac2ab8afb15ee146c37f912d0b05155e1328aeb09be2b1c378876715ea2bdc321851b249e220c43e88870fee20847cc877b0aae160c57581a115ee146c33f893315c212ec8d584d102ae0624087945d15aa1c342bd915f214a50040bf49338abe15e47f3455784ca2bac321924f110e1dec57b851b0b090996a2f8af50c8650848888ad52a3a410438384df158e449c57085570e96) (ReplayFast.packedGroup 6 0x236437f8705138625963278e1e923f00dc01e888f1fd24434a3988a5856a23e45c4891f26b6229246cc2672392449c46694d311b112be257887d1ec6099c47291d113a112be886896513a21bfc25788b71bba449c4ca44af80762e2449d84af1215387e01d803d2a01377601e94c49aff1bec7ca49bd8de21924875903e918b3f848a148b5807200dc0d6855b030d170e333869484cf22d4133887d1ec63da446288b51afe099c43e8f6315e6220c40b86eb0dfe26f42e185f90e32193ca0082c50ede426a133cd7f04ce1de415a88f6937b22d446286ff15e61d3c4de835f1ac624ea2e1c03b007a48dc4de864f0ba9099e13385c3116a35fc46286ff208a059489388aa84cf00dc01d88a104560af432d82669aff0c346bf4d239a46132c7934d85856a244a6bfc779128d23de5c488f69af3100c88947a180861e826b1d04505c240c40fc871310f5355e36590489aa7120c93c4d418a261c0c38e4ced9f3a432a60cc64128c92bde0ca8d4a95c3377417d8dfc92f7367c8f68d4092bf387ca148cec916b1de445a894e92ab165c29a48b59f5222d4462c779128122d63b38037007a01dc03c88c528060c344ea895512ca22d432c8f5b08b2118c2264955a2ae15e44ca48c5918a1da40ce48c5806e00f403b8079118a20b44418afb12aa185c18694031eb6522422c899b097640fc29c896f0802513a4aac8c511062bec01d803d246e255432085d492ab1d9403b807913921c0493888b5090625ba462c817118a24de38085fb212d231628d86ed118a24dc2fc9237061a272249bc375280641643908333126e1d944e449379eb607e4193830d09f6261a462c3752806146c3768643249e221c3bd85830906231482c8721066624dc7ad81f915ee0c9ca3284fb0cb2255249bc57b12f5231603b80790bf248dc45a895e917351cc4b948b5807600f432c88a78c2e17522f7cae11f5917b6a0089368b870af4a0344658c86408a186c6f72a050ad637d82d906190166026804b0dca1b741984053809a012431e86350555000e23286590005014607094b680071194327804118d235fc2f78053183235fc0018d970bda259c02882b4800701640298c19000611940208c69008a355c10b85c30b8a35e46a98423114e091c6af80e105a10ad60298c191afe259c211921f1af1016632d846480a701046348003259d01461f683eb1b0a108c6bc4003808a355c0208c69051a357c137800300ae35ac6b180510f9a3062028c8b91a9601146ab804118d20a346af8d6304de1194028805300aa016445a921504c205dc6a98cdf05f60ad245ac0451aae07e4a018465008e198446285e5116922e60228d57008231a41468d5f1172358e232804118d208fc1248c190cb2485245cc04118d201146ab829d1aea0a346af826f0006015c3e68c19031a34dc0ba8d908bdf116c6c24465808231a46b180c3008231a46bf8bad08ca01046348d6301c201146ab85ef01c6361403e8d7f0c6e06f40fd85eb1b2e1af42f68363127917be6b1807d008a355c6bf8fbf037a22e42f781fa9f7f01046348d7f175a119245cc04118d2358c0708d5f01c6361406e8c1900fa01146ab8d7f0c6e18f40de81fb0bd6365c35e85ed269a24f47df88b92542091c6a94d63808231a46bf8bad1ac611b444045ed8bda1a446af4d63808231a40228d571afe2eb414c84648bdb1a140208c69008a355c6bf8bad01c2084c14682d11ac611947e480451aae010463480e1051a2eb46bf8d630bda22026b1c685008a355c0208c69051a084c07082d12446358c1c28d98a447097c60c804118d208fc001805300ae488c6bf8007175a08fcab6846504aa55aaab6c23f04ba55ae6b58d5305ea071a15cc69107ce0ae2ab4c21306fa0c9aa21c20b28854ba60d9805f25d1559e14880c4aacb0f643c2556387ba1e12aa6c0e12a995586111877caabf082c92341858126026c0c2555d85d64a8aaadc201049209dc3e6538387b64e0aaacc14523a5555e1fc8532aaab03ec97755538116034c05355518272082417c8338aa9f0224053554d852243faaa4c0f72a91552e07a812f0245002e00580a6a17b03d485e5549826e044aaa3c24b23fd54fea9f8b06aa8b091c7b0452589ba1492a9fca0d06b62a5aa9ec21703f554ee35a8394aa43082ca7ec0d7057508960f78224a8ef1c5c7ed544985f2491aa21c0d71ef54ad695a83289ca30bdc17c8e50a84b0da41c9506787f212c429a500d87f2419a2f2cf69201a1792a0ec19d06154cce71a8f4b0b023d0a942c6ff0dda50048949284a61b500438e4f8da8463e32944c4bd22893d9e32486eb0bf649e486d4b859ece24bc5c2804f009211cc2d5859f1ea5460e6698d95031e38d28c0c6eb126d3f9625f928895df104c5774fab8cfe102423d4f678afe2e42704ce0929f93b8e7b482649c1340647f490c90d8e436a6b3d0e3106d14b6038806d0a5930ee33a804f009210247b34b85970a2e4603680710a6919e633c870b28892e3e03680710a612e1603680710ae214c25c0c6750c5e115435c4b7f87de0fe42384b6980764c325a7c29511012bf626e8d989463013c99949d3881210ec1cd847493a32bf45188b6913a627445a784e3202d2d3e57e8a3116d2274c4e881650ba52cae2bc8ab78cfe2abe1b58f5894fb051c8e94a31956e2e445188b4f0ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x18d4024806b009601bc89988c705a20abc64f8d5d1d72066c0c78ea1070237d205fc7470cf6273c33a89db0d0623d444e89b9090621347c1898d009e013401f80490096360c7408f2f1986047c09081e303c20ed41db80bf1f8521363a3867513b619144dc84830cf6273c34188f50cc60124027804d13421c9c2018e811e5e330c2ee827b109a1a4a3a3c049009e237423984750812104c4ba857d13421d1c8ab89e68e8f1d1c472c06d009e012c03888e48e7f1cfc472c6d30dae2df246ec62b0c5e11d246ac19303363512469c6d30dae141a464c0490096360c661818f0b0d230e09f813d0e3922f60c9819118d122e6026804900960da41938385054122de24b90df08e64b3491e48b595f622be7f08aec91570c6c37348a988de5262452c6fb2545227e0a392e7244d21d6124955290b3004c98a48578b921b9a3aec02f01921dda28ec14d291d135e8d9857c899f0f641cc841d808e14742878b58861b1bfc3828b628613120c8658f99106a534215ac64704520abc12642798df60c22133c13502663b4a03cc13b01b2278203bd401283a143c56c407582de040caac9295013601ce3bc8f8302d100f626b86c7099d00ee009804b1f65004e15a8012807318ac31b826a806f323413b8de8802f18f422640158de6450a009c41d0026253c20e88570026276418689e50c862294379826711e619a400b8015136e00dc46188d312e6436c2418858806f0c3420e89e50c86099c47986691712221441986970d2a120c2fc896b12e5005e20e826711e60ab415794071185005620e8013006e00f400a8973092e1024a27401580260c3420e89e5007200dc0d688b502fe3e1c4cf401384ce004c47480130076005c15682af280e22f2009c03b002e004c156830d04ce01ca009c013114a1bbc00b82ad04ce01d400a807706ce501c98c889f025623545c487031106205c38782e10eb60cac46e8333232901de01d8013002e0ab4157940706ce4c644548703002a01d4095870f05c21d6c876832b115e22ac19990f4802700ec00b82ad061a099c0098073938623ba009c67f007200dc00a80130e1e0dac98c875d21da22e40b4838702fd00ee039885713a2229403a8039007601e4387836b28164c644d3853312fe144c6898e5505f63b82039c857061a275413388e5002e19fc452807300260d7c13c80c512763d649ad84e3116e0d6c656401786d64c6443a867f114a1c3c7ac940b0eba22e41c38385002e501c03a80790a66099c47488dd11aa227c289835b1d35005e00a80750256229437988572132099c01c8037002e01dc17091cf0662089c0ef81fb030e138c8a18669110a1f2c14188bf0c86506245fc193033634ea45cc70f002a01d40958267002e01dc19583270db20b840fd8c19128249744934875861a01d400a887506660dac98c812b0e1e0cac170894690eb0c3442b89d5114a0c34009826700e6031447786690cfe2adc2b985790af626c44cd8987097a277437785130e061c7443a886f10da21dc3e588332032203c3bd90c9241213844b783b3081211d423e86970b12187c0c7819126c12296452841d06d6245a452c41d122e22943b48903061a244c48f890d10ae242c3218075002a01e498c88fd0a6604ac28988b90e1643b447f90d724fe23e42fc896a9173004c1338073018a243442b890b00ee01e448486170bf63c54666819b1b192296452841d2362245a452c41d0e1e245a450c70f06e2420242bc41d2966253c01b803b10a652cc20e88c304ce23cc7f6815712ca27342de866d083a099c4798229061a27943918037007a534c4cf8f9b11711076186841c895f39146098c34883b12bc45088a5119227543a4826700e600dc01d807713ba27241688e45184a1dc420e88571ec62bca450c4af1192275445f88a0914b12bc46489d51142229445fc2ad1385229645284af006e2f2461a9407117e304e1258e9c979301cc464826700ee0b444e4c4af1391229625788c904ce01cc03b88a505a227269ad8946914b12bc46489d5114222944e1c2af182522964e184af119222843a489dd0ee21bfc20e88a510ad107660a86ff095e23244ea88a10cde1c9401d803d0d2a1a5c2fc896b0baa27244b7865b0846107445f8bc922fd305625788c913aa191c609d407117d272660986e910da204c34a86970bf217ec4b589c912de108c8c68fe7130d304e01d803d28ca175c32093c6938712bc46489d5114212bc4e184af007200dc01d8263117e0abc6098c2f05f636124e1c039006e00ec1c283071226270c60b82f51829270e17d82f9186d23de17a82f719f1232645084af04ce005c01d803d00ee0ad4186891313ba193c4b285d50dfe1bbc2ec81fb0bf21b4c36c894706c60ca4199871b10da22967b191c89143099c257830d11dd12be13384af0cce190c45288a111a623dc44f8d7f11920d6c9a488e892d700ec01e943291ef12bc37888cd918a2e1a450c8cd114212bc45286f10cce19843218037007600f41319409055a113423e88592285233613388cd114a12bc3218667007600f415782b511ee22144198659278e1752469c037007608bc94c48a591a60d844e184af12d64abc452888e938712bc88688d990fa3d8c88448a59fd22292469c26711a6443443e8f6311d21bfc46c49958dfe1c7248fc6eb0de62432257c4af123e) (ReplayFast.packedGroup 6 0x3d620edc4ad045e0b6c8d4865b03b64ea2401cff108e91f5615793ee8f8f1c9ca874753816e50248994741887602c4515453f9836312c26e8c4685d30ba449d44d581ce0b4225bd4c7270903fe07f93e68857182440887d486af00d401894010079093e1ab8991049e4e944e34357849e271c1ab92b312b90d5e1ab8907005e00d420184b7085620143fb84bb0dea50e225bc24f138e191432689bb1166109e37b874086af093c4e3889b005e00d491a84b712ba100c9af856713460d5c213842b090619344dd88b305b21d4a1abc8050fee0d5c37689c0896f093c7d389c686af12eca1c424f849e26ec1ab8991096e22cc29f84d512b914fe37884bb28722064403802f006a19248f044d5859619d424c80b729f24e042e59472896f1bc41ab8991097650e43fb8883232d0d5ea698264849f0d5c4ae910d11061fdc442880706ae25741278991005e00d401886f109aa109c25b8483158e268a1abc26506ae221457d43578de220cc3e284090c86196441588e10cd20d5c45990390c861a5c23e853f22aa264229fc4bb2872447457d4357805e00cc9d3424f84ca190c0178033006a100c21588031012201c7cc87c7110a436c36386f30a7e241c0ab82db095a0d5c4598227046a093c15788e098174b4417d87b90f3a044a5e4c2f7248d004e009900c9707004c8334a31802628c25bec0131f19059e009816696b3004c8fb46c380261b0a5a2c013234d2bbe009942c8bef004c2fb4a2b80264eea2e9c0130ba52876009917493cb004ca1149e180264f024eec0131439276600990b885af004c16b49d580264f0a4e6c01327c927260098f84894f004c253454f8026153a4e1c013276512c600984b0936f004c83849b180264152420c013108126a60099370934f004c832499f80264e4a4cdc01320ad261e009901692ff004c958497380263e921acc01306b125be00991f492d7004c90249658026476a4a7c013216d0b0e00982c2928f004c85942c780260b1a4a1c0131eb9250600990629277004c81249378026404a439c01310e524be0098fba924f004c7d8402d802600b2043c013010d1aee33786ba923f092483f4917849209146054915987e091c7294913a42226b2486c01307f24142485d0c30336064c6a749098876075c98249058afe4a12481c723168921ae2b8886a83c7011c0f148ff808e4e0a3a3c03320d51aee38386ba8c7718ec3a3482b8e5e20aa40ec6eb1039044e097811291fb03dc96c43b987ae0ee247cc0e12acd0146146805086df0dbc6b148f383fe4cd2477c70f2a3d23a62608b828c4f15e4577436d86da189a086c2e50219237e37d946a91931bec8b148b18df64d8a36ac6fb24b5000e021800285ff1b5436b86d305fd22760c6944090d71dbca6b48698e0249c242fc65914552136383911a8ea7193c87747478c62441a39fc72727e91a5631792ca8d031bfc906462784561a02110c01307fa0884839411381ea044a039c0fd028604ac0b980728a771724267c5eb2175108697392a483c70364ab241219c723c7c0c98cd6823f0cc41948107279102fe024804f08e6237405f811f0afa104c23a93850cea19ec09089a911ce26045ba83610ea6224444787f71fd2078c9af89d683c71bc486d896922b61122090c11f009e0124239857d082611d431b81210a7624ba090c04f009211cc08f857d08424554027804908e6047c2be8413084202fc9c284750cc6133c7b48893111e3fa457d8891104220cc3e587050242262c47888c106c23e8432382af03c6212a210c049009e02fc239811f0afa104c23a8637099e3da44478fe915f622543bd842112e253fc491453b82ca217a267c0bf023e013c02484730afa104c23a867b12fa2bb44478fe9099e2bec4e544cf817e013c0248473023e15f420984750cf625f457688950ef610844b081218dee0482210c48311910486027804908e6047c4d9857c823f048408f80bf099e3e0c4ac801f00e20ec40368049009601c429a89990dfe500437685571e7a3c946648d89132e10840cd91a50f462672267c11f1f0602fc00d8019099e05a4491806d009601c429a89430dfe50046ad8dcf032e3622267c049009e237426788e52035133e024804f024201c40368535003e047c1d8804d00de133c23a863d239d133e33a867b0c2e1dc47aa8f431e6e334c7478f4b1e5208140678035099d0bce6ca819519a507860c58c668243047c7c180bf0092013c4c7895b024226a433a847503c2269417988df06c21d4c3d1900113690bce31e82c5215d04867c1898f0092013c46e806d009601c433381210d064e14029863d06be42bc0f089a50e0a3ff443589b506fe1cfa0f0c711288904867c1898f009a237c0909021134904863828a74823f013c024840908ea19ec331863711ba4e1461d8f83017e1c9408f899711ce2dd425d83610b7a1c143a995231122223c80c91ab02ae048449f411f889e029408f81e11326238c1b0952326be272a0f0cf691122205c49b81e11331078e2ee869483c33da4447901911221c142de8725224e12ec8d5815702424d7c4a54121a3164d7c1ab91311229047e392898f1352237c4d283610b7a1c1425d87531126224444787c5203214ec29c81570c4e1874497918b2266241445886f5055e093c43482f327a902fe05f89750e8e19d44ed868311ea)) (q (ReplayFast.packedGroup 6 0x34ae0118d2a9a7b06440c78cb299b734f466d813319d141c649d8470982300c4019802f182141ae0c88d14a0cf00949fd4e3387de433a62bc40908e925ee62b897a9adf08f4695c02702d131b66fa86911c65235663188d51add316606c83e720f1124606b849092f725ec62c8c6d033634aa832cd930921418e0c481911b91327609b8c9c9b27036c6c94e0580820224017878301821e3415780a69bdb4ddc016475d9bda1a44702437586ea0c9a060c0c10eb9415e3da81ca9bbf0134109808695c32b8417b82f91bbd41562358ea8a0a3328c6dc81951ac141166fd8ca3031e358281ccdfb031235827c6c5811d65242e4858cbb1c3a063c6bb4f738c6208cc115919a974f083c5d34d339a6606446e24bd581b22f5269ec139026e04bc69e4c5f80923e323cad309017103063ca80c098af316462f81930322315a6f8cdf119093a5e6d58c8f032a353a6f8c8d51c2932860c78ca099bb331c0c78d86993b04f40988cdc97ab032c66344919be2124464e469b87e62f5234cc69b0c321a625eac0e917a939be06180f09b2f373471481891b0d364e0668c849a63185c33c808687d7013c1f580869807063c6984bff9b26064478d4bf79b36063c66c4be7831e365a5ead309267d2f2e0239562975b038c80d4ba787d24b225d0c0e909692e6e32995108e532e6c3948ddd0afe2fdc5d3858117fe0fbc9614b9b8e5237742bf8b9b17ee160495f8bfe97372f543948ddd0afe2fdc2c08bff17422e6c5d64ba197ce0bdc09b8c370322063c0c4879f17e22e845d987df2a9a3ee45e547298e522eea5cdc3ef09e60524299472998122fdc394841b180605bc0bc817b17662e9c5cd8be701ee035404580a90f1a1e6c96c838717a939a60a8931c8e531cb4394857f0ad6300a319c6390c6611da731c3df20f5391e395872d0af93776319863908e122ae95186fb11550c0637d83010dcd367e12d93f69ae335c46cf820d040239ba6cfcd711cc6081474b4d718406083c1058e689a5b39c41008e9898df0bdc17d8e4698d318fc2a5952c94b305245184a27841e512a4ecc58d087a35fa1ced35f0ad20e72482c2e113b11cf625d8904873b4d6c1ce45e99c2e32d40c78d70873b0d8c32b86f705ce4fb401493d127ae44dc1ce44318e22141a1cec2e7073a1bdc2a18657144e1cf438993db27b202041a38a58873b0e741b282e7046a4d7c37b85430cae1cbc63493d127ae10c42f44c698e5e46da1cec36505ce3dcc11a935f0dee150c3978175073a0af46ee439d8dee195c9e893d727da0e742f4c63f0cfa17a49ed82c127b920ae1b2913510560ba617382e898bf34b46cf818f18dd316662f8199031a065c62c4c5f92f6062c0c48c5e915713a44554af7a06a2bdc0c48c68a06b36a457b8c8aa04b3d0c62784231e512456104820b1c8912be25790c112292b7e62a8ce5032a3382310c62115bd406e1f984b4a02f039c5ad50138bf649ea806c6451066201c21294f30d253f9e37d871324cd3f8e379907c90b3053c07688589f8708ac7dfc65b0c7d3eee8d58fe323d13ece1f98ff49f6306e40ee4fa58c6618e423a4f9d804203127cdc031258112361ef943709193e5e9258f5e903312ec376881895ef062c57b4dbb810240d26d6c50f1f3e2bb263bc11d214206240c78c7699c736ec67182f91b593e562c08dcc9a3b160468e4f8d81c2021a768ce071dae16047684f87881219ec23a4f85809601341934f5d906a1612797d03104c93c560268217010d2d6625d8b58894703841c8449d894612740434c91a4823d1261ec07f010a0b42606c2471879245e48b8c91048e303275fc85b04c93a0669b818f18f1395614d84570c7d39361b089ea8d8f0d8451d461d8c3a1b1c29c4d8d8cea414a685ce4d1d7e0be46854843841641e22f0c16f1bf5136e3818843102e47042f084db0e31133626683631fda0d0472a935c899b3634a69916d155a473c9ad863104721bdc9e883a9157a481c2664e5582e6232270fc6ed261937a6a0090dc9b1b0d8c6c648299052434a6eec22f1f2d373e4ba89db090626e2266cfed02ae186c25d9401099a530c4094d8d85ce4d7c2b4861b22da1bdc2a1865705d6534c8e7935b1fee18f49e893d7263e44dc39e857d249a4d0a6c2c72727bd360e275852a93ab15bc4ea4d7f810645926b1c8dd0d7d356e322848329f5344e4628aec999b51144e24cad8a2641642fd862294f319ac3338a78993f08b49ac4c8d8e2a1c4c7f84c4781ee512261bc0f525b130be01780d30f093096322883327fe212260cc6ff0e9530562b0915290b712fc2ba80128c47036438e871911864522310c6230c42216a609d3190255059e0b2816696b3448c3a649c7a9461d324e0c74d0e9e40cc418912e93770b6413c49a3806204dc06b87768573083415c499182ea3e0a3a6c895206619bc3a787071346221c4c891df0e9a4e8c4ae8b8a934722548ef910913a12646a918619249d25765a990311501241e387875a91c3050497648b3821e0ccc7e5489b8cea19443b586b89033146ca29480983aa4f62402c21128791a7604b80b88c2307c430890848a170fec25a44ad8e2619eca22902107a247540fb80130dc2253c20a913d08f6038c04e88810cb21a72009d1d52042085c0fb83d10e2619eca228b590a02142c09481491276004c23d42db8cfe) (ReplayFast.packedGroup 6 0x8b435e897f085a11ac1f88357016603c2248c2b7093e12941abc349068e021a15bc2cb0caa08fc0af86850e5a0e2c1af8357236e42842a59027276a19d411686bd12fe17e4a3f953d085a4c7c235849104ca3dc4a9a8f3d1da63ac47158cc91d0e3c94105813d008209dc01a83df056d10b616586550cea1af423a83a7259e467a1abc2cb072a1ac4216847d047e1a143968413094a134c9da90ff263e29dc3509535160a160c65f8ed31d6238ac7988f491072082c06b813d07ba1fdc1ab907e8d431bc413280770e0a537a269c15f08264054116854f12fe4284a8c442d85960e54358838b06be057c3d1872d08264054116854f12fe428422c83a714ee0ea421686a109a61bb458146a1aa6a3bca269d1f511221fdc8968ada885b0b2c1ca86b107164ed411686a108fa0d7c32a87a30d0a10b442981870b9e043c2699535171a2e545ab870914ca49a2269d1f511222b6c2698b02885b462411f825902e2486436986d9160e0d7c8fa8b4d1122205c1ae87e30fca1f6c3e88721085a0c7c0968d7124351c86196872103f607f490dd21b19ce53f4570521b95760ce470f51eda3ee47b48fa4e4da3ee1b1e363835b1c993c267888f090b023862908c3d925d94836320887921ea2d2243cc6eb10f1481e2fc92058c9e1af28fbc36114a547d63a791df0e0e2d4a8f6c891102e47b454a86ef160547b656d90591605222e37f888b0e35478603f80831f6b046c4a3442da75a10b2776c2331f690a7e33a84130e5a1264329844928b60a7c4e94e0d9de638342c08eeca36f46dc71851db837208648cd51d1845a00b28dbcf410b023d1a80ac72d202946ce074869c9caf345476482f91cad46c6645819b1a95371e3508dc6a04f1954813506b8dfe2232310c4bb0c4137b622f8d449b8f1aac31f4d739b02366c2ee8d589a6b34ac83381031bd934061fe83f90d7932de69a8d0098cf319c0c8818f196d319e6b9819318cd34d669a81910312371a69acd35031a35ca66fd06b19bd46b633a847a9867035c0688c32a34f0ff41fc86c0a1a70fd486950358092013c23947ab83ee00b239dc4bb0f551cde79b92531d1d0b7e16e82df047a2d1230ec73b0c3a1cda740d0011ed13686329949a9a8744a441a4d3986c2293a539c409052a29ca149c18d1e3d0a2614482930c7d320e6418d2f9a5e065c0cc8c6a9a5f31ec0cd8d38990732ec6bb81951b9531c60c68f0e98c33dfc2b54bbb9776320c6a181951b412eee5dd8c71031e34ba5ddc18b0312318257bcaf71d0240d24eecbb503122eba20cc41913b92ece5d98bbaa34b0abc5065195aa4a38e28c6cf1d1b2a066c669517f80424f9a8bac9e50655244e3338912823f1b9408f4af782ae2bda8b8c9911efd1f5632387d4a2cb0d1cab4516383fe486a130c70f04c1364e06b8d92a2930fcc99e41c983fe0722205c40b284d23a620888e89ecf19a4a0c499b8cb6266a2f6c6ed0bd90ae606d82b8993719947b345f78e2217da4d8c63d136131f66698e350316375a5d9cbf1031a2eca62dcdeb1ab2063c64c48bf993622fc62d819118f944c69b28e30a25f07b41964cbf808e010465f4d7d808e35f2891cbbd175e063c5d14fbd9f7a06f499d4f5788124fcc2384f279e8a3d5c75d42a78d060a9a626c3e70c0910ce7a08c4d08463c9a14fc29f053610ca7ffcfff200f401c2e1462b8c5618c41514e37a54206ec1944e279c6e37dc3488e26a2372794a2c4e019c02036406b8eac9c0337dc06d8e268ebb1d747004d0f99a238c40c78d909a0f0d6c5664cf79a1e341c17a8cf6a13f00c484f5119a4aa1a5a6eacdd51c61444e71c91079bb206246cc50f586b62822877c1711a8943ae06780db194543760d6852a97cf2f9c71b4e559caa22026afc209040638f2650cdf71942357a684c137027a3422869c3f9089533ce1688390869b0d347094ce799e6339a867c5650a552fde5fb8e3aa19335840c88ea4a187032c0688c0ea14315249e95099a16e061a66eccdd1c51419684c91b49c7f04bc09c8d6499ff10249c24c6398c63af2481c6f1120533ce71f8cff05ea33ca642c131027a3592639cd9b1ac21a446c34c639cd61774754449189224192601cc8518c6062c6014c6398e606246314dcd998e37340ca8d8685e70bcc6eb5039a07236ac6a781971c3940e681c8dcb032234e281cc18d22312d3e2338b4e9d2f062c65d4e259e863ae43488f549a8b351474b4da387f212d26a2cd4518f6063c69c4d45831606246354d3b9a76062c0c48c5a9a7731f40ca8d3a990b351464281951b4531de81c8db883c3389463b81e121413ebe7d78dfa9bab37540c48d90a18318f42384c5d8322064c62e4d499a92066c64450bb882610242b54cd5806241e25f3cbe719a942e604a80b8802f18c400b50b78a8a15aa6bec0431af942ce18e82aaa15f26a47e550998ed214aa842ca8709062a3271fcce705f60bdc71f4e4187ea4faa042c0851c813a5603f807b0a61390604085309c4b31dc69a4c6d98da3892680cd491c32065c6d34cdb88124ee264ec62f22e12a963158aa48e43327466d444f8cc2113a38fc71f0d8a1c82112cf85044a021a675d30b261205a2674c93b08e9339e7208e9505f23402130c371235909661308258854f0a9c31e847495c32b846738ce905ea33aa83dc6430c8e538a839c6f31359))) (q (q (ReplayFast.packedGroup 6 0x32d24a1c18d032631d2453cf1f03223662117c22f2a61209e65c8d75031e386a3f2cc671a9251d2390c36110f11b1e1c586ad071d10e621c94e08d432a34578835b1405025e04b941c8cbb374471681891b15025e9af80968abb083c91c40b181620e2a16ec55d1c9e303474d409785ba025c9d6818087db0fb4664454b9772152c5fa45519e96365426e8f368a9f36a40cb8d4a85bb0b7404b8dd48a9716045fd44c58db61b8c19544498d5e0b2c8d9442b893e12947e843ed99861604644409785ba025c8db8f5309321dc215bc7710721025e15b82dd1ea646dc248818701fa025c0b083ed01c6115c062836521ca20ac17386e50d5600b405984b4812f0b7415b91b70922061c07e80972a520b7415b91b70922061c1f6d3ad1a1d0ade15b80970afa153a15bc097056e15f48db42b78596195404b82b705ba3d4c1bd842b07da1cbc0ae822f05ce2d121f6c3ed20ce4522215c18701fa11221f6c1711a463d1a16ec0970af90ade04b857d056e0b2c342823f05ba3b647a88eb71c623d1ca90820b07d210aa16eced91ea21c5c7a340f18de203c2058c3410235025e0589333012e0fb216bcaff054b281c1ad8a90851307e419341cf9a722c020e0cfb10549023e047808d109102c604b81c1039e3e2c0c08183098e02d4058814b02360d2c24a808681633e2c2638183016213140168441016a060420691990e5a0b5c1ca838f051230f46dd82dd02350b5e7c48770839f070404b872d039e03bc16b8385043e3d4c22e84951fa2061c95b80b72466152c119901685af073c0e082d7030e4eb42a88f5320ba0dfc372934e8aa30b5c0c381cf01de057c0e0809708ba12542a882dd081a1cb432c899b0c7e046c1198dba85bb0b7408c82790432021a2a8c1c108b21524205897e874f1b4c9a542d7839e070404b872d256e152c2a88441016e4adc22e9233046606e49ba85d4839f070404b85510382126c24a82d7081a025c0e784510cba1dc41d341cf88ba070424d849505ae061c42f815f081a025c39684390c7e1a840e783948d43061c0af81cf07160a5c0c393ad0ee226cc36986d9065915762ae8c310496390a2aec249048a309a16bc1c1012e0b5c2a8c55d0a9f1dc47a942d78382110404b92b710be058c4c3872d08ba116424a854b246608cca6081bd037e0b5c0408a2d114d0b5e05a83a702be04ac16b43a786ae0e5216bc35705ad0b7e0c8819318c90b5e19686d313661dc20e0c097082607040c08551275a117c1f68d44854f1dc46a241c1812e35fc0af82d703823d4c22f812b1215070616b80971afe057c09584130382117c23080e30a9e153480d850b21fe1b5c37286dd054e0e1419542ab9c5a06446c542a784660a8c0db85d683830b5c04b8d7f02be04ac0b183a71f660e142a581c105be0a9c16e8683046609e40db82aa838300ac209872d045a07040db89bb0236061c12f863f08ba153436e9174838308b4209872d21f2046c0c3825b04be070431f86e508ba15321d3c2d7012e057c1c583a706820b7a2a5c4130a9e25fc2a49518874f0b5c1c5809702be104c22492b717420fec1d3854d0dae243a1d3c09702be0b5c1c58449256e104c396854908ba11641d3897f045a18fc32f87708893061c921826285af025c16b83690891134e0a08ba6892303a485c444982be0b7c153834107da0e52216c6dd06590fb69af877085bf35fc8f0811b1742061a16bd39f012e35fc0af811b030e2e8420982d71ea615343b886d722a50b5e0b184130e5a152422e80b304b225fc4f2822d038218fc189865f04be209a153cc3d1fe9025e4c38096853f08d41b2905e842b530411e81bf04f103c637f851b29bd02ce1f983ed074d025e07891b70166194ca2d80b522aa103c10a82d70ca6516c206872d012d085605980f122aa194ca2d80b5236e103c20684490e5a025c1628eed1b4225fc1fb829f06ae0e2a04bd36f0cea194c22492cf012e08f431d89d310ca3f043058fbd0da64cda078c499016702cc0c180f10301025e31f8097298103c60789215275a0782078c675082619544a140b3816603c410a83410cea46dc2a5933302c61cb415382c50d5a18fc16f94c104f10a9e33a91b70a96058c396838b06d226eca60864f0c7d0856078867526663834059815f0f464784a9f842d070a0dec1538f09042a1b1a153c6750922085610a8f650d7a08cc111897f09a60a9c15083b3079a077c2f2826489a748540619450842b4aa4315921501860854a284491a40e47b2216c0b301e238343d1953f236e19d42a581630e5a10b43788491058a0e2c1af920d09a63d9414d823308ea25fc1e68264892338343d1933309221bc4a9f838b06be134ca3f826489a741f4811864b13f910b605980f1236e152c0b1872d085a0b141b4838a885b38343d1953f26661e8c8f68675085a12464e486ad06fe4eb431f8fc5064d10b62fc8675240903c6059815f01e2127c2528947039f052c7e8834b023503c694b8369016612944a3849f08260adc0b1815f0e5a43fc0e780f1277a3d4c2a791ad0a9a371c0de86dd26750ade358953a81e3116424f8a7701e1073e46f89bb1282021c1ca81cf047a371a078c11b01024a5c13280f1072a4a4c14b873681e31aac6e3823d1f6200ac1d885d48167057c396865505960adc24891b72142152c81393b50cea) (ReplayFast.packedGroup 6 0x159458f910d1106205c44288330de219245b68b710ef2473c9ad83631fda29bc11d8a25282205743ea8e2b16cd087e2b38565043e1cfc3994a5ba28a2b2a39fc21f0aca159c39f8a5b165a12ec5988af3111e40646204a5b843e1cfc2b3903f106222545c38f69200e2bcc3bc8a7e8e7f087c2b291570976438c8a2888f170e1de452d421f8ace087c583821f0e7d28b633d913d24ea0f4451684c31275087e10f85a50b1e15942b38a7517262cd432284bb08061de48e783631fda2a1411382390476055c0ae8669005a36142de90c1079a2e3253ac21f0b4a163c2b286f114ea2cbc5998643228622144418833102e473c1b18fed218208e411d941102ba00b41e68b2894eb429457c421f8aca159c10f8a750e671ccc566873315fe40fc418889515e62c0a399d1571592190c37891110e6621f47b18b871ed22b047978a4494eb087c2b38b07043e1cfe2b29157159d087e397855b0ace42ac2b28779239e4d6c8e183631fda3fdc1138631047208ec1c8838f02ae05749b3802d043e0b44077910f22a646ac4188887112a1cfc53a84e315e62cc253ac6f1230e1cca39fd1ab10622254443910d09c6199c83d8af30e7e2a043648a74a2a7138c83d91ab1062221c8a98b35153e2e2450c51538806455c8bc9153171a0f3467451998cce548a8bcca85148627d48bac35b137945762fc85fb2571454e2de866d0c51452687f9194a10352bc8ca4e9b8c96192450c4a798c963a6a535c8c320f1299e094896a861b0c348e48a7914d229ac5338ffd286a20741af833303be1c548404e2d89c6450c43e8f6315e62e1c7b48e2d14d51486290881ca1830b845938ff72181417e33a86310c7a417a439c67729d5105e012802b082e21ca82fd05f08e944de281911724ed3f8688b93129047208caa84da7a21a0d847f08da6a25f0d845285121858a50925b0c6ff239229a47b48b6106de2b8a803cb8b06de2a02716c36f16c536a68038f689997332c7164cefa46e09924e6c12905ce273266fccdf19dd322e37f871a964744845918da90332322a890cb231c352a361af8a8c9ea33e147a84a6594ca11ca613c049184d446e2bf95348aaf146c2ab44198dca1062691c0a51a45047e36e811e97430f845d046c5a002412436284030d96529c29c441d87b21072731c0311cc51d0622187409bd315fc6f444e58e12139229dc3f10a7543e67c2911a988f082462350e5827234da857c03b06ee242a25bc683096d4286038806b096942562958096a0ff3f4c4dd83270e26525a404c3410c9e1bec4dd934d064e1c4c404507d87d24e2a838c575275941a638a91bd09ee3f4a831c65320bf119c33a845f26d21afa813cf0f0b023c5a7dbc133027a353a7c8ce471f21351e09e8d469a671cb47db4d2d9a6634b2546ca8d0326063463d502399c2063c62a501d88d6141a80bcf1b04260c9a7e2c0eb05a1351e09981411a8d3e467c8857c9b4336841954f1b864e4a7c0fd4ec79e363c4438b8ec6992332446e946a98d3e1aa49bb4fc18c9e1afa664cf111992066c6c44fbd80560ec27d9c71506593e562e582629f133f0c9504f718dfe49b438e4f5d840a2f2a7a8c71522e93d268618d231845288651082af14d53cf68d28a549e6719bc1424f318c6242522f5c5eb2a793c9637285069db33b6477a496b8a06013c4b54e6585ea1d1a6fcc0f50f4137ce6f987171bf136761fc826c9a0b08141068e6499eb36742c08dc098df31bc67a82f51a093bbe116894e99db120c6764eeda2523d7276cceef0b02383a547c5830e3211f42fc8a8e9d6f144c8c04d5b8bf6356a74dc7250cde08a480e4a4d8dfe1bac5264e8787b241a2721c049009e46b2719c6ff201d38c62de866d0f8d38ae2fc87aa9bab127483847ab8e2629dc04c83cd0f55372611a8ff884a3191c157822904a10f1e30783c69b8b1bac38c4da59eb636942644da78dfe47ba6d2c11d239936869f183309ae3190c375866725050f1e1e38a769adf1d948eb4b81829a38ca400c0cf1001030602080c08d8719d481a863516fe1b0a31ac62f0c6a1ae2532cb8129d1153e2a78a651c35322604482771911352e7c291749a930224aad4d378062457447e4d338406082c7354d23a18603246474cc38a36448260bc031005e305a65fc21b03b932e62878cb8814302846b74cb98a362c4264bc51b0a1e2a824cdc99b1b4a385c0cb8d469193232483390ae99233e546d541c18d063ec42e288a90381322610587cc98f3324471c491f8416247a3c5c0d304161e2a30ac6150c26021a4a1c94318f2385a149c2931c71321e1f9913698f3250c6d28199190d21d643a8dd898cf115c35786a526d121d675d8c511a4e3bf46338edc8f1709243c5887498eb03dc5dc4c6791fa479443a492f925e4cea632c62f0c6a1af2618c1930332369a613c093259e07cc01641c1a54207022a7ca650a9d30767898d8b032e3742606c471272211ca5fdc6dd0dca44ba143c1bd050e08f216fc2df2a392fd60228041192d2ee617b955e84eb09d410090f297430f8c1eb8f3296472e840c68b22974337240c98c7894cb29945d04ba7858a4dfa5d0d0631a6d1ad607786b50a152d5e5529380951b36ac64781991c391126352844894cb06340c48d74940711bc07086ad169d26ce60e8dc1049236da4cdd1791a65250e4a18dc50316)) (q (ReplayFast.packedGroup 6 0xc7c69692ed05ee3a725fec3db08b23aa2012d3ad16ca04ac0a38b631d6a2d842c083e51882009465c88eb1946064c752831f1a5a2ff265cceb507ca160406c81471d324eb4681803100f62d845e880c508d63aa40238cb9053222a45fe820f122a171475e4cb99d52011c7ad826f1d6a0f9404080831cd634b43c08f6d0f7a1a140f5861718c531065b2812b00f6012c6208ea5031a064c6dc8ca301364e4487f9537005931065b18eb507ca16045b2812b028e4eb45b0831f1cd634b40228bfd81b233546814b6596c63ad40258b61034203ec0818d031b7200c40c5818d19463a945d6845f08d63abc7548581062a0c7ca0e8d2d0b76087c3428f6c96c72d845b18b651d763a9474c930725de36e407d831f0316340c7358d2d194601145d6845f08d63abc75483d91a6e3a725d6c0d908be3aba5b2cb63062a3a925b1c18d1b724c1c75d4b6197a204fc09e8131026e3ad474c8d611a060bfe07d93ad06320c4417f84e90dcd2cf675d81a108be11ac7578ea91d72011c1ec817502fa36e463b8d031d3a06347528315063e3a646968d369637193c34e4b198446249a58acd1d1a412c4e0d08cdd0b025212588c203040a3b7a0f0c1e10fca0d3c6754b0f8ad60782586c1571a892c2e2319454961331e4a0e4a8b95ce2a2c1ad8a0091130fe42d58534849b192c874888904992b0637d8905239d259e0258f2c884b106c1d4931f084a100423d8bad08e1076e0ed839c92c7270c38384b926be159c2b0941d12ce258c8248891112a2a64a7a8b1a92cf270c9af8567283a143c2b087490ed614aca4a49638a1e12e438389d112ce258c58c86ed15322cf489488770c46541a54cc50f10491eae53b804f0f55283e8ef91851121270e50789c316261db452bca5713862c4c1ce8ac094af270c5898743141d1d8e4e18b130ec6283a4e1cac113862c545bc8a0e93872b0458886ff141e255c4e191271611283e5078625141e2c2c52b8b0f0ed62d1c2be852b19723d3252bcb0b162a283c5888af311224e945848819902e1fdc37f86f70cae2062507cb0d15322c4c5b08b1515824d6c5078779223e295a5b0cac1162652cc587864306d61c3c5868a990de6255c9ad916105c2283c3bc815d02c221ec8cb8a57289a53544428669055e49643d54b0d96c22c5458694b3161d2c365888b61162a2c2c65c836b16262c2c321924f110e1dec43e8f9923022c3483287610b0a15e4584856b235606347884b6196262c445858b6114ae2e1c4478fe906c21bac59891970bf246245074b61a2fa2b0259ec4bb1dd92cee7b48b7496631bfc8ef8b2da402425a412c8310ef6209495d91b90b092ca61a0907e963b0e141c1890a81331c4c04c4aaba1d603549678c3490d708c48e846c3a62242ca31ac4a1061a18d484885278a4e14a44a0463590d60c32317c6eb24f916e61fe863516fd0c3618694b32a4e162c10f430d861a087c74a80850b720d8c9ad877919e516e6186821f0b72167c2c5855b0aca1b0c9818e95133e419ca068d2b010a3a541b49191071e06bc0ee9325244a303431785d48d870c3410f85b90b3e162c2b28e9515562c743618af6963b4b3c062917f02fd2aae1b491911646153c90a93ad02fd1b0e74a92a724523e742394293852637622dcc58b06821b548e3922902e6444a186c4a10d860c342dc46c38b3e2aac74a858b0d864c0c4cf46c38b3e162c2b286c322260524914853100422c748d346c3829a1b0a58ec2cb27ee05fa555d121058a4c943604a718cb229c252fc38f2a9a0e52361c53107fa1b0a4e6c6c1264a0e524cfd14922251c8636c8328861b087c18688df0a410c362b38565043e16341868675279a1c841b1899e8e4312ec4e691450e412736a9f89bd159d1c865498acb22ea2822186c5650ab6087c2c68675279a0c344e6836306d21c824e6c5650ab6163433a93cd061a267c39082c50721267e39791cf0c62417c79881af21120b3416789268e432b94524872115d11ae632786150d7125ae0ab91468e7f24ec9d0802c8e6712842b8910e8a431dbc32792fb0c16426c309899e88cb3c4c78084cb1a290c3632586491421087e10f87692906087e2ad85650ace087c18685210b1e2dac5b7873308ca224c4488833102e2b9c5b786ed16d62c743228715239e0d8c11c823b2822253c4b58b65139a1402232c46515cd1cce5b986ff21562cf457984b90a2222445fe914b0fee2aac202c405209d14862b3855b043e0c345b58b6f15ce159c2ad8b730dda159458e864508ca224c4488833102e473c9ad83630ef23fdc7f6822714460e441c7941114da4dfc1578b6506c2242c18c8f6688cb2dcc37f91c90ef229b2186c21f0ab61594399830d1632443443e8f6316c22742186c73f0e66087c2d2858f0ab61bc48a1887d1ec6220c40b8885108a199c576830d08ca0d7c5728ad10e2a28b413285fb0a421b9493d430d8de2450c43e8f6315da220c40b8779239e3fb411c823b02ba00b4232836114be1c54186894f27c111968a1887d1ec62bb49578465167628b45b1473f843e156c39f8ae3043e156c39f856516321ccc4e8910d0dfe21f47b191c90ef229a239fc733043e156c39f8a758de2450c43e8f6315e62b9239fc733043e156c3789143110a20cc32186671c5a16e423e8697055a0d8c1c84733843e156c574821f0ab6) (q (ReplayFast.packedGroup 6 0x37c469e88d48cfb409c70e44c99c3a3a5c6e544ad817e33a21ccc141048a399217ed031095907d638a8ff903f23d6c33e81f5046e0f3c2fb89e502521322136c2fb2a9102b665880ad191e09b40b6879f194e012c1bc8c8284db02b4647826d02f2334a136cc0f015a323c3cf8ca7009a32640258c6b003a01bc62a812f05fa3254136873903ba08fc34680d307311ce662a804b18d60bac089879d009a326417e8c950f3e329c09780ad191e013c66088eb0b96336410283dd185e0e661c1802485fb092c605426d997a02b464780710996334c1368cce815b013c660804d1932012c635801d00de068409880ad05fa32540ee823f0e72303c86190b118aa061c3468cbd07321e5410282010f263364012841b0846331c3cb86b50b3e333a3cac04f198232f41eb823f009631ac098806d00e223ac7b084230996331c667859f0a691a360278cc1009a326447585cb19b208141ee8f6108361a323a3c17319a51ce602581a11a8a05d4669468d803e01c41d842fd815a012c6358131009e33040268c9900da01bc01981ff05fa32f439c90b118aa302c346823f0f3a1a6c0f18cc68e73013464c80ad009631ac607824b181620fa17ec04d193207fc019804b18d604c40278cc111d60f5c17e8c0f2186092c3bf8c0b20ea315466992c702e631ea17ec2fd18aa02b485842fd809a32640ff8033009631ac098804f198201b4035806f00e2302c346823f0f3a1e540f18739198d02b60268c99009631ac036806b00de01c40568c5505fa430c06b8bd5004a1d1c64a8c0b047e1ce43ca47478032367c39cc43f19a50bf6175804b18d602b462a81130f3a1fcc01881310f3e329c0278cc1009a3264036806b00de01c47ae8cd90e8e325417e87a10b9632f41cc91a907561ce420d8cc70f2a108c60747a1809e33041eb89148e8f0bac0258c6b015a3154089879d0f7201349708c98815b0bac0258c6b02621e7c653804f1982013464c801f00e20c0c64a87a10f52303c12595470e8e1edc1eb878d197a4cac05647a98096068487747a18342430c0b8804b1a891e7e0258c6b15562d843d0879f18a91e860258c6b0f4205dc0b88c8f031231ea3d0cc0f005e2aac0278cc10f52348c59e83dd07ae336465e85cb0f42325259ecb61009a012c64c820318d604cc47592ec8f532d84555804b18d604cc0b58c7b01f2048c3d487df1f722cf25b0cb6118aa0bdc6584b6185d642c259ec197004a0df465d4aab809631ac0278cc109ba333c26c8b8e922b172c65e483fa16231523d0c04d193207fc0258c6b02661e8462a90b105d64b5497047a185f21e7e89c954a8f2f07f43cb8201194e00941fd80ef215d1e5e1ed8c8f026e348c01788eb04061dfc3da84cb197a172c64a82f925c11d1610187a08e73132c6678cd302a6167c9cd468d85f6044a306c3e502821e022f0c675256d13f618192a0811f22940bf4025804a37ec27e8d03004a37ec04785cf1ac236e40cb8ea506f23a6407c8e9d05ee06a492380251bf6023c2e790511ac236e40cb8ea506f23a6406f804903fa34b41078087053a3af430692e28b9f3ae401285e087ff05349d680fb25463f5427491bc83d704fca64408f922a13f40f58eaf011e3a642e783f907fd173e0f58eaf01da012c1ab43ff87e6545a047cdb903d63abc1ff879f0fbe023c1fc83fb1d6a4e3c75e408f828a012c0f58eaf01da021c6dc83ff0f3e1f7c27e8d03011e3ad4623938f1c8a087475e408f828a023c29a43ff89fa340c47e8e9c83d707ac27e8d03034220fc74c8e9d122a36e447e879f0fbe1a320f5c4fd122a05146818e9d238e3fb41c68317068e36e40d58739021a012c1ab83d51cd6011423e803117a23aec9779345113e3ad409d83ff1c8a0bec0ff943b0f2e1e743c381eb0f090ffe2e485cf07fd1ce66dc8ea508fa023c095811f1d76066426b8ca3229a3e7431587391eca1d141158fb105ae391417d9084922b05bc75c468d82720ccc17b838d17fa0ce2343caa5193a3f0a27ec1791d710cbe1fd8f1483d739ac02f8aab21d609bc23588f303d639142e48c628153083c5e5408f835a37ec012ceb90342009463b808f02ea30d2047c0251ac2068463b90451d7605cc68190c91d3a1514197891508be3abc27e8bad032206240218b61179e2f345b28ebd0d822cf483c87830f0a15fc3c6879d02260bac17d8e450436023c69581dd047e4be420d8f60811f138c24186870d1a3d84054808f06b620bc44991ab22123e9c1b38b7296cb00946b081a118ee411475d81731a0603d474e832f08be3abc5b18eb52a2e01e417d85cb1c892d8e0a9858b27352cf610283131cd50cbe74c81a1004a31dc82289151ac23aec22f8eaf09fa026c5d6804900862d8459e8c351d7205cc2a28d0311923a7461b879d0f1e0cbc3c28e451a5a083c9508ebd0b9608fc96d8ea6922b00c40178d0302e230d227ec3d920a9009675d8b631d6a068401285811d5e117c65181931d4a0c541ca402596c63ad401284f709fa13ec7548c411a0600c45b283db008e2d8448a907896cb03640658eaf08be328a48ac02509ee2d945e88cb91d3234b410789151d7a172409392a49973068418a839098832f448de92a297fb0c7c6964025804a3abc22f8b631d6a00947578bfd275a2d9409581471d32340c0188b6111d6328c06581931d4a) (ReplayFast.packedGroup 6 0xec4781403f89b60bac0ac80111e1e013c78383d9009202b4067804d1cf2012c6bb827b0d0a00fc018812f02263c7c3ce87fd1eba1e140ca848f1e4208046e5841b0c92009478e88790d3e151417644db82b20044787804f1e0e0f6402480ad019e013473c804b1aee09ec342803f003a01bc93790b11a2e00c409784db091e3a1c405820103fe41d40128e592672077412d8c4489b7012c6bb8049015a3c7c0ca8dcb21263c742a289931fc6240213fc0cf091e202c83a81952672372c0b88c4484fb108c78e817d188909ee0ac801104f6013402585430da61b64198427b809202b4027804d009653a402988f104f609f40cd8d5884f7012402794e908262674393805311e2100461d89710cea02b40268bf31cf209fc13d93cd11821934314883102b5122e1148e3082b30564008804f009219d4a748d630802104c245836b1876012402589e312ea2684375837d21b621f47cc8b0d0a79122e7d3836b13cd0566008868506be40d461d8049009e29942fc94e908263e9c0ac42ed933225b48008f690e9e1bf4666415982b2277c4cc915712d905668ef86ff0dda2244447881720321c640ad8891102e50047d6815882b725c481f899c806f0b848514011802240d4027804900960bb40ad89d1006e1d643ab830b091626642bd8475130a10244b6848319da0684346448b809e01243134037802200dc398815b0ee10bb601b8011206a056c39887710eae1bac02780490af215ec23a840905da450c443877b0916256c4c790d712f1122e33c848b12c23adc3b1448b8906326ca68897c85db25a44cb90d71301067e0268049033d0a7e00d80191e45056e01b80110ece1cc40278049017e42eca744037802240d401b82ed02b6252c24589e70dfe0d8c024829f13ce23c41b0806b009e0124a74863b0802104c1aa896b1339122e3b3815b936a01b4035804d009201bc03889d70ee219e43ac87571a62272c0ad85fb198a3a14786827d105d0bb63b582ec876f013c02586df1e490bb63b292b3206a0044026801f00e2195c37b93a510564a7216acaf30dfe2cb201bc03713be2744008830b00221d9417689e30cce0edc16a8999080640342bb43b78ac202fa176c48305ab4acc4b6415b809e01242418c5712e100de3b589de8023004401b876d0ede275a01bc011107e40d42b8889d115600447b48891102e163c2fd8fad26be262a008d035113a22ac7b48891102e224c41988450e0a176c2ce85950afe013c026803f0092012c037807100221a1432186170ade15c40ad86eb10aa50d42fd928f1a8e1c641568d93096e0b541ed88d71132210c01b42d58dd6205c38285fb0e3250d433587251ae2136c17684dd288635320adcf69111e438c4cc4011a06a22744558f69002205662b78571130225dc61d900112ad004681a889d115619ac0088d790ade1dbc4cb4011a06a15bc44e88ab002210047b4888f009e0124a7490e3132d004681a889d11563da4447901911221c1439285bd0b3a15fc0278049115e25a44b694e90dd618f44ac8897007e012402584bd251a055c3e4815b02b2300c1db848b101a248c8e0801105aa462c47d48af809e012461d921319fe22ec53c88e6915740d44578573115522be3b49035115e15c44c648af913a278c3b789db0bf62d0244ed03511522272455c76d13cd22a6027804d0cf64e7244ec9c50ae615bc4e789930dfe1db489389ca907f1db44ef482f917223c2416d4010a1e2612415d0210af91fce338939c8f93013c024804b17751c46209854d02de5372385c70b299914a60c19447030d130e37f9273255d004e8ea9021042e1c4433d944523f6004c17e84c30a52375224ed1d52042085c4b38127093a28b23dcc2291fdd1ede28990cb105a3e64410883528ce48223d4c825110d1d4620487508f431bec4d486e68f3f02dc66d47978092013c81a8fab21411d46330863e8a13198431f82311ddd10962fc943086e719bc4d542e995260ba41b98a3f0a1245ac55e437386e6534c554437385d21d447f98abc85d30ba44fc935b15250ba617489d1152610945548b4912221dac3b38abb157a192c4158a3f0cde42947b542e98d0a1e5c1748771073a2a4a174ca93169224443cf904306e60ba4a36479f95261e84418888722da1e7a3d0c7a10f923fa457d90108f4328fc157842515521e5c1858669152645b41b38abb26322a8425e92bb113a43da3cbc769157a2a4c3cb888f1fd21db43cfcafb157515de41788931aae14e21b6c72b06da08ac4549402884b1094185903d084a0c2c2ad879f084a0c2c3b789d10f422aec2bb8a9d115e44322bbc577084a0c2c9488165152515de212856f061510962bb8a9d0f422aec886887d1ec610942bf8579157a1dc45c38f69147e515c55944258f422aec2bb8a9d084a2af4886887d1ec61e5c54944258f422aec2bb8a9d0c9215fc3968b4912224434442880710661ea4550870d0ece457c4e88a3f090619a4a7384130cfe3dfc21282af0c7e057c474886b13f11ea688688870ef63e4c241870f1fd627422bbc57f0f42157c3d487710aee41943db8c971e8d1ede3d0857f0f5215e43b847a98ece157c3d08abb1f062af42bf8911154244ec0d090948f43244450e8a928f3f3e0c5504797970e3da451f836f15651e5610f85b28f270c8c45593ac8e7304f406b88428d1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dec7c9406b8e922bb459d404f803a507401b882d009e01ac383801108fa01bc4cc912713be36b44e887a30ed615a497c406f8dda004423e801d01e212e43838583003e36b441c88350cde205c89488db0e322674841899680d700dc00e801108fa26144bb84bb0dfe014e6a18582809f00dca0e801d002211f4027898501e24e944c5404f803a1c1c01b941d105a004423e93a5009e42842c1801f106a19bc7b1874f06be067c47880f111d9013e00e8749274a00dc383941d105a01b4008955708fa012402584990ee202b46c7818f033624d42c440378096014c0088049009e06b401b9194809f013c02580531722140a029c01d0e92004423e804d017e06840d6805300d601bc2868575105630ec0388587106a3d8c7b489931c122582037c575009a00743a480bf035a013c02588d3076e01bc03580530342004423e8c3b00e2161c41a8f631ed22e1c471871506d2428a038c98f12b63a044d2406b817e06b40ac89b50342004423e91f900d501be5ae882a80d700747b488a91395014e0f080bf035a0124029806f00da01c4008806b096a463c675804b190601341bc8b85076e3eca0f0cfed017e014c02480ad02de05b4026804b189e3bec747918d1a920df42e74053817e0e040294159802201ac0388158817f15c405f81e111ca45020f0c22f0ae2078400e87490ee108be038857100da14d40f0801100d6117422a80bf045e00648c7801b02d240143978049009601bc1db913505a20e441a7863f087a460a0f0c011093202fe2b8801108aa42841178019003615d40b4872f017e42dc036806b0092012c037807103c2371c8c1422f80220124025822f006e3512117c575003a1d24036804f0092012c038853511a608bc61d9141054d08be00880490096428458780bf8ed602fa0acc8e50a86450425a40bf802243444728543214100de2d5859912cd007e7cf874a803b0044024804b003e00742cc85a50b62343a00ec011003a126405f401d803a012401b89e31372007c008806d214225d4721841313421edc4c6888912cd007601b89e31372007c008847d003a0124025806f017e1aac35b86b10ed6279c3758c3b12ea436c442887d110e201c7cc877b0b0e160c0d08513131a15d44d0840314524db44a9853d014a0ea41178d3b0316466c48b88c6817f00dc00f801100d601c425a92b30ee100de00f804f00360064024804b006e1da43b387970c4e1d640b4897b00a70e1c7c2401f803e014c0d6804f00360064024804b0ae61d7c313836702d22bda029c011003e05642c680bf00a5056605f80490096465205fc01f002216b42cd8967131a013c02580bf15fa3ce205fc01f0022166c2d68f4c80a701240259182803f007c00880530932013c024862725f202fa029c04f0092189c85f80bf0cf20044036806b00de01c425a923f083615a421b852d283a34c40ac827f00a626fa13fc52d002201ac03884b50836013c02681591e9e50748ee80538c860124056804f009a012c029897d12ee35cc0ca8aea80a70124056801108fa013c025853f005e032499c878d00a6264c6b38f9280a7013c026804b1cfa35cc7a78053174217f49c541598a5a013c02689b51396262c2878f4e817f42fc0ac897920ca02fa0acd0bf0a5a20b47a540bf809e012c2a8401f9372007c0ac80bf1319056600f815900da09fc9cd8f4a84ff26e428d89e282b3013c026938d0e6e273a00fc01f04fe246c7d389e7002211f40358071096a276c21b8643249e1bc44428833233a05642fc94fb139d09fe4dc8fa713ce004423e86f302b2273c00f89db0c8621a44f1401f803e3e9c837801082b3013c02687f31372004423e804d13b640848a188872236433201fc1330e89007e008806d0036007c038803f0aea056424c827f13ce19442b091af076214b408d94a084ff00440ac849912ea00fc2ba898d137211f413ed0c52219056601f8575002201ac03884b50abe26344dc80bf8a1e14b47a5403f882626e4008806b00e2390c25a918f131a14b4826401182b200fc008827d13b602fc0d6827b13ae40d42b889810ade44444cb40bf807e056413e9035017e138c49f427d82b20044024804b04fa02fc14f827f23290a7e0088159007e09f414f80bf009202b4027804d009605bc0bc817b1a5e320c6e6837906fa033c6968adf004a38fc34882ed09020f64243895b24063e1c4d242ed809202b40258e051836065460f429f817e013c026804900960bb414f816f19060df425b429f8092012c8ca890b1a8a0d9414f42ed817e40d4176804f00d6012447a863b017e012c0b78c831b9a0df46e78025206e0abc46342ed8092012c13fc90b1a8a0d8c14f427d8096012400881ad232a15bc0248011009606b4485806f00da01c46a2806b06c633aa13dc06d00d6006c2b3874321a2497c7da4159802246d2029c04f009a012c79d8f4f09ba35ca01bc70f06e200da01fc01102b200fc029902f04f615e400d801902d201240258c8284f719cc817872b009e417c1a84053809e0124a74863d239e012402794e900a6254c1b088d0807f00440ac803f0e1e423201fc27b0e460564008804f009a012401f8c3b29d225d420080530c9223d44f186eb21b602b45f98e791f9a221201fc1590d0a0044027801f0092012c03880ad1aee3c3c78383d9007e345c13f841b04fa) (ReplayFast.packedGroup 6 0x1be452986eb087a1d2c30c8561126603c4a2f8622887b10145278a5103b61be452986eb084a291c7bb843d1491101652880851496109452387032092101444a8a99149114b6a598a4e83b714b452481db16562952296c1db14aa28ec2128a4714a2021452587030c4a294c54c94b3110e005452741db94a228ec3778425148e021452581db14923ddc52993a3149e0c249598a4483b71014527852d03b60992296c405149e2d1c529843d1ed110162128a4715da223c7f493a515f6294a0edc425148e29440ed89af1121076e5a38a530ce21c4c2128a4714a21c0c3a5861924b902160ed856714a610945238a51010a291488688830fee1012042c085149e076c2b38a530df604665288425148e1bac8a188830fee205c538408583b606b42b38a530df610943b78561148a159487384ab0ca615a474a808525022734207804904fe031408c852d18f9158652884250ac2291a2b4c1db0ede156c0d6842521ce3a54042928111be01222b3d4db03b5158688695051105076e0ed876914aa1dbc52786670eda294c3218a3b14a22bcc9a4888f06b63fa44f5910d242629120edc1db0ade29242b98a55084a291c52892892a12294a0edc1db14a610945238a511ea60c342d194ac8ab30daca8641db884a159c0ed94d9035a16d4a4e8529010a13541ca44258ab22954212862514a515662128a530ab21e8c2ac85610cd65294132456386661cf22b0c42514a6294437f85690ac229148078a488ab315b45278a51084a294c2ac8a490cce1bfc8078563148915b65288a4f149615b42fd82d48adb292c5288a4f09b250c42fc82d4884b13645288627149e190c2b68a4b249e17b444188170d56295437f8425212d1aae5288627149e15b42f6865f84ca15ec17e456d8c4e293c32f866714a21bfc37591271492431c2b684bf148a44344428883108a205c38a90131d7d197ea788a548c4f189c98b8a548c4f294437f8627224e2922313c627087b223c7f48a5122e62914375919713d60b2c21e462790b63b8a0f6d0fd15f5074e0e98c9f277e07b47bc41dba73e076a30ac231082a18fa0edd35b03b6189c312865f0dee4acc9af8c15163e159c3228b5f09062dc44348b6723b229bc33486ab0d2617e430a46aba8022d7c86688608cbf197c31286271609197e32f873129da1aac0ed47318c4a189c36fd35f0ad22b3a35cd40503051aaea0e8679890620a2313c6ab0cf2197c57285010976076c3138acb22f644bc3a68b591062055c29c84010d71189e33384030c4e15da35cc1db0cce15a405b9133030611f40d091fc8d571bdc60a467983b6197c28085570dfe1aac32f94ed0a02500433c85610e92076c8aa918f08fa14fc0d093548d571aac0ed865f0a02155c16a85f90bf64acc58b89628d571aac37f81db0cce403c9598a868d5712ec37686ff03b6199c392865f29da500434fcc190c422244367914a83b7197c0ed8501a9da50721e1c6d70da60f0c28042a98552098c10883268d2b3f24402826a884f15f427d94e883b7109c0ed468da5160fec9e646738afe01da0edc673274a076c5714679a952258a339c6730dee35ba339d2b30afe2744a00935b09762b2458086ff0e7a271c776833306be34e40d08b7a8ca3038c72a46358eca3ea2314c3410f120c9c38a93ac84f706a413d46278806120c8064615956243822fec76f0b1d140e3bc849d8df61cbc8e78fed06c6173c46f82391fc22ca21e8d30f11dd004e1e885710026127428140138ae20f4400945a9986637dc0698c208b4b0524253458f8b1e16942d485a10ba5004600887a08a13004428445d380221e520fac01103e9173e0088ac08b63004431a459d802221aa2cdc0110e7d163600886b88a43004429045278022149a10fc011043d0c36008830c882f004420b4551802221622a1c01119d114fe00890948a7b004430a452d80222322287c011209510ae008842a812f004404b435780220d5a26dc0111a6910660088418896f00443a041678022059a25ac01113a912c60089560894f0044486422180220882250c0111705123e0088b7c890300445a2443d8022217a1dbc01115dd0ec60088a2a86cf00442e94365802252ea1acc01113c90d460088694869f00444f042ed80222412163c011094d0b0e00884b0854f00444d8429f8022210213fc011134d09ee0089300845f00444c341e1802225fa0cfc01112e5056e008835882b300443be40bf802225ba056c01112c9021e008894e80e30044161406d80220b1a02cc0111281013e008893a809b004449b404b80223f42016c011005901260088086806f3e34756401d9e26160478540198ce618fa008c0110031006e333911880231de400e80ad00e2444403880bf0c86004423e801d0cce02b43839049112620cc34b804f0032505446d82af26b622b200cc011009e06b400d80190092012c01b816915ee16646a24037809e06b401b806d009a012c2ad856f158e1b9436e8059065a0deca4640bf809e004425081ad0092012c0ac899680e301c400e88f10cde02b438383611ffa223c05f894a82b3156c2b78d0e817f40640278011092e01c4a0a815a815b013c0d680110092012c05685a50b32343a056c04f035a01240259195006e01c44c5804f003a004425084970ade295c4c086c512ed01c602781ad0eda09ea037cf69112a)) (q (ReplayFast.packedGroup 6 0x1549cb8bdf07e626dc01d8bb701c607260c98b9e825b17042de805f178207a43df87b502222f6c067814700b62f845df81c9047e04b41f283e917be2fa40cf8223178e1a6c1238b98825b17042de805f178207a43df87b5177e072406781cb0f8620443de8ba5006204445ed8147008a01543c080c709622fa430182b30259072e067805f178217042de80fb2546490c1758bbf03fe4872088c0cf00be2f040e58ba501f604440ff9243177d072e02d84cb17c1033e02d8be103ce2e9406784cb17b5033e5e9805f1782080c2e085bd03d21efc3da81e7174a072c5df805b17c21f0c40880cf0b962fa20e5c5c105f2072a0f3c05b17c22f4c2e085bd00be2f0410181e90f8620440678be902222f6c95185cb137504462e085bd00be2f040f48787008a016c5f08055006a0f843bb8be302f205f45db80d11731033e2de8717041e0fa4302409187762f7202fc31717a6016c5f080550b7a017c5f48717041e0fa430288110fc20cf202fc31717a60c9418e8b970b82017c19d8325063a2e5c36b81110442033c5e3805f042e0c5c5e9805b17c2015402383db03ce2f7c06d809117b6172c4dd8bbf254600cc5d282f92555079e02d8be107b6011c02a83fb136e2edc06b809117b60e7c2e5841b08762efcaa28b988223033c5e3805f042e0c5c5e9805b17c201542df85bd09b213e45ee804707b60ef43ff87f90fbe3ee417592a3174a00c44d19397176e2f7c1fd89b6819f079c0948127033e2f7c18284f909822f7408880cf01aa2e7c6138b98860b079c02f831717a60c9418e8b970b8242b418286e683cf017c18b8bd3064a0c745cb85c103ce0cee37391bd060b17249518bbf174a0be441181ca83cf0c9418e8b970dae079c088822197ba0fc426741e7864a2e5c0f38bdf01b23e5c5db41e7842e0fec4db8bb701a2032c5cc8b9f051a4b3a088c05b17c20f6c023805f062e2f4c02a85c101222f6c2e589bb177e4a8c0198ba50efe0be482b409180b62f841ed804700aa16fc2de803525ba01a43ee87ef077a1444265833b2aba2e9202fc217062e2f4c192831d00b62f845cb805f03ce08241058107177e2f1c0db85cb061e2f6c110853b022221c40a1819f0122184c0288542844313dc5f24111a8aa0d441d240918b7e067c0248bdf01d6039c5db8b990b02108c246405b8292016c0488bc1062e2f4c0f3820f09d24c8c5f4409180b62e5c10181ff040a02445e98bbf17d21c54274831110ad0246101820517a64c945f4405b844204442e085bd01222f040f487870f7e011402d8ba5006216fc9818bb101ee1dd40458b9926062edc5d2803102920154914802903020c145ed830317be03641ef877686070fe491642218b8216f40488bc103d21f0c3f785bf044104462e085bd01222f040f487c30fde16fc088822189b213cc1e08bdc822317042de8091178207a43df804500b62e9401885bf2ab22ec407b877501162e640bd8be2812308845db80910a56168c5f1409184422edc18b8bd3064a0c7402d8ba5006201545cb85c10b7e16f426c84e909e61b9c5ee804701222f6c1eb83bd0ff61ffc3ef8be302de05ec19c8bb117320444045877481230fd404885c717d10246018814901220c0c3ff80c70fbe0124aa88211177d0c0e2798bdd008e015404883dd266108860a4831f17b208840c691d3176108862778be483cf2e5c101820f04122f045f48bbf063a0c9442b412d978e0e145f540918b7e16f426c84f317ba0f741de4063840208145e3822117d1016e5cb83fe80ab17042de806300aa2edc09b813d02622e945e98bab062e4a8c5e087b30b82024202ac05517c204ec02d8ba481230bac181812c80b705e45f1405580b6015403185c10b7e16f40488bab025e2e942f68bc103d21efc0b581e68bdb02445d5813317a604bc5d2831317b205ac0cb8bb083cf2ec407c8775011605dc5cc412d83962efa048c05b00aa018c2e085bf0b7a079c5cf812d01e6040c07d8bb1174a024409c877517a61efc18b81e9178104b60328063025a2e5c2e085bf0b7a3d7c2298fd509b213a45ee91bd077a1ffc3de81e90c4d079e0328063025a2e5c2df85bd01be079c7af84531faa13642748bdd237a0ef43ff87bd0bda189e5e0831717a64a8c09c8ba483cf0194031812d0b8216fc2de802902523e7407d826f174a04e45e9831706322f040f387c30fde0eec5ee83ef163224ba2f6c5c10b7a07a22b9c28d26fd1496097803100860f6c292456d856a218c3ea45699836303c0c78c228acf05bc7f6456186b63eea296c327087b445c1944425a14a2d62029c4bb0dfe146c894805310da11f484b85f911350e763bc849d07390d5611d816106a909f6a018fa904fa109431a876715fd10967d48765084a09f458144258af21094241827d0c6a20a4573442584fa2b547d4876515e109f656a827d084a53dc56944259f521d9c13e8ad5084a120ca7b8ad922e6221c3bd94010b05109613e94f715ad09f656a8425061610947d4876713a2120c13e44259f521d9c56a941d0a2645cc43e88871f321dec8658583090652245714119887a294c2128119148910f63128404884b021452581db0df610945238a510a2615848b98a4f27e2221a08cc40503b61bec91a8a53023214b2202c1db0df610945238a51010a292c2898703119e232c52a8405149e) (ReplayFast.packedGroup 6 0x1e343ce87e7258a08fc1038d1129264bd4a1d8efb1ca60bac2c885cb2542500477f8e750bba1812103c207275907760488ec503ba0724a49409181020de47738091196204140cc8dc284430e0c74e41058102033e0b78efa8123020406780910b223bea048c081062e39d47af80df1f3a1a0c9d68d11062a01d42338bed113e1bec0a292e70706135c1a380250546154c100822b1f6205ec29580911ded033e040807501be2fb444f86d9028a13bc27d8ef71dd60e0c1bc8047004a3b9c1a98efb02f205ec6888c170276117c98c8ef1292612c477f86c105721a4413781ce8103041477d857f0102033c2a284d704370dac2be40cf9c26041410d90b51b86062c067421b820a15fc50241058102384c12381051dd611ac0828eeb04423bdc0608e13010203e447593ad043508860828eeb260e370c709818b08d632c2082ce1317da011c12b8149260e370caaa8d1100620884762818b031a4bbc9738cb11dce008408283230dce23e4012873928860f7484e85c91dfd088612b93071b860884709425781024eb477b83db1c26011c04080f90436091e53e8dc304430634110421b9a2200c47098ef7027e524c83c81c99d8a08240e440819c2603e427784fb1dd6086c1238257187e020412741c98392394a040cef707b6011c709813f0afe42d477d808104be10dca494081a16a117c040425f9d8a344401886b501de3bfca58820f0f021f9ca49901b0d0a182212bc4ef1c26093c85a845f1df632c40ba818b1b85091e123824f8ae25072123c4ef1c2642d422f8cb10326088618a8ee6843713dc5f68207a15a4a8a0eec14301f62fb4101820f041239d477f8e530b921082060c3e508b23bc2040ccb11c263b140128bed014a064c773818b069a3bf46e1810325de3bdc1038e75191208fc257832301823bac9a284fb0102050c0ee808308c647141e9933b1f62179c2e2863e83bb00ac1d191bd03b9030613b820b027a0f6c06042079c26064c18f8ee6840b087c2da41ffa42a2fb412b825f25fd079e22f8efc839705d477d404d809a513a0e4cec5041e172c77f412d808e23ac088c46b1dd5039606a80c901c903e606c80cb01cb3bc4067c45f196102ae0b78dc28123394c09d810f187e02ac77880cf01220fa477f8551213a3b1419c87d70fb21e1c3da88f323fe09bc11f9375095d033e729810f0192034c6588e9d0706427476292f10fae1f643c3879911e64bd413792951b850246022813b021e00c404840ab987e011409d810f00620f9406a8091812201141c18379004a12bc13a8ee6812342744708ec480d30d2ca85827880c70fec24d804880b741d442340558d0a35fa025c43b01d2178458d92b6806b2f8c02a8063176e00d45f0806900b62eac0488ba501ea012c02185c10b7e16f40bd8b9901562f741e087fb0eea022c0b78bb08157015422c8be4806b00d45ed805507e6018c096409180b62eac5f18179176e0624055406980aa016c5d584dd17ca11645ee404b806a2f6c02a8031174a00cc5df802f173201a45f080e9087616f412783f300b62eac9bc8909190e172c5ee804b08622fa426e8bd30e2e260a034c0e907e60534484804880ab016c5d580cf176e0154018802f174a2e640b880e480ab2fac02d8bab019e2edc5f280f917c615140348be10b1606445ec809117be16fc2de87590afa11ac26c8bdd07b20f043f780548123033c5db805b01222eaa07cc0cf176e016c0728baa819f00d45ed806917c205441fa895517c901a60348bb7019e016c5d5819717b20e045f540cf976205bc5f1406997be0f940678ba517ca00c402d8bab031e01545cf87ef00d211ac5ee40698b7e16f426e83bc806b16fc01a80f917c20f8426583ab174a01a407c8be109962e945f1817900c62eda07cc0f917be0fe4088812d976e05440e4411181f2018c5ef40f98b7e00d41ef83ab08462e645f180f902f62eda07cc5bf006a0f7c1d5842317322f8c02d8bab02ea03960c48bb0819f016c5d5818917c602ae0b98bb080d32f7c2118b9902fa2f8a031c05b1756063c0888b9e806b018c5db803507be0f5c5ef806917b902460c78b9e80d3016c5d5818f019d00d60318bb70fd200d402ac05b1756010c02a8189031e06445d88b9f17b255345e380d700d2082c1008bd306262f02031c7ed006a018c5f084cb01f22e92031c7f50f7a04b43f8878d0fd21fb401a805b1756010c02a85c10b7e072c5ef8091018e03ac06f80e500d22f1c5cf8b9900c6082c10380ab01122f045e98bbf047e1dcc27e80f5174902460e58bdf02a21fd43de812d0fda1fe401a85bf0b7a02443f487f500b62eac02180550b7a0fbc51881fd00d2036c5e38ddf04322f049748bbe839705441fc81c98b5a14d2096c5bd07c20f7c1f183d717c22f7c5f48bdd02a203b41978b691782458c5df40f980b62eac02185c10b7e05dc0b58b991762022c07c87728223117c5f240cf88b62e7a02fc09311f1016e02f8bc1019e051c18a8bd902222f6c02d81fd040a08045f48bc702b203ac07081c9176d016e0e58ba5006204445ed80cf028e017c5e0804500b62f8402a85c10b7e16f40f487c30f7a1fbc096821b03ce2f1c0ff8bdf07ca1e0406383eb012107fe1f980ef0075079e067812d043617042de805f178207a43c381cb174a00c40888bdb062a2f64022805b17c2))) (q (q (ReplayFast.packedGroup 6 0x76e3758891111e205c7f491730c4507462cf85a7043d073e9d691d302fd072e33a888081eb03d45e441c986be02fa0e0c37716390656204843881d711bc075414f8dc214220a0c2e5004e040c6d040bf817e0e32088c70119590416069891e820337b488940f9819a381207bc7270c4103ae0708b4e819342640bf40bf80ba0e3a040c2c5019101761c491b500ba459407581a900920df41c18327071203e40b78081051a4632040c38906fa0e0c040805d22ca01c407581a9009202fc07b80f902de065207cc327098a03ac641828d25c6031433d83c7082a02747df8fc481ef02fc0d4837d070601748b28327098a0e9c1c4816b0236040407c9328817f0df402e8383064e0e248e38fd3116205ac38980f9100901c617387791e3501760a280eb07060df402e80710daa22c48e28f5f043218a402480bf05a203261e48804817f0514075838300e222c410c804907aa0df48e2862902f205dc1758389051a23ac05f8c4f1db6301c7aa8cd3005e083c1ff80c911c23d2a05fc37d00e20e0c8e28629051e0a3445881b7028a03ac10c81ad0daa05e40cf8927095901c602e81ff00e203ac0d68145071202040a0814f07060df4156953f017e393416082c505ae03dc01380fb020e4e640828129022215f42fc8927229a3d6c83d8da904c90446083953f025248dc2be8265229a1c1483d801b0906421468389fc81ef051407582ad1faa38dc9e2811b020a4d147ad82651ed2224c422883301ee17ec17490f5160503de42e85c303be190406a8364817f4a8c6e58ecb1a2e044407b82f7248e4a841018e7880bb051415e838306fa0e2402e86d511620b648e281d11faa095412e832902f2201460380be80bb051403682cb057a07fc0388389010205040a7838306fa0ab411f805d03822a5c0e781db160e19a43218015110a20cca738697159e11f433080b7075e51c20e0c12d00bb3b2c78e8dcb02f205ec68b8c4511fa0bdca5f879d0f1e0172038c3890102053c1c1837d02d605bc8e38071057a065678e80751a4a0bdc76d4075825a2a5a038c14502d6471c0b68075222e0e240408141029e0e0c1be953f0382035419482e3273201c472681951a2e035c73c8e59188a4f2c0d9879080e30e2404081ad0d4206841628071039228244998a0a83930b5c0e48a9512660ba20e4c35b16060b542ab85f92202341a0e0c389010205040a780eb035a05140b591c72a7e05bc0b6807502060e0c1be82ad03be377c95083d5032a0b149e281f9051e072416b864703810726a9f82d71416190c0e0c2650e0a179400d83b308fa12b20cacc1111d6393468b8ecb01ae39649e58cbb027208244f480bd25d9053e0a280eb07060df41738fed0ef24edc1709559222e0ca41098ddf29720f240fd414187123e9a096c36103b5044668b8ecb1cb2311c6e541059bb2349c76e8c471cc103e61468c8281cb290c542835b13e9035e6378d0a81ab1b4c39040cf8cd2199453d40c1816e098c3a9946f07e601b2055c4610ca1024604880811c2603e477e4081812202046b680ab196203240ca8105187d02ae77e80c1012230fc06a812c8123024465880811ada0d340ca80cf1b85024677e80911dee0504055809108d63bac22f8ef1216a3bec0b780df01223bdc0408d6d09ba035c688812f0062370c0bd8c3f01ca053c1fb8eff1bf204440e4414f81ca02ac0488ef701ae34440408d6d029e00c404581c1072e10720a7c1fd0392053c02441c180624e2c99640e58122035ca4940ab81223bdc0e58eeb07b6035c68880e5010235b409780310156384c0c48dc3069a0644773954d004a07046fc40ab9df602ac0e58eeb01223bdc06b8d111df6524c0408d6d1dfa1644a008525032e07241bc8ee68397024477b80d701ca3beca49931f083610dc77883e5248a02046b680d71a221e94aa54111841a0882072c0911dee144418580911dee02046b684dd1dd6035ca499041263d024607281cb1c2602442bf80811ada035c688812f0062010c1a681890322370c773954d004a070483c81cb0102079c7788efd069a0f6408841cb835a03920e0c201041639d41898ec481cb091c77880811ada035c0728e13069a06240c88dc31dfa3b9caa6802503823e8c06e818704ae072c77e4257841a082c12b8efe839713ac77583d909b2384c06c80811ada035c688812f006237e20e0c0811ada384c0c88ee7069a06246e1954d004a3bf406c80d71a2204bc01890ff08d60a747758e7507b208040f1879d02260bac0e5826f004a02046b680d71a2204bc018804317da0ae48798eff047e12bc10e81c084af2d8c76240e59df6091c77880811ada035c688812f0062010c0b7817b1b8630fc0cb80d51dfa3b9c997837d06f23bac0128ec507b2082c3c280e50f4e1364aa5424787f214d40a881e78102079c1a641ff835a507206bc0d702f23bea0a0c3e5025904160b68dc281af3bec70980811ada05cc0c48dc28123036477880d701a2032c74e8c3f1962125c0ff40819dfa02040488597140903967318e691dd10246048810501ca30fa096c45f1de102460488c3f020b0204060c17b1df502460488ef7020a3bac27d80c1275a00bc7628ef70282524c096846b03924c7c658877f03bb106c9bd4105820a370c01780911d8a3bdc0a08081028a4b9c5f6804707b6077447f87850f02) (ReplayFast.packedGroup 6 0x1c543758f710e3614342fc920f07fe0c549fc839504ca1dbc1fb428183aa2b244fe82cb0c42468c0ec8acf05822b2c375891d124202c41c5828106661dbc5628991253616a408c812d0cde386c7b88ea31116068c1f491f28c432b0c25d82c103b2296c56741d583b22b3c16081d5116a270a0eac2c10de20764567914310fa3d8c44288330cce190c8848b8706be3da40ea8404858f1dbc84441d983b2241c56241d985822b2ca5a89c316562b0ca59841d159107560fa8264822f19648e388df1162045c0ea81d9058e103c1d8461b87020242304c6091fda2ba2304c09102e6471c2288aad06b62ba49ad8a248c0b00a401081291a95180e33a8535273631945bf450f84c640942578a1485fb004c17e44318a1e0b2c4a343cf879e10c2253c14d094d010602088008bdb0ff40a980488bcf320465985811969178622f801687c315bc5bb405380a60f820f3c05303cd033e02980ce81cb014c07240c980a603222e9c0532175171e0298a8a8b83014c66142d780a60b5a2dfc05323ed16d60298e4c856f014c15b45ad80a61a822d3c053216d167e029895c8b23014ca9f457780a62d322b5c0532151155e02990aa8aa7014c3b8455180a629b229dc053148114a602989888a4b014c51a451180a62d4a284c053160514160298ada8a03014c54a44fd80a62522276c053128913ae0298b6e89cf014c57344d780a62bc2267c053171513360298a808993014c5ca44ad80a62a12249c053160d12360298b8c8917014c5a8448580a629fa240c053166911be0298b9288cf014c51c446380a62bfa228c05316e511360298b6a888f014c55f443f80a615aa160c05315990aee0298a16852b014c4f9427180a6288a0a3c0531415037670685451db102c65d98b230a9e02c405f82bb259e4b342268f5281632c8c2a780b1030605fc2fe80fb02864eb417e82bb0716038406e94cb0c52084c97140dd851a18a408d40b185b62ecc591854f259e4b3406e8451242a051c0c080fb02864eb405882710582317c14a83c525f9051e02984090bfa10fc2238a7308e20adc1c586bd028e2c62228c22b057a0b5418b838a889b46441c892150516492215dc1470682036e7ee817e80cf036c3fe87d10926019c15d4441862a4eb48e2443b85c650fa0edc1db12650a3e1478cf6887316d425385b6885f1cd443e8f6315da22144198913170e3da41af8a631b922d2a210c14b030d107637587030a261ea48a144158e06144c412440782f205ac2a943ff8e2a0c7c28243fb99ea36fa1fbc7011c3d0fc6326848a87c719fc3a843a1874200b21f0c26500262b6a1e3c2290f8a309412843c18e4a3d8c8b486d087775004a8940538c36014a12fc25f1bf902162fc85fb01090eae04c8264810b33bc04243a5a2ba1f521d1c591073909de3bc91cf1fda3fdc173863d0476057413b802d079611ea1cfc8e900590d361a0834c873b162c10f434f86820b643898369283d042637282e302120d3a1cbc661016e060c0d4805d035603043538c9d08a20fcc0eb804883a708b417181d2871f229c71c438d8e2a4b7a13ec27d02310e263348484857f00ac01483b084e34b3c14582bf04e10e0e0a6806c867f1f6419f437d84b6086497b84d508924a4c357843b23b50a56220842f016e0a541684353a1fe060a138d36f242903de27490ac80130024910408da9de174a035c6850ba500de01b8df680a70e74029837d00d603dc548941d04e202345798819112103de959805306fa09c404680f71592199c1a940f7811a1bbca0e827106fa1bfc201940101ee1cf4178873a80a75074138837d00a602321bec37d27464e94571437d86fa1bdc9d2914115850df6138941d0aae0232035d41d04e202349d2806b06fa155c91a8ac286fb50041b2406b8682471408786f9011a09c4a0e940100d60d9456b91a315c501ae37f904f1026206c7b1880f10ee1d2c0358fa1212e198c389912486cb1bb437f80f709761cf4169912906663f2c409942a86a750041a8c6ef0dfe1c9425d869e869b0da405f4271811a13341388625069a4e9432b85010cf22ba21a6c625099a4e8c58042718c4a133436f408da74a0d341ce83531f4e1dac4e883650cce0d443b6830b0c8a120c2018577100e20cc214926529ce08341be808d04e209043e6437d880615dc32286670f8e1b248074365873a3e9c3b28b0486a33e9c3b2839d160a0e741a88353a5662b2a1a8c9c7069b0e74572434b880e201219dc64d1edd04be097833a80d30b0c3b78068868b1cbc240823b00590d0e1a1834500910cee021803121790cbe54684c8863b063c64a43059106224489542fb90261fdc7b1888322550be61718a9a85ab0a8496682a285730e1c0484269845609a43168686851f394472482fb1d850416017810484ef026ca5793a10059052e0a5940e84eb365471a91830322553478e425f9c22382a12bc6530899004612f8257029a01641fa82cd094e0b3c51882cb00ba14ac13a86a30d5a11cc41e8fa529d223a427684e70d3a1054008852884eb053416684a700b20ff41678a3114c9097e0a6805907fa0b34253889b04be05340be805907ea51ca12fc2570a5605cc6304257829a01641fe82cd094e0b3c518876f14c900663958018848f194ca38401d803a386a110c21f0b7507fe01080270e2a299a0f3c7710121)) (q (ReplayFast.packedGroup 6 0x4eb4022831f19f60c54736800500ae03b492341519efe000c18a954d008a0c6c1c6831f114a39b467d8e67000a01145dc8e728253506c132411192164c1c197410d8cea127c2dc8c7881db33ec17b8e72809b3c7c66b819b1b3100560d68151002a03b41fc917700910056295801503560d5a00ac341068e00541c3842f06f201fc1fa83ef142618ec8e7810d254613bc0948473259e03140c28023009a10fa086d1d50e2a043419886d90dc61b94088410da7c64b8c6958c82815f04b42c84015885e0e1c02e86c106f214340d090d906820d1c3bc81e703560d5c1fa941d015e04340f992a1095e161441b82d7028e3fa400a89f683e70fd402e86c10c5612cc5099471087e3894287410d80ba05dc0b6817b021a07cc150862b107a48520f9c317190623a461340af87ea0174134822b02ee05b405782d5021a07cc1cf44b39ee64f7224ec2ed1ee910be11181ab0bd9100638985f087b31704a0e43539ea20a241e9429ba59e0d4a136c1a90356012212cc5af0b2a164c2cb8e28843707848a64201893e546a0eec8d915f504de0b2843e8127297c9998c790a8a024c6258e2f1e7e15fc4758ccf1626064c78b83151da204dc79a84fb043504de717813701b215fc1ec81dd063e3a2a0eec10f0062080c3bf81dd0191024e99981751c5e04dc08780311e7e31e4648818d03163c5c6678093259e096447c846b053a1e740128f351d16078e10081e284b330047178c91266615fc690817f04da4b3c9668e5d053649242e9825924290ffe6678581198d0fde4618c58878f0384146821305fa4b8a1dbc565022d0bee37882fb09a10dc66a990da857f413c45993e8855f4d6c128c03513e219a42928251144228241418a3706c2548a141c68500c5094601a94d3141109362fe8552838b37846a8818f192502ee0d6855281334dfc0904035850600d41db405b86b6142201ac2290cd20abc323868500b61324391809905d20d6c8398885160a1f1441991cf1fda094434b823b047200d40f3809102ba309423e802d0bfa0afc59940998a062c1202dc36100b60b1c1b9888f1fd2026488f82e90a060dc204cc229055e0d8402d82c706e6224c3e58f330176191c3838fff111a077c2fc801b08fa0264267884f080214241b182e1239e3fb443d86310c6e1b4c40185d080b7016c2848361045219a41578647239e3fb431b863d047608e40ae802d170e224c3e588331e661a5c05d847d2325016e1b081c505d20d6c02d41c5a346173c8cc8ae480b71c941148669055e191c5c486f3110a12cc12687c50f9620cc3648705038a094479987d50d2e0f1c02d43b78506191c3428a83099a199c2028363093a0ba41ad86f303ce10bc15ac57104ed0a0e342828300c60462141c70f06d61cac3428283056a1bec1a0934d238e3f640a18c12856b0ba41ad83f6850708a433482af06d61d7c1858647076e176c1ff82e9056a07142059073110a1f143e5883304a21f5434b94e70bf231342f9884703be41d499c828288171a141fb405ba672016c62642b586d60edc1ff82e90d0a0ad43e2888517120fda1ffc70f269a1d84395834120d21bec9258fe707fe070c45843ff8ada17e4a3490ed23c50ede1db82290cd20abc1b5875f06161a1417483f70de641cc12688851106070c41987f70faa539c2fc806305d21bcc0378659263217548ad82c687ef018c28443b78e1e0dac3c4880511610dc6323924f0a110b1e56c8503058e2d54186c70f23ce018a163c2e90a224d6c3bc8a1b223e298a140c70f23cd09862fe830c83f740647f4861c80c71de41b882e1229e1cac7f991cf1fda3fdc55782e70c7a08ec0ae802d0502018c1c28dbb04c222849a392e7268a084caa181fa8503473c11d8fed02ba0dc45bc82e7005a18c47fb8aaf0a061cac967946121fe01eca0780c9075a1782031d1cf04763fb40ae837116f20b9c0168ff7155e534c140816f02e605d41c583470692018c973934508160322031c37105ce3fdc170870f06623684031843e85030a047f982e1239e3fdc1b882e71fda057438783311b4209841a3834900c60e1c11d802d0c7a140c8a792f308ea1244a07818680c708ec016863d25e611d403187aa858308ec1db42819fda05741b882810692304a140cfed02ba0dc41c581451825076e71a89311e3907666fa8d5d03223a820ead08122250446373890f0376175a037c62100de270c75f81d9159e19ac08882c115961bfc82391ea80df04440ec8acf05822b2c37586ff09b2076c2fc828104ca19ac94186410c9627f40ea8ac9059619d416386bd08fa01ba140c1db0bf2076456781d515920a0456541db83aa2b241fb8aca822307545648acb03b6270c08883f787fe099430583f687ff07645678f69290222421fbc1d9159e07541408ac88223076456781db138607545648acb0bf2044413282818e2648dc08c8361141d04460ea8ac90bf2076456781db13860b0456586eb123a24847b48891112a205c3bd864f058e2b14289806f02221612037c9c3158a07640378ace83b718842ba82c11596076456781db034206b44998ac483b7075456482c10c42468c543835b13fa0b2c0ec8acf15961bfc48e892105020da408c91c907ee0ccc1ca876f158a50040ed80f087ef076456781d515922b2c37f82c106d204648e48891102e19bc1af8621097e) (q (ReplayFast.packedGroup 6 0x40c04a8175217205a42068097260e4c0c274854c812f15fc1b5805d1f06025a098d2e11859023e18d80e12a9a017c7ce808f02fe31445ce8143268d038e1bf80e32a9a017c60d8189183d038e02e8d450ad205d413a40018f6a41d417a824b0002029a06fc37f01c60dfc04888b100ba037c034831f1abe38f40228131192a04ceaa6805f299504c60c58e611b5e4c1c72e80fb254633e207dc13d01db00c417b92ed0a323dea02dc05b05d1037e06580df00be3252071cd55031e062464a954d1b5d037e6f280d11851001e09e803305ea0ce43ec87b5038e47fc00392ed0196034403fcc9900be30b201cc23f00d20dfc048805d00fe00e46a78de502660bd410483390fb21ed40e6403980fe037caa682cb047e01a41bf809106d6017409e80e301fa22c40b8811b27ce502401c90c302e6020c07681a70f5a1ebc83a87db01f60bd4104833881f73254aa78c2881db15fc7a99333012e3fd422c8715029e141a071c07f01be553411f806906fe024402e813d01c60bd410483390fb21ed40e3800d248e01e2071c31d1aa901fe1bf80df2a9a23ac11f806901220ddc02e88b1063e4a8c6af80e3027a01fc64a8cf9019600c417b92ed1ef60f5428c806d0292397203fc2f506721f643cc87b500fd038e6f28deb19e22b8441191fe81bf22c416482bd047e01a41bf809100ba037c6a292cf018a027432d826a81bf4a8c18f807d027a23dc6af83390fb21e643da807f19f223f46d7407f838e47fc00692d919f901f66788dab188e3792034c37706fe01a461c805d1c0e017c653818b1b7a0dfc1bb8069187205d476d406986ee0dfc02e8e07005e0294068806900fa3b7406f805d06fe0ddc1b58e0700fa01fc18f80e31ce1037e98380df02fd038e022857f1c0e3b4476b8edb1dba117c22c8ca71d9e062c1ed8dbd0a8a15f426c8127033e3b7c58885dd077d037e18d8bd7028603ec76e88a5268d01a61bb837f00ba01a403ecd651c0e1f3c0c4954d1b7901a61bf83770122017470380d100fe069c3d6907500fa092c725823f014a2f5c1b180df017650741bb837f17ae03ec0a1831b0122017470380d100fa092c7258219014a038c0c180db011e087c0349347221d038e9d68bd7028605cc21c84f7040d02ee8e285ad273202ec0bf40df82921e4c8e285ad2732036c05dc1870ab634aa03fcbd7027e342464287931dad01f696280a71b7a0224aa68ca680f3408c678407382ea51c421f406787fe323a02bc6850aa5011e0238bf10e5a1cbc5d9952b00f1011e02380b101362d0c9ad80e300fa0b9c7ba82e12182140c318815d04ee00b4979839b10f61b4c9e84047816243fc03d807f259e4dfca578e01008e015c03c8d751d46310c70d8f0b00e604c4124839100ce54a4a0781870ab6456400e941c80cf0b6c07e80bb030e17f412685330d0a00740d380670f6102ee17280270e2a0bf46d0407980ae0b6c9bf94af259e0e2c1c88341025a02bc5528c9d08e201e401480fd030e09349c0947f264e050427881fe80f352bc9bf92cf154a098c87f807b013654a4a0781870ab609348ac941d166e06e42cd911b055501ce87f807d00fe4dfca57809b259e3a8c6218f0b005e01cca9491a31d2a0074a0e855b0b6501ce70d8d7502621bec175802901fa042c930848f19be4ca41e981131cee3c140f1879c80af35ac77281911c1d011e967804700ae040c04d94af26fe43fca95807b039e104c83b91a326320e2c15b83110cea180ca0e859b003a3b6464f80ae80af011c967817f0c524a8a023d2cf062e011c9bf838a808f0c5c0bf93ad078e0e2a002c6850499000e0228047000a01cc03c8e7f1b6611b4001805706d239da02bc04506be06346f38e7300ba399c151822b11463a34124817b1855000e023804500f239fc2368073000639dc08c83611eb22542001c04500f2011c73f80051b662f0c00192cf06360c54736805701760e04748405780ae011467d80ed297d02ee9d6808f09fd01e6001831f00e601e4001832522ce07cc0c281f901be02ea0c2c951008601140238265125224b433584bd09c902ee00181f3275a0c5c05d8307064a459c039800505ae01cc001832522ce07e40c240bb800607cc9d680bb238e4a8205dc29d0186000c00281f3051a08441929167062e0e2c0a28049017e02ec150c53d093e21ca14ec003000a07cc9d692cf02fe037e06f8f9d1ebd0a369d680e1051a3e749678f5f02fd07ce001832505fa459c0398185808a011c13285e512a101ce7f6800580f2000ca958363000a000c03c952b00e611b40a8c09b02060b9c2cd91d300f61de487f4073800601e4081952b00e60b9c0274073800601e4002952b1fee11c2002c00300f2026ca95872f000a015c022804708b6118422b94af1cfe0a64039829d062e3f5c68d8ecd1f12512472d4079882607cc82d8f7f00060114023918f02e601e418b8e7f19f613cc0c24079882607cc82d8f7f000605cc5098151000a0114023838b0ae639fc67d8de71cda116c27980ed1d0601e474441f382a2000c0f983250e5a4eb4150841729ba1b5c2638f97184e05fa16bc2d707f2378c0c68ce287f304b448c42d7800a015c68a8ec91cae491a150c003062e55642b9838a83e701140238e7f02a2104c00193ad023e33ec2aa905d2606061698f8e89099639ea0a8c00302a2) (ReplayFast.packedGroup 6 0xcc101813d11d6086466780fb18aa050c0038c0f005e00fc077937505a201240078cd90d0a0f5466085dd011d00fe6678c8f11d6331c03383e520f1001e02e8ba3000e05f41f685bb283900ce7a4800717a9008e2798453261e009c9cc400b80d20dfc02e8c8f027a23ac00480010432024411f82c904b63d24607831f1932080c0058cc114b2333c0078c5505ee3e6c915851f067d003e5d193ad09f2081a005c06906fe0004004831f1932080c12d8c0f00ba3d2411f8c8f027a02440058c5505ee23ac7cd83dd07ae245466c400b86fe000412d8c0f005e01747a4823f00d2323c09e8ba311d600243c98143063e333c64c83db0406002c83c8cd9033e019a004c001043201a41bf809100ba3edc019823f057a0b2412d825d04aa008c021899f001e063c01f80eb00123d246a2856917ee00bc1078051036e201407a807901fa018466083dd1fb64bb438b82eb27ce333a030cfcf01460e82028c20f005e010c7db8c5b01ea01e40058cc100a2333c1f4947680a30534518400b805e1574975878d001500fe5d1954d13b90026011800f031e0dfc02e803305920af44cf800104aa097412d823f00d23edc04880eb1e9235142b4805118b6080c07a807900c201946678cc1040600bc02183db09ba00fc3c1800880a306dc19085c9061e0d8c634400f86fe017401982c9057a267c011800104ba096c11f80691f6e08640488bbd184603ac0178f49191e0224053878d0fd61e6c3d28c3719e2014471d80611c5e01b4091800f00ca388c1ed88ff077a080c2ed88051bd501b65de910300cb11a4585406187fa0e0a028c043041e289c83e8e29094e38ba011c37f00ba353c000803304b6306c068802f175e097416482bd047e01a47db8091133e03ac4758c6b0112029c3c690750fb61eb40d38023036e3564101806080470dfc048806900ba0004019825d175e0b2415e899f01d6351412d8c1b047e353c0688c6b0112029c3c6879b00ca008c028802d08225152032c0f301fa4b64670405180ba0dfc0348fb71a9e0004019825b1836034411f825d175e0b2415e899f01d631ac04480a720ea1eb40d3878d0fb623ac01780510121008e02e837f00d23edc6a780010066096c60d80d1047e09745d782c9057a267c0758c6b0112029c83a87ad034e1e343ed8d4511d600bc048802326ee014602880618f060f540368339067a0bdc2918ce1029a363a028c20f0406366c1878d588067000410c837f06d201f45d7807f00d20dfc03e80511ab2080c022805d1a9e00cc60d80d1005e3edc63580610efe41e483a80652671023e38b84de80cb106c2bf8d45232a169c6ca406180fa0da4000837f06ee01740308d8726ea366c03283e91b1d01960308d870432129c03291c51f6101861f383df00c2366a032c0ef232a2ebc10c82d100ca361c22a929280a300041bf8369100a4a84175836300ba471c190807d1a9e00cc60d80d1005e01a47db8051041e0ce47bd87dd0afe02a46c0808f11d646542698b811b1d023e070846b133d01466cd80bd0c16014203ec369000201a41bf805d00fa023c1078097100a0c841b18189017a5534028860b1bb502f695086fb036e2fdc8ca8d4522461714187829718d1025e034808f04060dfc02e8c5b06fe01a4047820306d2083c74980010432017407082d12712025a047c07d06d201741bf806900020864048808f1b7630f462f80f5031e35143a38078811f193c0474097978a072c62d408f80fa010c1b4803300ba0dfc0348fb7012203d40478f49012e3dec0c7856900f200bc00892ed199e019c1f4937517ed025e1678369000208641bf836b06ee017417593991f624a840dd83631f66267c6a280791f2234ac00881730b761a94699408f859e0dfcaa68189176a072a03ec369006601741bf80691f6e000410c8bbd00fa01fe07082d10c9e072a03ec05d06fe308c0178bbd000201a41bb8f4900fa01fc10782031c7637ac0db92a1064217ac18791c50f76150a03fc05d06fe308c0178f4900fa38a4647808900860004034809101ea33c403f8e3b012e0f7c0474097805e1dfc83a931b011f172c710407f80ba0dfc7148c23191e02247a4802f000201a41bb85f907ce289c7ed92ed0f1a43c41759339263600449cc841b1c4230f47de407d8086000410c806906fe02441bb805d01de4dd41688e3b041e03d467880111c5e43c41f48fda80cb0f9c1ef8bf700c3172c6bd403380be0dfc019817500ba09d2019c05d1a89001e9ba837c800301a41bf805d000e01fc019806100ca0004611807d02ea38d203fc05d000e0dfc034803300c201940008c2300fe05c402f92a31a8901fe1bb89ba80033794104809105ea0004969403386ee26ec01940398d0a1352019c06900ba0dfc0038de50412024417a803300720dac1b4836300fe092c611805f11d6323c04792ed017a1012047c1391f6e4a8c678407f86c602446f282f513ed001e03480df04120dfc04882f5027a00e41b5805d06d20d8c45883390b221f643cc808f018e018406c80d10196001c4cf807f1a8a15a46358171022601e203fd54d08be365a003c13d04120bd419c87d70f0e0d7c156831f000e090c03f81b311e607a47998fdf1ed1023e034813d04120dfc04882f506721f643da836900ba3dec00080e3063e023c098809725c236d204bc0e706c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3e00f8653001a1adc207801900ba1dbc29f86a3070a0b2c162800124a208bc6998287047a06fc06a838c801b007c02e800d283a003c010849926650086000800d003e0b1416682cf093202fc2e98f7d0692249c25894e9259e51ca007c01f001e3df2006c02f003e0b3c000805d017e003425585650b764a0413f400d8032007c02e941d0a5614fc2af857d18f212a40064019803e0b2c162800100ba1564a3e8653081200643958767211a1b4c05f889f20c60a04050897a803f0084000801f05ce1cbc019803b283a0b2c16282cf00ba2d0c015803f0d461ab434e818302ba0d141e585428057007c0008021007610fc2ba81668043007c01d80210e920174a698022803f00cc01d941d00421d2416582c5059e000402e801f21724dfc01585a7019214fc0088f091c1a16d438a86fb1012468c9d5842680570b1400f937f006600eca0e82cb00ba00ac4e48011236d00ae6c6843e803f000402e80b1006600eca0e82cb059e0174021843f0cea272401f801f03060044356802a808700ec16582c5059e000402e872d00861a8c35693670d3a03240c18541040e25ea021c0330076507401082cb058a000402e80430cfa15d429540338066127c02c4043a2de16d404840338d6e000402e9297007650741678083086210fc3968043006500ee000804e804352cc01d8021058a12b4537915714b900ee01082c52966534c2024033817e04341ab4023887e14fa010c0330076014435b802100ba0b2c21f89c90002507416282cd059e007c0088f0907da30c401187e48057152c34e40219efe014435682cf058a1cb40e586a300020174010863f1a66151c898402182c6059402886ad05961acc35b8385283a000401082c500ba085411e94c10b2200ac06e940d0ba90146a0e800100420b2c02e805100b63dfc09b85a71dfa45bc2c8405b897e1cb400082cb00ba272401f8c67040e1f92028c001017e5074167805d087e10c424f803e803f0b2c02e801e807f017416589c92666004400fd215003d00ee000803300420b2c166805d0ede149c01d805905860f242dd855b0b62155c240846708a21234201864d0f7240fa019c001006600fc027c76f035e148201fc2c500020174a0e852b007e14fc88d843f0e5a013c35b80510b4e280c4a14051808e3632027c05d0a5600fc29f843f283a0b2c1678001017e013c086816706861642027c00100ba14ac01f853f087e507488d82c50b4e013c06492cf1285013ea0e911b0a5641c44cd4043859a01742158449019100fea0e82cf000201743b38559017e15e421f9333093e10c201dc001035d00ce048800100ba1adc3b386ad0ede14fca0e852b087e3b6488d872d01ba03ac4a140318dfe1c1c163402f8a4e1cca011c023078a08042ba80308047040c33a802f007615d427d92970d8e150c7d28022806319d424f88dd1f4a18ec8e784da805f19d4081803b252e1b1c23b8d8d0c66013c011c2e709b500863b3936a803f2e9c0c1400f859a0b3c00085ed0d6602fa006c2c50002017402382cd059e02fc01d81c08017423c95d89c28013016c5044007845e059427183668003001c00488f900be5534000831f043201a41bf809100ba002c0068bbd178a2ed46048c01040600bc22f8ba917f24eb42c0824e801b01741bb837f0002086400480072a9a017c47c82910636002c191809f01c2003437d84411f960c0427f812725ce003c0558c67270d003ea1082211611003602e80090266001a005c02101c216940a48a5925de48a46ee80f701b5001e0008009063e0864034837f01220ddc02e88eb000e002c00685a506361e4c7e5800f02064c1c2298472801f002400082190b4a003c9cc8023004e4bbc239400f8002017412d817e801b01a402e837f001a002418f809111d6001c0058e39001201a402e831f06fe37ac1018091003e36ac007802f85ee52fa00fc00906460c6c034805d00020c7c1bf8deb040638bc475836b06ee00bc71a854502ea007c7a481731c7643c467883e9213d00be02e837f005e38d2007c00f19e100be2bf836300020dfc048837700ba05d41ce8173059602ea006c05d06fe0244034800900020c7c475800700160dac09e80cb031600bc018810f05ee003407684d3040636d47488e9302060d8c18d8323006605a4a5e801f0d520e72019c5490b924c4200fc57d0b9213dc373400d86fe032c6e980690002002418f837f1d16080c7a6809105ee043c018813d04320dac1bb805d238a491c9768f7b067200341ea80930fae116423e80ef0f0e3cd402481e903ca049c33683b50bbe007c551402f800e01a402e837f0122002418f88eb001600cc0178d21001e3d32019c05d06fe02440348009063e23ac003800b040633f40078e90805f001c0c580cb00d201741bf809100120c7c475800b005e339469383630012040c034813d00020dfc1bb91c50066069c58a8d250a8a34ac0b493990462028c22e8fbe80671ebc3d887db25ba4e3c68c85cb1a5100be003818b00d201741bf809100120c7c475800b005e37640b98f52805f0024007c14325ce081a005cbbd178a04f4065818b04062ed46049307180203b45d48173180d001e1b4805d06fe00046478ba3001600cc0348009063e3264101813d11d6086404880070f2616940118c55198e330401882f72421001e02e8c8f1746) (ReplayFast.packedGroup 6 0x447429b40dd88f652bc23840c381ba030c05e800d0716079c0d481d283cf0af41c5827b237d078e115816683a3027c0e8402184560082027c0a3092e015a003c04f000d007e342801e83a70a8400341d1a93e001a006c00d000d073e3428b5a839b421c00341cb8d0a08120e3c257000d06fe1a5800683771a1411041b78d0a079a0d9c68d000d01a63428068835f1a142c741a7935e001a0cfc58d000d063ea10800683173f040034185951e001a0c1cb57000d059e80a800682cb1a1415b41559a02001a0a7d1a7000d0536342937282971a146d141438d0a406a0a0c68513b104fe3428dba827b1a1461e41398d0a142a099c611000d04c634293da824f1284003412397de001a08dd533000d044ea3f8006821b52cc003410ba8ae001a084d479000d03f69da800681f74f3400340f7a6de001a079d381000d03b634292b681cf1a149d840e5a136001a071cf8f000d0386429800681bf41b400340dda0c2001a06dc6850c2d034630980068197183c00340c98d62001a063c677000d031633a8006817b195400340bb8c9e001a055c4a5000d02a624f800681471264003409f8ede001a04bc6bf000d024e35e8006811f1b04003408983e217d2040c08104e228944f68da714210206040829508ce0aec3348e3281032be48168a1880ff052c03f80331d2901fe4a38137009e163c044406380c600341c5856700c600341c581a9011e0c34040828f1fda0b848a78871087a01fa047d40f1642046a040c53b1486468451e407f964e18c40388327074e407a03cc409092e22dc9ab92cf08ee19ec7f893f280c74edc03f806300f21beca458fd705da15f203cc00700f2018c2a980810dfe2bcc4488817017e0ccc70f408996b60e42040c063010101fe03182e1229e01fc281808181ca079a03fc0070cce059c170914f00f2507452685510a06133429d807d8a360d4203cc03513e101ce28d836480db1bb41dd40698cb6074a033c6450711019626083ce80c31cac1f1405f82121062001c00317e9016e201866f2066223c80c85390d9a1b2c19d40518db21b0a01fc1ad00330d04021400780a2006402d935b0a0600fc55c8a33171221f47cc80071fda472c5b6403fa6b6014400c803f0de2017c1b08061145e3da44478fe9232e1de44f7406180be0d8400c935b06de27bc32580071fda32a4534405f807e01442bf805f10fa3d8c5c3874f1ed227043838b7506de298442d8a6880bf00649ad86f1249e465c30c95231fda059450f405b80a224f449c8b01003200fc2bf86f113a2154ca0086ff01e224cc18281a3102e371470f83e70666083c05f835f000221e4012864b257901464e894b506d60b6c031870f007e15fc2958ad700a20166381857f2802207c41b886f2056160c2c293e9023a063c23e81a103220ccc4cd85e71e220cac04d85452559014600c90e30af22b8a01fc05b00b2014401f805f003244445538ae300324d6c8e78a1f046a447c534405b80b2014401f870700be0064281912715c500fe02c803f00be014400c8b390976016a02fc00700b2014401f8ad70e0e12e402f8119283a0064378836900ca220c43e88211ec60182032c019221a2b248bd83b7140e0a948f4406187823da41698da504c9017e01f805f000e2b5a02fc05900a20d84a0e801906e622444478821102e3fa402f858f221a2744a2e910b27d204741d983330ade498c7c088b702121b748458ac880bf50742b7941d285e0164028836106e6223c7f4826f283a156ca0a805f159244fc24b816d252a48f4829405fa21a006202cc90728390146030805f003201645b6941d22ae0142030c05916da006455c8b0126b63fb451981570ac1017e00c803f283a0e8c0e8858f04c2168c8874059800e2c02028c117165d00fe02884bb0032507401f805900b745144e8405980662c02028d41d006650749e78ae280870e5400080be807f53c4a0e403ba2260c5476e402fa82e16ca00cc01908c5007e2a981110241006600c94cf08de00bc226801f084900ce1b182b4803f0d843bc8484803300647f684628033007c242801908de122c1b0815708c6534c35d844c805f534c231402b897a1c0c1988329023a0ccc270920b1a81008616a8268803f1de4231401980c6118a007ce0f195e064c772400d801e00840b9801f0abe00343b7801900020174015857d016100ae015800f004205f4006876f283a1a8c35b801f0ca60b140179367048e1b6c37087290a3a4072017c02b001e00840b9800100ba25ea015c02100024eb49518143116218a404080588043007c007800d0d661a8c329800100ba008417382a7005605fc221900280570084397800d0d46007c329800105ce0a9c31f823b001e0b141678b430d6e05d40ae8257005a0e6ca744021803e003c2af800d0ede507435186b70032194c162800100ba00849bf802b09b618e4213872880570b1400f800f0abe017400082cd003200341c286b70d461dbc010937f0ca60b3c85385d308ea01cc6c1815507d500862af817f259e10d4a3d842712f50046081810b098a0c9c1d39328801f00343b7941d0d6e0e1400c801f0ca60b14167800100ba14fc20780c5001e3f948db801103021c54302816905ce0ec2007c2c5059e007c329800d0d6e103c062801900ba1dbc29f86a3070a0004007840924622e6c21389d31ea1)) (q (ReplayFast.packedGroup 6 0x53c87d401f801a024a003cfed0e5e007c8e78ff70c6218f40039369038200e2003c01f06c600cc00382e70a064d6c0d6806302ba0d5401691cf0c623fdc170913529a6055c008830d07220e2c0d780710b321654032804b03e622fc0e28543048a0abc1e688650101012e0d7810880670574a69836300220c3402581a902de00cc2be8f1880970c3400f804b00ae00340ae836306aa0b9c01691cf0c623fdc170913529a60e2c0268071808e0822026c57d00ca055487d404ba39e18c400f83630e5e012c1c7839101d6242a025c01f06c602fc1a482e1226a05741aa94d3061a2144019857d009900e61b18327042601c200fc103003e0514aac803382d60d8c0d683550356473c0b782e7005a021c31e836305ce0b8489a850326b6004401980b306ae012429a852d03e24a84a9e80d71d8e0ba2019c3cb0c75007e00f836305c24d6c89a80330111007e081836305c24d6c3bc801f05ce473c044863d04761c54043802d016600e424880e905820d5c07f403986c60b9c08191cf047600b49ad801f0ef20224043807f11d1007e00f877906c64d6c044827706c64d6c04491cf0c7a18c47fb8175061a1cbc27d847526ce04dc0b28078803f1de41b1935b0e5e0d548e782e71fee022431e8087003e13ec23a8207259e061a00fc36304ed00468e7823b0c7a3fdc7f6835f05ce0b8401c80110ef20c3403d804b041203dc1a4834729a605742be802d0796019423a801f024d012e046835f05ce473c11d8fed020600b41cd804a811b0d7c3bc803926b63fb404482e70206473c11d839e8113036c53e80888097473c03d804b26f90226006838a80ff1cbc044404b86be0b9c8e7823b1fda040c016807b0c7a3fdc9ad803900220c34397807f29a615f41e5847511d2012c044c207030e10dc09b407ba39e08ec31e86311fee3fb41af82e705c200e40088779061a1cbc9b390ff295e059403d80930112040c0a8802d268e4b9c9a295408113473c3bc803900220d7c1868fed21fe0b9c11d82e101de534c0ae857d005a4564032407f82b613dc2be4063997e4e641c540399fda1de494a835f02ba05bc01c82771ebe066a01cc1a929a60c34008835f00720b9c8e7823b1fda0574016857d11d206ac3bc83cb0c760fcc1c3849d01aa3c541d389b701120844374816f0a0605ac9ad804f051e0ba40318361156a27ec5568447153e436c1f88884807300443bc835f061a00e40e482e71fda473c31e823b29a606ac0ae857d06ae00b41e28087016618ea01cc77906be072400a82e706aa06ac428804d05c23fb418c835702ba556405683c3005900460d6809901461de41af80b100220234a57820926b600cc06d401186be028c058809900221de403f811101ce00e203fc07f06be028c1048779008d01fe9ad85ab013206bc1af80a3016200443bc810326060b8427a850305ce058407f83b100fd04461af812106be52bc0a4937f1f5e0644639409986be001a008c35f05ce0044051877901320e1c058816101de082453e8103062e3fdc2fb40ef86be011a04cc0a30ef20d7c04c8b430362128a04cc1ad024100e604c8392802306b41af801105c25162008c35f017e027c9ad8779071604f409f81af014607c46ef8fed00720044077850303fe16ca07fd2b50715028e01980a280cb1c540328da081470d7c17383551fda057401691cf0c7a3fdc051809f035e140c9ad8599035a1de406d80f701fe0f3423a8109a59e108207fc1ad06be1de4051809f26b60b847f680db01ee0d1c8e7863105ce140c6d086d3026103de1af82e70ef2405c1c540db94fa474c09f838a81470d7c003935b035a1de41af8fed29224dfc02180a101de073a050c11103750276712808e80f303dc04e80a30812071c0848079047205741d6802c80f3157c0504075a306474c63e40698ed241940e5400f8ade104ca1781d1282a156c25a8ac720ee057c36e875b00d206b406d93ad14fa4c0c09582f9238e01ac03d807921fe321c007895f08ca064c0fc807481b706b40348ac70ade156c9de942f02be104c83b82090dba1b9408f832b269a309c2104069958e1b7437286d70ade156ca17841320ee12d40e881ad0002074c1bd836900f2086406d93ad2606061c03580690921036e2b78ac70ab61b7437284b517f60cb421d81f701b6061c9678d0e81b72b1c36e86d70ab60744a17856f0e5a05c407f826300d60f84a5780db1942332c7018be70e2e094210cc441087609e20e9c1ad082641dc2ad856f293a010a02fc05f02de106201ad4b5081600d4483830b04320b1c32182830de2493c86a887d1f324aec0ab806f016e074ca3190f6806b0a0c50482190816087c14182c7006a2b5418586430ce6493c443882500a21c24132421f9f5200d210cc28315c9063e006808e829305248e994af252a4dfc27484f305b60864a958413158e05940c74219829209dc8e9421585be17a2104c209104d00de01b85451d55082645e91b0840b493c44187f70079080ea5a906483ab0dec1bc836903a9080637586ef0a0107fe9f3818683e7111462e81f283f3329417b8c5281973c54065953c83373c64668819b1b2107ce63f8d3e83d31d6404841e79c6a36540c88f1c81cb02ec072405186d64c6416d867f0e1e1cac7ad953903f211ac1e6838506ea047c1948051046e43e20e9c6f115f6) (ReplayFast.packedGroup 6 0x284c0418f43180a313c2c3845908be04e40a180d310763cdc6698f551e520834344841f077221243ff827304821f0206ac0570172017401281ab283a019424180b3000a01a420993531e86313c7a58d9508be053409c813519a60f547aa820d01f102e6a0e80650906015c7a180570166117c0ed80e7230502ce02b8f53017202cc02b941d087e035c06a80db086e44540bc82932226039e18a804281b731e40d481ab00ba05e479388750962445206bc057181202cc07380db1b3a035a073d1590ba605bc0218153257e4b5c60640dba22605fc17f804281af015c0d4805d27363c9a06ac16f18f2010c24a849b06ad02e602b941d0abe01942418f4500aa02e47bf817325ae445498f91368173015ca0e80051e9a02241ec8a4d209a0b1a059c0570166015c71c8f53008605d41498315220d02ce0bd8f52802b06a408a81868017002c00a404f8016013a058c00b036d02be005816480af002c02b40a7801602ba011c00b0045028e00586088143002c415409b80163a6a045c00b1e790226005911a810f002c2c840838016155a03dc00b141901e60058adc80db002c5824069801615f2033c00b15d10186005895080b3002c4a6405180162cfa025c00b0991011e00584928073002c24640358e5a1b5c36e84bf262500be005836902c900ae005853e805354bc8b940278c9218ba005c10d001602443b4802900162adc3ac8579006a00ac55b857b0506002c01380290ed21d642bc803500724eb433f872b005e011c8e9810320ce136c04194bd028223741e98051011219842d34047805e2adc01380290ed21d642bc80352802250a017c00b0052009c55b82830ed21d642bc80350072117ca95941d07f606340174039805600e4a008d6880730644017d4011c1500aea008ee0805300a43b480388053002c04840278016009c0f48027001602443aa857b20ca15e401a82b9035606a439580291d823b84015930f275a474c9898f5f1a1a370406a8c470332393c65592a10b9a0db47ce402b809605bc7794029835a5002013c00b0c360b6a005c36b26320f44595800b004e0a0c48384d6804f0a0c00594b50a020a0c28284e720ca1bd401a867f06d61c3c557841500b221dc40a8d4105ee413a005c035120e52d4013819d0cfe190c014924f110a220c43e8887100e20cc3fb8f990ef6105414186eb120e190c11f8929124a00ac032800b090609f470484290116161c3348067014e0dc43c6860103d500ae339858300da11f41d4806080530a0c568851315f64604441870b04c9009ea5a8283007601a4004802f0a26011c03c802b1ebe00a40138107083a086c2e3407980f600ae141803b00d200242898047023a1c0c59585c7236a402c015881f02ae406495d406985060282023c28320ca011c2d68769035a01a40dd845f290d011e141800906d6021c023828300f200ea023c087050600ec8328215008e10742bc85c6810f419403d899b042a026c141803b0e061cac38780470af2171c833922f1a961ba41998d41104a21da023d403008d01ee141803b035a16b48da80090a261c0c280814704020e041c3805d03421d2403f90650e561c3c03d85c7010e04749d68f9720161b6406a8821101e21c441c886d19ce16243489058810f051c1d3832b064e3f6417192a105ba196425b85d880f710342af935306560c9c37292a11f1605b416e402b85061da4832802f0e560dac05887550eae00ac0c093ad196d00ae03d85ad0abe171c03b86ed13364eb40bf92cf24920a2c14c838b062200ac01dc03b0a0901ee03b8942805f0a0c03d8087007600bc050c9070b59021e141870d010e1d6c2d6408780ca0a0c03d86eb21b62214419857f1ab6197a017c02f110e1dec032848329a100ee4ff835b151100be141806522e601ea00ac08714190016002852b0b5616842ca90dd1d2a005414d802e802b0da400a402f805e343a002d0dd000a010a00ac52b1d2a001486e8015007608242ca890a8077003c003803b20ce026c87f804301420fbc1a940a18d0616542d085ab08e2437c720806508662dec05c403b8a9e165481c40158a5643740029303008616540584005800a005404f852a802b00140a99325272a063a002c15320ca0284181852b219e00149d7858b00ca00540ba80a2802b0284295801520ca00142c5833300760a4a050c341014102b60078ae48143419400380ad0926054c9129395014214c41fa8f57015a054c9129325272a028429883f527e610042bb8667000e434c05b852b066614342ca874b0122224400488170dda2652056c1530a62001c05090d3016e0fd491293950a560ccc28686f1015a3d5c2ca8091001226549008af2815b054c9129395014214c41fa800721a602dc29590650b2202442ca8f568143054c99280150a564e540508595070a0dec058930318da3d045ff869103b102860a9853107ea4e5429593250142000471240a180ca409400a85b7014248548c892ce80e30f9c03840a39e5631442118f448133484c0324093810a135a046d3d5014a4ff2043d11113fd018605b801700c10206816818d138101fe249807b96560194a5a890709ae139c20583090a0901e60d081ec80e3083c0d2406f801a03ca032c00700dd018e5098042809b15c4035404b9b8235a40cb8ee08073080c02b40338a2a099c6c4402d8086))) (q (q (ReplayFast.packedGroup 6 0x102023c00700cd01062b2808700f60464114808c8073001c002808a8017005404c80070002005400582650dd6001c00780130081002e00380010c860054a2f85fb0e0206b46e2850d0bde326c03c847d009900160038001002a06b41b4806d0dd600148ec82bd00420e2c0ef8333220a0992002c001002a001c0368005001600e2020c06721aa01e201cc065000e021c00789bd00cd002e1b48007238e0d3c31481df103a0992002c00700da000400a86f10cb2001c1b483b7010e26b444188210aca06b400786830812125c41e9231081e0eb41d780a5016a0d641ab8039000a01ac0209385008e0c9c194811d0db61bf431f80eb044e08cc1d8812500165174028400b86ae001c04389ad1106205c41088850f8a0da4321800b04a6070c11285f90e36240ca2e82ef1511011e0f78c27009204948dd4041991a507c7f840398aca15c481d8f5109e622da017c007008d00060038047000e0004284401b822e0192000c02f000e199c00a81470002003c14f801b00c9000600a8007005e08040d6814700962bcc4488817112620cc27e84ed0dfe199c2bf805d00020da408c80410bf218042fd8053004a00e41bd861f0d2e11f41fb8e270eba16546f940538bf617fc30085f9028e01741b48119040214045798891102e13f427686ff035a15fc158869114d6096403a835d0fc61e0c02983371329014e27684fd0f06145c029407581220dec12f4041828e06b4025805d06d20464100850115e6224c41987cb09fa13b437f857f0d02130c1998335066e010c02082b100ea53941f293410c1a1f4c1ae8ef880eb191404c40418cce3ffc34c861f0c8a010202ec2010a022bcc44988330f9613f427686ff0cce15fc02e82ad057a046403a8fff0d02130c34c861f0c8a0cd419b804187ca01041424075855a2bcc4488817112620cc27e84ed0dfe199c0d6857f0bf218042fd80390c3e1a5c1fb8e1b1c3a16541c28e170e2e37fa01cc03920d501765798891102e1bfc33381ad0afe0e2c1c883331ee2322c1f48601010a01746f78ea307ee166474f405d8c0206b42bf82b10d2229ac70a85991c35012e1af85bf057a00848ec8b250716077c1328201282500be00380150afe191c017835f06c2024c5798893112220cc2e194e5055a205c30382b3002a15fc0178361000e024c10086ff0e321404645833509fa13b42df835f0c1a1ef40254057aa720992025caf3112620cc422888f0a0208042bf809319160cd432386671f5a141400781f509ce099443385e3036a0792017c6470dfe001c0178015255e224c4488833102e1bb40258fff29ca322c26187d507ca06b42bf84ed09fa046439c83691c31012e0038015010a17ec2fc92af11261f2c425803983be0eaa017c007002a1594032855b0cce006e2848e3309cd005600a80b300ae5074003805d0036190c378802f0cce3dac5268d1315ca15d4163402f8c86493c443877b10fa3e6401780650906423c2c18089014500be2af8aeb0145006e02e8057002a02e400380b10166507401c81a10086006c1998645005d00e601c866700a900e603f804b0abe37a4051401b80ae005405c8007016202cca0e80430666006c241802f80ca157c034850922ba020200dc007005e0ab4023801b0dfe1422017c0570086001c00a80b3283a00bc057835f062601d404a91090abe012c0508869007101d600380b3283a224c44a88330ef6160c06680690142033c349915d0a11017602b8015000e02cca0e815700ea017404180650c8a03049278095013a2252066c57507b1030602b805d02ae5074443809d8ef6161c0d0809c811315d404440b9a38e0d040bc8042812b01fc57985088107015c0128157283a02740d081790b0e471c0418094813b010c05783150202365a04ac837106a3fa47b18afb2212011a041c0b100ae50741af818d017e161c199883701023fa4344868f249e015202ec15700020174197845f18e238a203ac157000e00540598057283a11f4241806500ea0094000805d207245bc50292a30cfa05fc0c684432a2901d6a0e848300ca02c4348868b00ea0ccc1a080818abe015c04080a314ea139a040d41d0102011c39e85088103507457d888310fa205c7b180831ff61c7c040806c81075004004806d22f604b40ee407580ae507402180bf03420d7c02a8afb10fa221c7b1877b22121614a00806c80ab011c92b8508802b001c02b80b300aa01d42ba80150162020c021809509de054c9cd92d71c4a00040f34095a83a4ccc7a59401092a126c1a180088107015402b941d035206ac02e802501063d0c04e848709124e6c7a5809502b2112c0bb94a0812b087410b82231cbe3a3c1cc8eda8107015c02e8025035606a4603807500aa02cc24a845908be4b5c0248f3711d6334c7a581fd019a0f6c0418dd705e6066427b82071e3a34941bc90e51db5020e02e802502da05ac6278d25027603e200ac409016e198422783970f3e11746039067032a18542ce86b9002a4c840eb80c080eb02cc02b800500d208bc03b8f4a80ab02cc02b8083012a01a4209941d00ca120c7a1805508be4d4403a816d05e50256041941d00ca120c05980570aea3d0c07480ed08be052c7948f4b0172460c63e8103012a001c0b440b982ee132c6924083a83a019424186450166015c05c81a10356017401280d509b2) (ReplayFast.packedGroup 6 0x3d8c3a5866f0026104c07e4013800e0462005c0050012002c0114003800200440f18001283a005c00886f1000a0024015855f00ca436c443877b0b0a068c2c1847f01b211f444188210fee02f411f852b001a2bd40628167003e08b400981132a7a00542d38037000647c47444015800200346db8db1008a47c2009c00700120624036945d00f100463788005000e002400890db242e019401d8087005644442af85c68023000400b8007001a507443e88871ec61dec2c1847d00223da408982648023000400b941d110e1dec2c2858301b2220c40b88210fee1bc40038011002614dc9f4912d1f5a51740d383df041e04bc17881288027001c0364011800e002403c4005802e00040088009000a01a400a8387070214ac0068ef51daa3acc6c58c1d041603d40b58d1e80230004004800500d200541c381a90a56003498791d32546005c6e88ef51daa3acc63a8d1e800b00541c38381035200143728018800b0004004801b002a0e040d481a1000e0034a0e80170022474c8a680650b0a20dc41a8fe91ec6443401780131ed2015c0024011802e00541c383810342001ca0e80110abe16140328837106a3fa47b1910d005e004c7b4800505120992008c001002a0e1c1c083270012006c2098407238e005c0d5852b000e0034a0e92e502da058c00e846b21fe3bcc00881ef007609b41ea8ed318923ac46be8033020900760008015070e0e0419391c7002e0024295800d00420d64171802525420b7400e4025800200541c38381064e06ac0d4800d03c6038415492f3019629dc4024021800200541c38381064e005c004852b001a0cac3898021003a02f400882a90d29008611f887105b9005e0038016803b00541c080090a56507491d8cc8803700540d48381070e1c4402f8019806a4d3a00bc00900ed004600080bd001a00841158fc70185002e00b80148013000400c8f7f02be058c2ba8a130826463ca5580c500361cb400a941d00220d7c1bd836901ba0f2c98f800b06b202ec31f81bd0b3a06e47d985d5254e17e40648ed9010e2cc4004401180021c5400c8f7f02be03148c791710aea284c20994ab00361cb4006941d07160d241a380bb002218fc29a804924d602ac4748e6f003a3b642ce80a68037468c00cc0250032006c37f800709ce1bac1828817005a00a450080010dfe5074078909708fa17e4062806e805b001c496892b09ce1bfca0e893301e2425c0388e1e804b006c00c80252342001ca0e80730a0100a600c801b0dfe001c1ad911f0a5e04643358f2e804b006ca0e8019000e009408c866f00f9009600d941d000e006481882650cd601f200dc0470002006401786eb000e0034a0e805900c2455c871851b250e20dc437858308fa044c13287010c450066003801900da001c57280070a12449c00d8705000a0d3c1324019800e14240038ae500da00640049157003601948bd80048033001c00c81fb000a223c8188ee2802f013c00b401ba1c6223c4e040178002003408d80b703063e5400b4019938207ec44740158002003400a941d018a037c0328649003206840d481ab000e006c016802500522822016c001034203ec23e858710fe493a00dc0010036006400381ab0352068400a800d01be0194324941d018a04640168005170e016c43c889515ca1dec50980770b0900b6000806d0052009623e819e8037000400c823f018a006c048800108fa006400381a1001a037c0328015283a0d340148008803700040d581a9033d00660008015001a037c0328649283a03141c8804306be006400d80a9036642d41a08007001221e4043401b8002010c00d80ab06ad006e000800d018a062a00cc001001a00b200ac007005e507400a801906be02fc2b185088033005400c802f0e9a142440d86ed012200bca0e84bb0a361cf426882f70a01005600a84e6803300040068015005e507428180190036053c8e3834d02d605dc2df803909d61544376851b0cde00940488f711ba61e2c6254039805e140ca0e80730a11006e13680010342140c017941d069a04cc2b58054802b0004006941d018a005442d8a130aea018c1c8831503aa023c04b847918f10056209801529a61404000800d1162471c1a082d9261e010c1a68407037e10b200ac001283a003417594d3002a004c44888170a12080405d81cd0022038c2fc835720b2018c28240158002534c00682eb005e0d7c09680c70316000405480ab06ae02fa009c02f1ed21d3c5c391df099e1c1c2cf4011800202ec06280a901a2007a007c09f01c9002e0f08f7e800b0d840074001802a00040028011000e002c8bd80650d8a02b40028a4d0001002e0098001002a0014008800b15e6224440b88931066190c003826f035a02141b485c32052322a005c0130022001c00286670002190c00d8009135a221443e88331ec62bb400582c706be07d4771401b803601941db80148037001c0028001002a1b1405640138de20002008c0010de2000400288cd0002003c462800a801f004408c400ba2120016003806d000a000400a800b273e00fc0d7801b000e0464334808b05b21bac8869009110617ec3fb881704ca0afc0098078801700043758005000e00540058087135a2214419803900ca003c02390d500f604641d280788073000437580070016021c4d688850f8a001400a86590072)) (q (ReplayFast.packedGroup 3 0xc1a08005071600248e393ad002e14ac01581730cba391c0348541237a0c8437e855f00ca0d7c08782eb283a1d3c5988891111e225468287f7102e3fa43bd8af5007a413c38e90db0b0616141ef85290349000e00380030a02000400580110006002401780310e4a005c0038505023212e4337874b1122069c13285bd2295002e001800a8023004437686f505d1004600180070a0200040058009005e00c43928017000e141425c80110d9e452c4488f6902160992008c001001200bc0188017283a12e41e0883510da02ec0c2400b800e1422001c001000a002437880110056002c396855f0006019401890db10fa) (q (ReplayFast.packedGroup 2 0xc8e393ad002e0014295802b02e6197472380690a8246f437e800d06820e2c1af817d021e4e7ca0e874f22a20bec4488525104221344d9400b8002000c00491c7275a005c002852b005605cc32e8e4700d215048de86fd0abe0194087939f0df6002c017809b040a009c1d485f90245002e00086ed001a) (ReplayFast.packedGroup 0 0x40068001001e001c005806d0002002400582c70972)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31782 : (runProg 6 (evenMask 217) (s31782,get4 s31782 0) p31782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h42 h46 h47 h64 h78 h91 h94 h96 h103 h106 h114 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s31782 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z976 4),(R Z5107 u29 29),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,(R Z6688 u64 64),Z1871,Z1871⟩,⟨Z2684,Z7438,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z171 68),Z3875,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,(R Z5310 u124 124),Z1151,Z1151⟩,⟨Z2042,Z6937,Z2042,Z2042⟩,⟨(R u117 Z2847 117),(R Z7619 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4284,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R Z5583 u29 29),Z1322,Z1322⟩,⟨Z2236,(R Z7108 u94 94),Z2236,Z2236⟩,⟨(R u57 Z3001 57),(R Z7773 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4608,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1642 96),(R Z5851 u124 124),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2472,(R Z7277 u64 64),Z2472,Z2472⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R Z5169 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1936,(R Z6790 u47 47),Z1936,Z1936⟩,⟨(R u53 Z2726 53),(R Z7467 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4134 u29 29),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,(R Z5387 u124 124),Z1176,Z1176⟩,⟨(R u103 Z2064 103),(R Z6979 u47 47),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2893,(R Z7656 u46 46),Z2893,Z2893⟩⟩,⟨⟨(R u15 Z506 15),(R Z4375 u29 29),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1385 91),Z5689,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u42 Z2258 42),(R Z7166 u64 64),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3078 u64 64),(R Z7796 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z758,Z4648,Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z6092 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2492,Z7300,Z2492,Z2492⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3784,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1079,Z5206,Z1079,Z1079⟩,⟨Z1966,(R Z6852 u46 46),Z1966,Z1966⟩,⟨Z2753,(R Z7502 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R Z304 u39 39),Z4184,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u96 Z1213 96),(R Z5523 u29 29),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2123 121),(R Z7021 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2910,(R Z7692 u94 94),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4410 u29 29) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5798,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2322,Z7193,Z2322,Z2322⟩,⟨(R Z3206 u94 94),(R (R Z7837 u46 46) u47 47),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z859 u113 113),(R Z4697 u124 124),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1791 u39 39),(R Z6409 u94 94),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7357 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3831,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1121,Z5281,Z1121,Z1121⟩,⟨(R u103 Z2013 103),Z6910,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2789 117),(R (R Z7565 u47 47) u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4233,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5561 u29 29),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2212 u47 47),(R Z7052 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2940 121),(R Z7736 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4496,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u15 Z1573 15),Z5828,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u78 Z2384 78),(R Z7237 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3263⟩,⟨⟨Z924,(R Z4727 u124 124),Z924,Z924⟩,⟨(R u4 Z1833 4),(R Z6549 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,Z7402,Z2634,Z2634⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3679,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R (R Z5112 u29 29) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z6708 u47 47) u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R Z2692 u50 50),(R Z7444 u94 94),(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u1 Z176 1),Z3879,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1157,(R Z5331 u29 29),Z1157,Z1157⟩,⟨Z2050,(R Z6942 u46 46),Z2050,Z2050⟩,⟨Z2866,(R Z7624 u47 47),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z430 65),Z4294,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u94 94),Z5672,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2240,(R Z7127 u64 64),Z2240,Z2240⟩,⟨(R u57 Z3013 57),(R Z7783 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4615,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1652 96),Z5865,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7283 u46 46),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R Z5175 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1948 u46 46),(R Z6805 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2736 53),(R Z7478 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4154,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1180,(R Z5394 u124 124),Z1180,Z1180⟩,⟨Z2068,(R Z6992 u94 94),Z2068,Z2068⟩,⟨Z2898,(R Z7672 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u91 Z535 91),(R Z4387 u29 29),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1389 91),Z5701,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2275,(R Z7172 u64 64),Z2275,Z2275⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7814 u46 46) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4660,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1712,(R Z6168 u64 64),Z1712,Z1712⟩,⟨Z2496,(R Z7304 u47 47),Z2496,Z2496⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3799,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R Z5227 u29 29),Z1090,Z1090⟩,⟨Z1971,(R Z6874 u46 46),Z1971,Z1971⟩,⟨(R u53 Z2761 53),(R Z7518 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4190,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1222 96),(R Z5528 u29 29),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2131 u106 106),(R Z7027 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2920 57),(R Z7702 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4415 u29 29),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5807,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2334,(R Z7198 u46 46),Z2334,Z2334⟩,⟨Z3211,(R Z7844 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R Z887 u50 50),Z4702,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1799,Z6461,Z1799,Z1799⟩,⟨(R u114 Z2601 114),(R Z7367 u47 47),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3837,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1126 u94 94),Z5288,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2020 103),(R Z6914 u47 47),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2810 53),Z7576,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4242 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),(R Z5565 u29 29),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z7071,Z2219,Z2219⟩,⟨Z2946,(R (R Z7747 u64 64) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z651 u79 79),Z4500,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5832 u124 124),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u78 Z2394 78),(R Z7252 u94 94),(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u96 Z3300 96)⟩,⟨⟨(R Z941 u27 27),Z5057,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1838 4),(R Z6561 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2646,Z7421,Z2646,Z2646⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5130,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6734,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2699,(R Z7451 u94 94),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z186 1),Z3883,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1163,(R Z5336 u29 29),Z1163,Z1163⟩,⟨(R Z2054 u39 39),(R Z6949 u94 94),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2878,(R (R Z7631 u47 47) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u42 Z450 42),(R Z4304 u124 124),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u91 Z1370 91),(R Z5677 u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u42 Z2245 42),(R (R Z7136 u64 64) u94 94),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z3039 121),(R Z7787 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4629,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5870 u124 124),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2484,(R (R Z7287 u46 46) u47 47),Z2484,Z2484⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5187 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1955,Z6824,Z1955,Z1955⟩,⟨(R u117 Z2741 117),(R (R Z7483 u46 46) u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4164,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1192,Z5401,Z1192,Z1192⟩,⟨Z2073,(R (R Z7000 u64 64) u94 94),Z2073,Z2073⟩,⟨Z2902,(R Z7678 u46 46),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z551 4),(R Z4401 u29 29),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1393 91),(R Z5705 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7182,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3158,(R Z7823 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u96 Z804 96),Z4666,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1760 u106 106),(R Z6253 u94 94),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2500,Z7327,Z2500,Z2500⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3806,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1100,(R (R Z5232 u29 29) u124 124),Z1100,Z1100⟩,⟨Z1975,(R (R Z6882 u47 47) u64 64),Z1975,Z1975⟩,⟨(R u117 Z2781 117),(R (R Z7527 u46 46) u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4200 u29 29),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1231,(R Z5551 u29 29),Z1231,Z1231⟩,⟨(R (R u42 Z2159 42) u46 46),(R (R Z7031 u46 46) u47 47),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u57 Z2929 57),(R Z7722 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4419 u29 29),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1495 u94 94),Z5812,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2345,Z7206,Z2345,Z2345⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7849 u46 46) u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z895,(R Z4710 u124 124),Z895,Z895⟩,⟨(R u103 Z1808 103),(R Z6492 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z7389 u47 47),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3860,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1131,Z5294,Z1131,Z1131⟩,⟨(R u103 Z2024 103),Z6925,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2833 117),(R Z7587 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z384,Z4248,Z384,Z384⟩,⟨Z1291,(R Z5570 u29 29),Z1291,Z1291⟩,⟨Z2223,(R Z7081 u64 64),Z2223,Z2223⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7758 u64 64) u94 94),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4508,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u91 Z1592 91),(R Z5836 u124 124),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u103 Z2432 103),Z7260,(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u91 Z952 91),(R Z5070 u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1854 68),(R Z6592 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2660 u113 113),Z7428,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),Z5137,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),(R Z6761 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2721 53),(R Z7457 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3938,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1167,Z5354,Z1167,Z1167⟩,⟨(R u103 Z2059 103),(R Z6970 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2884 u64 64),(R Z7642 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4311,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1377 91),Z5683,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u42 Z2253 42),(R Z7151 u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z3073 u64 64),(R (R Z7791 u46 46) u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4640 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u1 Z1663 1),(R Z5989 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,(R (R Z7291 u47 47) u64 64),Z2488,Z2488⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3760,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),Z5192,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1962,(R Z6838 u64 64),Z1962,Z1962⟩,⟨(R u117 Z2749 117),(R (R Z7487 u47 47) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z277,Z4175,Z277,Z277⟩,⟨(R Z1207 u32 32),Z5414,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7006 u47 47),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2906,(R (R Z7684 u46 46) u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z560 4),(R Z4405 u29 29),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5792,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7187 u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7831 u47 47) u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4672,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u39 39),(R Z6336 u46 46),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2505,(R Z7342 u64 64),Z2505,Z2505⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3827,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1108,Z5251,Z1108,Z1108⟩,⟨(R u103 Z2008 103),Z6902,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7538 u64 64),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4222,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5556 u29 29) u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2189,(R Z7036 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2934 121),(R (R Z7727 u46 46) u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z612 15),Z4484,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1499,Z5819,Z1499,Z1499⟩,⟨Z2377,(R Z7226 u64 64),Z2377,Z2377⟩,Z3247⟩,⟨⟨(R u114 Z905 114),Z4718,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u4 Z1825 4),(R Z6533 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R (R Z7396 u47 47) u64 64),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3866,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1137,Z5303,Z1137,Z1137⟩,⟨(R u103 Z2028 103),(R Z6929 u47 47),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2843 117),(R Z7604 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4266,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R Z5579 u29 29),Z1302,Z1302⟩,⟨Z2230,(R Z7094 u64 64),Z2230,Z2230⟩,⟨(R u121 Z2979 121),(R (R (R Z7763 u46 46) u47 47) u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4596,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1638 96),(R Z5847 u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u103 Z2441 103),(R Z7269 u47 47),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3331⟩,⟨⟨(R u91 Z961 91),(R Z5085 u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1862 68),(R Z6672 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2666,Z7432,Z2666,Z2666⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R Z5108 u29 29),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),(R (R Z6692 u46 46) u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2689 u50 50),(R Z7441 u47 47),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u68 Z172 68),Z3876,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1152,(R Z5311 u124 124),Z1152,Z1152⟩,⟨Z2044,Z6939,Z2044,Z2044⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7620 u47 47),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4286,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,(R (R Z5584 u29 29) u124 124),Z1328,Z1328⟩,⟨Z2237,(R Z7117 u64 64),Z2237,Z2237⟩,⟨(R u57 Z3002 57),(R Z7775 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4609 u124 124),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1649 96),Z5852,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7279 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),Z5170,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,(R Z6792 u64 64),Z1937,Z1937⟩,⟨(R u53 Z2728 53),(R Z7473 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4135 u29 29),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,Z5389,Z1177,Z1177⟩,⟨(R u103 Z2065 103),(R Z6981 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2894,(R Z7657 u47 47),Z2894,Z2894⟩⟩,⟨⟨(R Z517 u27 27),(R Z4376 u29 29),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1386 91),(R Z5690 u124 124),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2259,(R (R Z7167 u46 46) u47 47),Z2259,Z2259⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7802 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z765 15),Z4653,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u65 Z1700 65),(R Z6100 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z7301,Z2493,Z2493⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3787,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1081,Z5207,Z1081,Z1081⟩,⟨Z1968,(R Z6853 u47 47),Z1968,Z1968⟩,⟨(R u53 Z2755 53),Z7507,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u103 Z317 103),Z4186,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u96 Z1216 96),(R Z5524 u29 29),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2125 121),(R Z7023 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,(R (R Z7693 u46 46) u94 94),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4412 u29 29) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1422 91),(R Z5799 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2323,Z7195,Z2323,Z2323⟩,⟨(R Z3207 u94 94),(R (R Z7839 u46 46) u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z864,(R Z4698 u124 124),Z864,Z864⟩,⟨Z1793,(R Z6440 u47 47),Z1793,Z1793⟩,⟨(R u114 Z2598 114),(R (R Z7361 u64 64) u94 94),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3832,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1123 u94 94),(R Z5282 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2014 103),Z6911,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2806,Z7567,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z367 68),Z4236,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5562 u29 29),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2214 u47 47),(R Z7065 u47 47),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2941 121),(R (R Z7737 u46 46) u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4497,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5829 u124 124),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2388,(R Z7245 u47 47),Z2388,Z2388⟩,Z3293⟩,⟨⟨Z930,(R Z4728 u124 124),Z930,Z930⟩,⟨(R u4 Z1834 4),(R (R Z6553 u46 46) u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,(R Z7408 u47 47),Z2635,Z2635⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z5113 u29 29),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),Z6717,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u114 Z2693 114),(R Z7448 u94 94),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u1 Z180 1),Z3880,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1158,(R Z5332 u29 29),Z1158,Z1158⟩,⟨(R Z2051 u39 39),(R Z6943 u47 47),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2869,(R Z7626 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z431 65),Z4298,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1337 u94 94),Z5673,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2241,(R Z7128 u94 94),Z2241,Z2241⟩,⟨(R u121 Z3036 121),(R Z7784 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4616,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5866 u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2481,(R Z7284 u47 47),Z2481,Z2481⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z5176,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1949 u46 46),(R Z6815 u47 47),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2737 117),(R Z7479 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z251,Z4158,Z251,Z251⟩,⟨Z1181,Z5395,Z1181,Z1181⟩,⟨Z2070,(R Z6996 u94 94),Z2070,Z2070⟩,⟨Z2899,(R Z7674 u46 46),Z2899,Z2899⟩⟩,⟨⟨(R Z541 u79 79),(R Z4389 u29 29),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1390 91),(R Z5702 u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2289 u106 106) u124 124),Z7173,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7816 u47 47) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4662 u124 124),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1735 u50 50),(R Z6193 u94 94),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2497,(R Z7306 u64 64),Z2497,Z2497⟩,Z3465⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3800,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,(R Z5228 u29 29),Z1093,Z1093⟩,⟨Z1972,(R Z6877 u64 64),Z1972,Z1972⟩,⟨(R u53 Z2762 53),(R Z7521 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4197 u29 29),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1223 96),(R (R Z5529 u29 29) u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u42 Z2151 42),(R Z7028 u47 47),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2921 57),(R Z7704 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4416 u29 29),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1431 96),(R Z5808 u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2336,(R Z7199 u47 47),Z2336,Z2336⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7845 u46 46) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z888 u50 50),Z4704,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u103 Z1802 103),(R Z6484 u47 47),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u114 Z2602 114),(R Z7369 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3854,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1127 u94 94),(R Z5289 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2021 103),(R Z6916 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2817 53),(R Z7577 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4243 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1288,(R Z5567 u29 29),Z1288,Z1288⟩,⟨Z2220,(R Z7072 u94 94),Z2220,Z2220⟩,⟨(R u57 Z2947 57),(R (R Z7753 u64 64) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4502 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5833,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R Z2395 u106 106),(R (R Z7254 u47 47) u94 94),(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u96 Z3305 96)⟩,⟨⟨(R Z942 u27 27),(R Z5059 u29 29),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1848 68),(R (R Z6565 u64 64) u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2649,(R Z7422 u64 64),Z2649,Z2649⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5131,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6736,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u114 Z2704 114),(R (R Z7452 u64 64) u94 94),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3884,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1164,(R (R Z5337 u29 29) u124 124),Z1164,Z1164⟩,⟨(R Z2055 u39 39),Z6950,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2880 u64 64),(R Z7632 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4306,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1372 91),Z5678,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2248,Z7140,Z2248,Z2248⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7788 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4632,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1657 96),Z5871,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2485,(R Z7288 u46 46),Z2485,Z2485⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3756,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),Z5189,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,(R Z6826 u47 47),Z1957,Z1957⟩,⟨(R u117 Z2743 117),(R Z7484 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4169,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1198,(R Z5409 u124 124),Z1198,Z1198⟩,⟨Z2076,Z7003,Z2076,Z2076⟩,⟨Z2903,(R Z7679 u47 47),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z554 4),(R Z4402 u29 29),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,(R Z5706 u124 124),Z1394,Z1394⟩,⟨(R Z2293 u124 124),Z7183,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7825,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4667,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z6284 u47 47),Z1765,Z1765⟩,⟨Z2502,(R Z7329 u47 47),Z2502,Z2502⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3808,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1101,(R Z5233 u29 29),Z1101,Z1101⟩,⟨Z1976,(R Z6898 u47 47),Z1976,Z1976⟩,⟨(R u117 Z2782 117),(R (R Z7530 u64 64) u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4206,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,(R Z5552 u29 29),Z1235,Z1235⟩,⟨(R u42 Z2160 42),(R (R Z7033 u46 46) u64 64),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2930 121),(R Z7723 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4420 u29 29),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1496 u94 94),(R Z5814 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2346,(R Z7212 u47 47),Z2346,Z2346⟩,⟨(R Z3237 u47 47),(R (R (R Z7850 u46 46) u47 47) u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u114 Z897 114),(R Z4712 u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1815,(R Z6493 u94 94),Z1815,Z1815⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7391 u64 64),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3861,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1132,(R Z5295 u124 124),Z1132,Z1132⟩,⟨(R u103 Z2025 103),Z6926,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2834 117),(R (R Z7594 u47 47) u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z387,Z4250,Z387,Z387⟩,⟨Z1293,(R Z5571 u29 29),Z1293,Z1293⟩,⟨Z2224,Z7083,Z2224,Z2224⟩,⟨(R u57 Z2953 57),(R (R Z7759 u46 46) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4510,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1594,Z5837,Z1594,Z1594⟩,⟨(R u103 Z2435 103),(R Z7261 u46 46),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3317⟩,⟨⟨(R u91 Z954 91),Z5071,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1857 68),(R Z6597 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2661 u113 113),Z7429,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R Z5162 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,(R Z6763 u64 64),Z1924,Z1924⟩,⟨(R u53 Z2722 53),(R Z7458 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3954,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1169,Z5356,Z1169,Z1169⟩,⟨(R u103 Z2060 103),Z6973,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2885 u64 64),(R Z7647 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4312,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1379 91),(R Z5684 u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u42 Z2254 42),(R Z7155 u47 47),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3074 u64 64),(R Z7792 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4642,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1689 65),(R Z6020 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,(R Z7292 u64 64),Z2489,Z2489⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3761,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5194 u29 29),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,(R Z6839 u94 94),Z1963,Z1963⟩,⟨(R u117 Z2750 117),(R Z7488 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z281,Z4176,Z281,Z281⟩,⟨(R Z1208 u32 32),(R Z5415 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7008 u64 64),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2907,(R (R Z7686 u47 47) u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z561 4),(R Z4406 u29 29),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1418 u27 27),(R Z5793 u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2318 u46 46) u47 47),Z7190,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7832 u64 64),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4693,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u39 39),(R Z6340 u47 47),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2506,(R Z7350 u47 47),Z2506,Z2506⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3828,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1114,(R Z5255 u124 124),Z1114,Z1114⟩,⟨(R u103 Z2010 103),Z6905,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7549 u47 47),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4224,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),(R Z5557 u29 29),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2191,Z7038,Z2191,Z2191⟩,⟨(R u121 Z2935 121),(R (R Z7729 u46 46) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4488,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1518,(R Z5820 u124 124),Z1518,Z1518⟩,⟨(R u78 Z2378 78),Z7229,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3258⟩,⟨⟨(R u114 Z908 114),Z4720,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1827 4),(R Z6537 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,(R Z7397 u64 64),Z2613,Z2613⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3868,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1141,Z5305,Z1141,Z1141⟩,⟨(R u103 Z2029 103),(R Z6931 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7609 u47 47),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4268,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1305,(R Z5580 u29 29),Z1305,Z1305⟩,⟨Z2233,(R Z7104 u47 47),Z2233,Z2233⟩,⟨(R u121 (R u114 Z2981 114) 121),(R (R (R Z7765 u46 46) u64 64) u94 94),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4602,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1639 96),Z5848,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u103 Z2444 103),(R Z7271 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3337⟩,⟨⟨Z966,Z5087,Z966,Z966⟩,⟨(R u68 Z1863 68),(R Z6676 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2671,(R Z7433 u64 64),Z2671,Z2671⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3674,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R Z5110 u29 29),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1888 53),(R (R Z6697 u46 46) u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2690 u50 50),Z7442,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u68 Z173 68),Z3877,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1153,Z5312,Z1153,Z1153⟩,⟨Z2046,Z6940,Z2046,Z2046⟩,⟨Z2859,Z7621,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),Z4288,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1330,(R (R Z5585 u29 29) u124 124),Z1330,Z1330⟩,⟨Z2238,Z7119,Z2238,Z2238⟩,⟨(R u57 Z3010 57),(R Z7779 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4612 u124 124),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1650 96),(R Z5863 u124 124),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7280 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,Z5171,Z1018,Z1018⟩,⟨(R Z1945 u46 46),Z6794,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2731 53),(R Z7475 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z228,Z4142,Z228,Z228⟩,⟨Z1178,Z5390,Z1178,Z1178⟩,⟨(R u103 Z2066 103),(R Z6989 u47 47),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2895,(R Z7659 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u91 Z522 91),(R Z4385 u29 29),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1387 91),Z5692,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2267,(R (R Z7169 u46 46) u64 64),Z2267,Z2267⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7808 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z767 15),Z4656,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u65 Z1703 65),(R Z6129 u94 94),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2494,Z7302,Z2494,Z2494⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3789,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,(R Z5223 u29 29),Z1087,Z1087⟩,⟨Z1969,(R Z6855 u64 64),Z1969,Z1969⟩,⟨(R u53 Z2756 53),(R Z7511 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4187,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1217 96),(R Z5525 u29 29),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2126 121),Z7025,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2914 57),(R (R Z7696 u64 64) u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4413 u29 29),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1423 91),Z5800,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2325,Z7196,Z2325,Z2325⟩,⟨(R Z3208 u94 94),(R (R Z7841 u47 47) u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z875,(R Z4700 u124 124),Z875,Z875⟩,⟨(R u103 Z1796 103),(R Z6448 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u114 Z2599 114),Z7365,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3833,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1124 u94 94),Z5285,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2016 103),Z6912,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2807 53),Z7573,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4238,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5563 u29 29) u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2215 u47 47),(R Z7067 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2944 121),(R (R Z7738 u47 47) u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4498,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1581 96),Z5830,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u78 Z2389 78),(R Z7247 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R u96 Z3294 96)⟩,⟨⟨(R Z938 u27 27),Z4730,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1836 4),(R (R Z6557 u47 47) u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,(R Z7410 u64 64),Z2639,Z2639⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R Z5114 u29 29),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),(R Z6721 u94 94),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u114 Z2695 114),(R (R Z7449 u46 46) u94 94),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u1 Z181 1),Z3881,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1161,(R Z5333 u29 29),Z1161,Z1161⟩,⟨(R Z2052 u39 39),Z6944,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2871,(R (R Z7627 u46 46) u47 47),Z2871,Z2871⟩⟩,⟨⟨Z436,(R Z4302 u124 124),Z436,Z436⟩,⟨(R Z1339 u94 94),Z5675,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,(R Z7132 u94 94),Z2242,Z2242⟩,⟨(R u121 Z3037 121),Z7785,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4620,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5868,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2482,Z7285,Z2482,Z2482⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),Z5177,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1950 u46 46),(R Z6817 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2739 117),(R Z7480 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4160,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1182,Z5396,Z1182,Z1182⟩,⟨Z2071,(R (R Z6997 u46 46) u94 94),Z2071,Z2071⟩,⟨Z2900,(R Z7675 u47 47),Z2900,Z2900⟩⟩,⟨⟨Z546,(R Z4391 u29 29),Z546,Z546⟩,⟨(R u91 Z1391 91),Z5703,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2290 u106 106),Z7179,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7817 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4664 u124 124),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u114 Z1744 114),(R Z6224 u47 47),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2498,(R Z7317 u47 47),Z2498,Z2498⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3801,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R Z5230 u29 29),Z1098,Z1098⟩,⟨Z1973,(R (R Z6878 u46 46) u47 47),Z1973,Z1973⟩,⟨(R u53 Z2763 53),(R Z7522 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4198 u29 29),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1226 96),(R Z5530 u29 29),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u42 Z2157 42) u46 46),Z7029,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 Z2926 57),(R Z7715 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4417 u29 29),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1432 96),Z5809,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2342,Z7200,Z2342,Z2342⟩,⟨(R Z3233 u64 64),(R (R Z7847 u47 47) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z890 u50 50),Z4706,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u103 Z1803 103),(R Z6489 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u114 Z2604 114),(R Z7387 u64 64),(R u114 Z2604 114),(R u114 Z2604 114)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3858,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1128 u94 94),Z5290,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2022 103),Z6917,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2819 53),(R Z7585 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4244 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1289,(R Z5568 u29 29),Z1289,Z1289⟩,⟨Z2221,(R Z7078 u46 46),Z2221,Z2221⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z7755 u46 46) u94 94),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4504 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1588 96),Z5834,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2428,(R (R Z7256 u64 64) u94 94),Z2428,Z2428⟩,(R u96 Z3306 96)⟩,⟨⟨(R u91 Z945 91),Z5065,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1851 68),(R (R Z6568 u64 64) u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2658,Z7423,Z2658,Z2658⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z5134,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6737,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u114 Z2705 114),Z7455,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3885,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1165,(R Z5338 u29 29),Z1165,Z1165⟩,⟨(R u103 Z2057 103),(R Z6958 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2881 u64 64),(R Z7633 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z467 78),Z4308,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u91 Z1373 91),Z5679,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2249,(R Z7142 u47 47),Z2249,Z2249⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7789,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4634,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z5872 u124 124),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2486,(R (R Z7289 u46 46) u64 64),Z2486,Z2486⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3758,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5190 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1959,(R Z6828 u64 64),Z1959,Z1959⟩,⟨(R u117 Z2744 117),(R (R Z7485 u46 46) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4171,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1203 u32 32),Z5411,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2082,Z7004,Z2082,Z2082⟩,⟨Z2904,(R Z7681 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z555 4),(R Z4403 u29 29),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1409,Z5707,Z1409,Z1409⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7184 u46 46),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3180 u64 64),(R Z7826 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),Z4668,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1773,(R Z6292 u64 64),Z1773,Z1773⟩,⟨Z2503,(R Z7331 u64 64),Z2503,Z2503⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3823,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1103,(R Z5234 u29 29),Z1103,Z1103⟩,⟨(R u103 Z2005 103),(R Z6900 u64 64),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2783 117),Z7534,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4218,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),(R Z5554 u29 29),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z7034 u47 47),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u121 Z2931 121),(R Z7724 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z595,Z4478,Z595,Z595⟩,⟨(R Z1497 u94 94),(R Z5815 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2347,(R Z7214 u64 64),Z2347,Z2347⟩,⟨Z3243,(R (R Z7851 u46 46) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u114 Z899 114),Z4714,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1818,(R Z6524 u47 47),Z1818,Z1818⟩,⟨(R u114 (R Z2609 u113 113) 114),(R (R Z7392 u46 46) u47 47),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3551⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3862,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1134,Z5296,Z1134,Z1134⟩,⟨(R u103 Z2026 103),Z6927,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7596 u64 64) u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4252,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,(R Z5577 u29 29),Z1299,Z1299⟩,⟨Z2225,Z7086,Z2225,Z2225⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z7760 u47 47) u94 94),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4512,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u91 Z1597 91),Z5843,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u103 Z2438 103),(R Z7262 u47 47),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3319⟩,⟨⟨Z956,Z5072,Z956,Z956⟩,⟨(R u68 Z1859 68),(R Z6660 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2663 u113 113),(R Z7430 u46 46),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),Z5165,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,Z6774,Z1928,Z1928⟩,⟨(R u53 Z2724 53),(R Z7460 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3970,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,(R Z5360 u124 124),Z1172,Z1172⟩,⟨(R u103 Z2061 103),Z6976,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2891,(R (R Z7651 u64 64) u94 94),Z2891,Z2891⟩⟩,⟨⟨Z493,(R Z4373 u29 29),Z493,Z493⟩,⟨(R u91 Z1381 91),Z5685,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u42 Z2255 42),(R Z7162 u64 64),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3075 u64 64),(R (R Z7793 u46 46) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4644,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u65 Z1692 65),(R Z6028 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,(R Z7297 u94 94),Z2490,Z2490⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1070,Z5200,Z1070,Z1070⟩,⟨Z1964,(R Z6843 u94 94),Z1964,Z1964⟩,⟨(R u117 Z2751 117),(R Z7500 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4178 u124 124),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1210 96),(R Z5416 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2095 57),(R Z7015 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2908,(R Z7687 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z563 4),(R Z4407 u29 29),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5794,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2319 u46 46) u47 47),Z7191,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3196,(R Z7833 u46 46),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z849 65),Z4694,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R Z6348 u64 64),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7352 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3829,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1115,Z5257,Z1115,Z1115⟩,⟨(R u103 Z2011 103),(R Z6907 u94 94),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2787 117),(R Z7560 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4226,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),(R Z5558 u29 29),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z7042,Z2198,Z2198⟩,⟨(R u121 Z2937 121),(R (R Z7731 u47 47) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4493,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1524 u14 14) u29 29) u32 32),Z5821,(R (R (R Z1524 u14 14) u29 29) u32 32),(R (R (R Z1524 u14 14) u29 29) u32 32)⟩,⟨Z2382,(R Z7234 u46 46),Z2382,Z2382⟩,Z3259⟩,⟨⟨Z911,(R Z4722 u124 124),Z911,Z911⟩,⟨(R u4 Z1828 4),(R Z6541 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,Z7400,Z2623,Z2623⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3873,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,(R Z5307 u124 124),Z1146,Z1146⟩,⟨Z2030,Z6934,Z2030,Z2030⟩,⟨(R u117 Z2845 117),(R Z7611 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4278,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,(R (R Z5581 u29 29) u124 124),Z1316,Z1316⟩,⟨Z2234,(R Z7106 u64 64),Z2234,Z2234⟩,⟨Z2999,(R (R (R Z7767 u47 47) u64 64) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z696 78),Z4604,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1640 96),Z5849,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2450 u79 79),(R Z7274 u46 46),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3341⟩,⟨⟨Z970,(R Z5103 u29 29),Z970,Z970⟩,⟨(R u68 Z1864 68),(R Z6677 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2673,(R Z7434 u94 94),Z2673,Z2673⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3675,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),(R Z5111 u29 29),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1891 53),(R (R Z6700 u46 46) u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2691,(R Z7443 u64 64),Z2691,Z2691⟩⟩,⟨⟨(R u68 Z174 68),Z3878,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,(R Z5328 u29 29),Z1156,Z1156⟩,⟨Z2047,Z6941,Z2047,Z2047⟩,⟨Z2865,(R Z7623 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z428 65),Z4293,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1335 u94 94),(R Z5586 u29 29),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2239,(R Z7124 u46 46),Z2239,Z2239⟩,⟨(R u57 Z3011 57),(R Z7781 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4614,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1651 96),Z5864,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7282 u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5174,Z1023,Z1023⟩,⟨(R Z1946 u46 46),Z6801,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2735 53),(R Z7476 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4143,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1179,Z5393,Z1179,Z1179⟩,⟨Z2067,(R Z6991 u64 64),Z2067,Z2067⟩,⟨Z2897,(R Z7666 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u91 Z529 91),(R Z4386 u29 29),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1388 91),Z5698,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2273,(R (R Z7171 u47 47) u64 64),Z2273,Z2273⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7812 u46 46) u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4658,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1706 u113 113),(R Z6160 u47 47),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2495,(R Z7303 u46 46),Z2495,Z2495⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3794,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R Z5226 u29 29),Z1088,Z1088⟩,⟨Z1970,(R Z6868 u64 64),Z1970,Z1970⟩,⟨(R u53 Z2757 53),Z7513,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z334,Z4188,Z334,Z334⟩,⟨(R u96 Z1219 96),(R Z5527 u29 29),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2128 121),(R Z7026 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2917 57),(R Z7701 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4414 u29 29),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5801,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2330,Z7197,Z2330,Z2330⟩,⟨(R Z3209 u94 94),(R (R Z7843 u46 46) u47 47),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z885,Z4701,Z885,Z885⟩,⟨(R u103 Z1797 103),(R Z6453 u94 94),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u114 Z2600 114),(R Z7366 u46 46),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3835,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1125,Z5287,Z1125,Z1125⟩,⟨(R u103 Z2018 103),(R Z6913 u46 46),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2808 53),(R Z7575 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4240,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R Z5564 u29 29),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,Z7068,Z2216,Z2216⟩,⟨(R u121 (R Z2945 u113 113) 121),(R (R Z7740 u64 64) u94 94),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z645,Z4499,Z645,Z645⟩,⟨(R u96 Z1583 96),Z5831,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u78 Z2390 78),(R Z7248 u94 94),(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R u96 Z3299 96)⟩,⟨⟨Z940,Z4732,Z940,Z940⟩,⟨(R u4 Z1837 4),(R (R Z6560 u47 47) u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2645,(R Z7420 u47 47),Z2645,Z2645⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),Z5129,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),(R Z6730 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2698,(R (R Z7450 u47 47) u94 94),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z182 1),Z3882,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1162,(R Z5335 u29 29),Z1162,Z1162⟩,⟨(R Z2053 u39 39),(R Z6945 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2872,(R (R Z7629 u46 46) u64 64),Z2872,Z2872⟩⟩,⟨⟨Z440,(R Z4303 u124 124),Z440,Z440⟩,⟨(R Z1340 u94 94),Z5676,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u42 Z2243 42),(R (R Z7133 u46 46) u94 94),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7786 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4624,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z5869 u124 124),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2483,(R Z7286 u64 64),Z2483,Z2483⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3738,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),Z5183,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R Z6819 u94 94),Z1954,Z1954⟩,⟨(R u117 Z2740 117),(R Z7482 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4162,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1186,(R Z5400 u124 124),Z1186,Z1186⟩,⟨Z2072,(R (R Z6998 u47 47) u94 94),Z2072,Z2072⟩,⟨Z2901,(R Z7677 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z548 4),(R Z4396 u29 29),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1392 91),Z5704,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2291 u106 106) u124 124),Z7181,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7819 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4665,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u114 Z1750 114),(R Z6232 u64 64),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2499,(R Z7319 u64 64),Z2499,Z2499⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3803,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1099,(R Z5231 u29 29),Z1099,Z1099⟩,⟨Z1974,(R (R Z6880 u46 46) u64 64),Z1974,Z1974⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7526 u94 94),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4199 u29 29),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1228 96),(R Z5531 u29 29),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z7030 u64 64),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u57 Z2927 57),(R Z7717 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4418 u29 29),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1487,(R Z5811 u124 124),Z1487,Z1487⟩,⟨Z2344,(R Z7201 u64 64),Z2344,Z2344⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7848 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z892,Z4708,Z892,Z892⟩,⟨Z1805,(R Z6491 u64 64),Z1805,Z1805⟩,⟨(R u114 Z2606 114),(R Z7388 u46 46),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3859,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,Z5291,Z1129,Z1129⟩,⟨(R u103 Z2023 103),Z6923,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2821 53),Z7586,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4246,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1290,(R (R Z5569 u29 29) u124 124),Z1290,Z1290⟩,⟨Z2222,(R Z7079 u47 47),Z2222,Z2222⟩,⟨(R u57 Z2950 57),(R (R Z7756 u47 47) u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4506,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u91 Z1590 91),(R Z5835 u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u103 Z2429 103),Z7259,(R u103 Z2429 103),(R u103 Z2429 103)⟩,(R u96 Z3310 96)⟩,⟨⟨(R u91 Z948 91),Z5069,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1853 68),Z6581,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2659,Z7425,Z2659,Z2659⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z5136,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),(R Z6738 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2717 u124 124),Z7456,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3926,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1166,(R Z5339 u29 29),Z1166,Z1166⟩,⟨(R u103 Z2058 103),(R Z6968 u47 47),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2883 u64 64),Z7641,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4310,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1375 91),Z5682,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2252,(R Z7144 u64 64),Z2252,Z2252⟩,⟨Z3072,(R Z7790 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z717 15),Z4636,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1659,(R Z5914 u94 94),Z1659,Z1659⟩,⟨Z2487,(R Z7290 u47 47),Z2487,Z2487⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3759,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5191 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1961,(R Z6829 u94 94),Z1961,Z1961⟩,⟨(R u117 Z2745 117),(R Z7486 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4174,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1205,(R Z5412 u124 124),Z1205,Z1205⟩,⟨Z2083,(R Z7005 u46 46),Z2083,Z2083⟩,⟨Z2905,(R (R Z7682 u46 46) u47 47),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z557 4),(R Z4404 u29 29),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1410,Z5789,Z1410,Z1410⟩,⟨Z2295,(R Z7185 u47 47),Z2295,Z2295⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7829 u46 46) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4670,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,(R Z6309 u94 94),Z1779,Z1779⟩,⟨Z2504,Z7338,Z2504,Z2504⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3826,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1105,Z5249,Z1105,Z1105⟩,⟨(R u103 Z2007 103),Z6901,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7536 u47 47),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4220,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1245 57),(R Z5555 u29 29),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u42 Z2162 42) u46 46),(R (R Z7035 u47 47) u64 64),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u121 Z2933 121),(R Z7726 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z599,Z4480,Z599,Z599⟩,⟨(R Z1498 u94 94),Z5816,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2376,(R Z7224 u47 47),Z2376,Z2376⟩,⟨Z3245,(R (R Z7852 u47 47) u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u114 Z903 114),Z4716,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u4 Z1822 4),(R Z6532 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R (R Z7394 u46 46) u64 64),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3863,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,Z5297,Z1135,Z1135⟩,⟨(R u103 Z2027 103),(R Z6928 u46 46),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2836 117),(R Z7602 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4258 u29 29),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1300,(R (R Z5578 u29 29) u124 124),Z1300,Z1300⟩,⟨Z2228,(R Z7091 u46 46),Z2228,Z2228⟩,⟨(R u121 (R u114 Z2977 114) 121),(R (R Z7762 u64 64) u94 94),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4592,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1637 96),(R Z5844 u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2439,(R Z7264 u64 64),Z2439,Z2439⟩,Z3321⟩,⟨⟨(R u91 Z958 91),(R Z5074 u29 29),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1860 68),(R Z6664 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2665 u113 113),(R Z7431 u47 47),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),Z5168,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1931,(R Z6778 u64 64),Z1931,Z1931⟩,⟨(R u53 Z2725 53),(R Z7464 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4122,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1175,Z5362,Z1175,Z1175⟩,⟨(R u103 Z2062 103),(R Z6978 u46 46),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2892,Z7654,Z2892,Z2892⟩⟩,⟨⟨(R u15 Z500 15),(R Z4374 u29 29),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1384 91),Z5686,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u42 Z2256 42),(R Z7164 u47 47),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R Z3077 u64 64),(R (R Z7795 u47 47) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4646,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u65 Z1694 65),(R Z6061 u94 94),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2491,Z7298,Z2491,Z2491⟩,Z3418⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z1076,(R Z5205 u124 124),Z1076,Z1076⟩,⟨Z1965,(R (R Z6847 u64 64) u94 94),Z1965,Z1965⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7501,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u15 Z295 15),Z4182,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1212,Z5417,Z1212,Z1212⟩,⟨(R u121 Z2121 121),(R Z7018 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2909,(R Z7688 u94 94),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z564 4),(R Z4408 u29 29),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1420 u32 32),Z5795,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2320 u46 46),(R Z7192 u94 94),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3205,(R Z7836 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z854 65),Z4696,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u39 39),(R Z6361 u94 94),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7356 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3830,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1118,Z5277,Z1118,Z1118⟩,⟨(R u103 Z2012 103),Z6908,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2788 117),(R (R Z7563 u46 46) u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4228,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),(R Z5559 u29 29),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u47 47),(R Z7050 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2938 121),(R Z7732 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4494,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1553,Z5822,Z1553,Z1553⟩,⟨(R u78 Z2383 78),(R Z7235 u47 47),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3261⟩,⟨⟨Z917,(R Z4724 u124 124),Z917,Z917⟩,⟨(R u4 Z1831 4),(R Z6545 u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2633,(R Z7401 u94 94),Z2633,Z2633⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3874,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1148,Z5308,Z1148,Z1148⟩,⟨Z2041,(R Z6936 u94 94),Z2041,Z2041⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7615 u47 47),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4282,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,(R Z5582 u29 29),Z1317,Z1317⟩,⟨Z2235,Z7107,Z2235,Z2235⟩,⟨(R u57 Z3000 57),(R (R Z7768 u64 64) u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4606,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1641 96),(R Z5850 u124 124),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2454,(R Z7275 u47 47),Z2454,Z2454⟩,Z3351⟩,⟨⟨(R u4 Z973 4),(R Z5106 u29 29),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1865,(R Z6680 u47 47),Z1865,Z1865⟩,⟨Z2683,Z7435,Z2683,Z2683⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31782 ok31782)
