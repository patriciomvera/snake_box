import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s43281 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391779) (lf 1153042461221421082) (lf 90117)) (node (lf 3288670245) (lf 1035926879402246196) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1035947767908483116) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229092) (lf 1022435872601735188) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1006739467) (lf 3359063) (lf 1153035865627951152) (lf 1006739467)) (node (lf 131403519221903) (lf 1035941170838618117) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 8412553066105004310580) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 140749300326448) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 3506557) (lf 8117504248913009967172) (lf 12013756563)) (node (lf 12416508055) (lf 139646903238776) (lf 12416508055) (lf 12416508055)) (node (lf 14161584277) (lf 8486529196882861523002) (lf 14161584277) (lf 14161584277)) (node (lf 2007251) (lf 138003609256028) (lf 2007251) (lf 2007251))) (node (node (lf 120958896734348) (lf 112159112134700) (lf 120958896734348) (lf 120958896734348)) (node (lf 140200551866543) (lf 1135024764445753430) (lf 140200551866543) (lf 140200551866543)) (node (lf 12765696388194831515674) (lf 1026940569861783642) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445872513900345000124) (lf 1153035863346249742) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1204359) (lf 3457325) (lf 1153030367264423972) (lf 1204359)) (node (lf 1400875) (lf 963872583764852794) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 7600869301964008489006) (lf 15638077641) (lf 15638077641)) (node (lf 9076843046387410583718) (lf 1044959918186889238) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155085) (lf 3408225) (lf 1153025970560024632) (lf 1155085)) (node (lf 11879702697) (lf 1035945571099918422) (lf 11879702697) (lf 11879702697)) (node (lf 122609573945547) (lf 927840487338524724) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449731119) (lf 1022421581634715708) (lf 7449731119) (lf 7449731119))) (node (node (lf 1252047976952643590) (lf 10604306476) (lf 999920077514702928) (lf 1252047976952643590)) (node (lf 3825639465) (lf 139648580960300) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269854576788) (lf 8412679180088710447180) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8389566565) (lf 1153011673955860492) (lf 8389566565) (lf 8389566565))) (node (node (lf 8191210140077751713934) (lf 126452763508780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1597507) (lf 1144052854421438588) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 1144040757646000230) (lf 14832853197) (lf 14832853197)) (node (lf 9408965512754617893054) (lf 7010609506107596963860) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1220741) (lf 3506491) (lf 1153035864956862502) (lf 1220741)) (node (lf 24741897609229) (lf 927853678659469317) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 7896125293534955274286) (lf 14698537163) (lf 14698537163)) (node (lf 15638241449) (lf 1022420480512458788) (lf 15638241449) (lf 15638241449))) (node (node (lf 113810124972175) (lf 3211625) (lf 7231979464182001549372) (lf 113810124972175)) (node (lf 12550824099) (lf 119855693889626) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092016033906830) (lf 9371972909123995729972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040730801) (lf 140752723607612) (lf 16040730801) (lf 16040730801))) (node (node (lf 1269787) (lf 113260301500423) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 981883685417205812) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610110881943) (lf 9372081008709192351820) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783975) (lf 1153035863212032012) (lf 17114783975) (lf 17114783975))) (node (node (lf 88253503491431971867082756) (lf 927837189810274350) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940561512800755716) (lf 1026919677798285356) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 140202699579599) (lf 1022424876948422668) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227913) (lf 8117261029244364079126) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187975) (lf 3227975) (lf 7674692308155511570480) (lf 1187975)) (node (lf 25841409253391) (lf 112159246712908) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 8412697177994545545262) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056429) (lf 1022435873809694758) (lf 2056429) (lf 2056429))) (node (node (lf 14027202705) (lf 3539315) (lf 999920076172525628) (lf 14027202705)) (node (lf 103916265447589) (lf 1144039658134208517) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586579) (lf 8412643141396086767674) (lf 6107586579) (lf 6107586579)) (node (lf 974965) (lf 124809469542470) (lf 974965) (lf 974965))) (node (node (lf 120409073901723) (lf 10604306552) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107765) (lf 963882481047224396) (lf 8389107765) (lf 8389107765)) (node (lf 9076798001593970114710) (lf 9372081009808703979598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 7010555459613533536270) (lf 2072827) (lf 2072827))) (node (node (lf 10847144907794660253702) (lf 1144009971924451374) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98531217785703672605851654) (lf 1026932871938015276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843875) (lf 1022431474152505358) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 1153030366324899862) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548871) (lf 3227941) (lf 6936768495413189017636) (lf 548871)) (node (lf 7046832169) (lf 98965107179572) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1035953265466703916) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 140752723279892) (lf 1892455) (lf 1892455))) (node (node (lf 5033287691) (lf 3490135) (lf 8560280138883256778800) (lf 5033287691)) (node (lf 131404458745999) (lf 113257751363591) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 9371783757939645825076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941733) (lf 1022420481854636088) (lf 1941733) (lf 1941733))) (node (node (lf 1243022085866012676) (lf 3408255) (lf 140752388128836) (lf 1243022085866012676)) (node (lf 12819259543) (lf 1144052852877934716) (lf 12819259543) (lf 12819259543)) (node (lf 16443449541) (lf 1035930176930496570) (lf 16443449541) (lf 16443449541)) (node (lf 2023635) (lf 140754334482524) (lf 2023635) (lf 2023635))) (node (node (lf 105014032031887) (lf 117656670355500) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 119857371611226) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066907) (lf 9298194960918998990938) (lf 122610245066907) (lf 122610245066907)) (node (lf 1720444884832141422) (lf 1153042460416114702) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1335435) (lf 3260721) (lf 1153042461892509732) (lf 1335435)) (node (lf 3020251147) (lf 981886982408585274) (lf 3020251147) (lf 3020251147)) (node (lf 5302231115) (lf 9297969756748374245422) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755017) (lf 1022420479841370138) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1207006484530044932) (lf 3514795) (lf 1153030368606601272) (lf 1207006484530044932)) (node (lf 3959857203) (lf 117656804851798) (lf 3959857203) (lf 3959857203)) (node (lf 131406606508239) (lf 8412679166894570913844) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958063) (lf 891816086956720188) (lf 1958063) (lf 1958063))) (node (node (lf 10671546515) (lf 98966650126341) (lf 1153049061915164752) (lf 10671546515)) (node (lf 1405189058262892584) (lf 927837191353778222) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 47834326425623) (lf 8412697194487219961932) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072821) (lf 1153018271025725452) (lf 2072821) (lf 2072821))) (node (node (lf 11476967587) (lf 138547391594540) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 927837185984806956) (lf 13356277955) (lf 13356277955)) (node (lf 14832853197) (lf 138004279394403) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 7969849205141493235732) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122887) (lf 3408193) (lf 140752387883046) (lf 122887)) (node (lf 33538124849165) (lf 963882479369502796) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043708269824413548682) (lf 9371864819434403758126) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007725) (lf 1022431475628900388) (lf 1007725) (lf 1007725))) (node (node (lf 113811198697611) (lf 3391851) (lf 8117423179721670639676) (lf 113811198697611)) (node (lf 33538930286613) (lf 1135026961187028999) (lf 33538930286613) (lf 33538930286613)) (node (lf 5436448841) (lf 1135006070466347060) (lf 5436448841) (lf 5436448841)) (node (lf 17248919729) (lf 140750239850558) (lf 17248919729) (lf 17248919729))) (node (node (lf 1270064574753816586) (lf 119857371717722) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150620029082) (lf 1135006072748081204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976631495) (lf 963883578008715342) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 999880490666328078) (lf 2023655) (lf 2023655))) (node (node (lf 125906229436579) (lf 981880385204600878) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758963909) (lf 1144013269854748716) (lf 13758963909) (lf 13758963909)) (node (lf 1144036915530088654) (lf 1022438071088152588) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3178765) (lf 6936768487716607623190) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187973) (lf 3440973) (lf 8560136023695180660784) (lf 1187973)) (node (lf 91276186993368266130636814) (lf 1135019265344110668) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510062301387) (lf 1026916380605972526) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056431) (lf 140754334040102) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 3424633) (lf 1153049060572987452) (lf 1812111379)) (node (lf 103915996881045) (lf 126451891093509) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728707) (lf 9371873833230728282170) (lf 1728707) (lf 1728707)) (node (lf 1007735) (lf 1022435876628267088) (lf 1007735) (lf 1007735))) (node (node (lf 14832328853) (lf 138549069406332) (lf 14832328853) (lf 14832328853)) (node (lf 16980091067) (lf 1144026466142371916) (lf 16980091067) (lf 16980091067)) (node (lf 1549304248486510664) (lf 9298140915524447191126) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2072701) (lf 8117396132835138928654) (lf 2072701) (lf 2072701))) (node (node (lf 127005338443943) (lf 918833289090400308) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393151171) (lf 963883575726948396) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892579) (lf 1044959917650018318) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 999920073622388758) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286739) (lf 3211559) (lf 7969822192339821985828) (lf 286739)) (node (lf 12416524455) (lf 1144013270325116980) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 126451891093548) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798886) (lf 846759199962005526) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476770955) (lf 3359067) (lf 7010609525898806263864) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 1144027563976278094) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 43435743043599) (lf 8412634130898297126964) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676941) (lf 1022435875017654328) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147925139) (lf 3539327) (lf 1153040265150922822) (lf 12147925139)) (node (lf 16577257623) (lf 112160789856300) (lf 16577257623) (lf 16577257623)) (node (lf 14832672917) (lf 1144016568390189114) (lf 14832672917) (lf 14832672917)) (node (lf 1859795) (lf 140753059471464) (lf 1859795) (lf 1859795))) (node (node (lf 122606218043535) (lf 119855693643820) (lf 122606218043535) (lf 122606218043535)) (node (lf 516157) (lf 125354929750116) (lf 516157) (lf 516157)) (node (lf 9224371956933029609626) (lf 9372081016405773746266) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544902529086) (lf 1153003977911222292) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597603) (lf 3424565) (lf 7969822193439333613606) (lf 1597603)) (node (lf 3959775243) (lf 1035930177937129530) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 7896044228741662457902) (lf 6107553867) (lf 6107553867)) (node (lf 13282128667113555558440) (lf 1022435873004388378) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 3457381) (lf 1153035866164822072) (lf 1171471)) (node (lf 3959840787) (lf 1144031962022789206) (lf 3959840787) (lf 3959840787)) (node (lf 122609439694991) (lf 9371909858729212428340) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718415) (lf 972880880249536572) (lf 17114718415) (lf 17114718415))) (node (node (lf 7895918115861830975622) (lf 102265185058821) (lf 1044957174105440348) (lf 7895918115861830975622)) (node (lf 1531963) (lf 1035923582410866734) (lf 1531963) (lf 1531963)) (node (lf 103367511405016791359471638) (lf 1026932873280389196) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007221) (lf 1153022669072302092) (lf 2007221) (lf 2007221))) (node (node (lf 8338730055520019054755) (lf 810743599364210734) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 95665565057068) (lf 14161600707) (lf 14161600707)) (node (lf 2072797) (lf 1022399588180606988) (lf 2072797) (lf 2072797)) (node (lf 3326211) (lf 999907978860085268) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1171591) (lf 3178821) (lf 7674674293757002055728) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 981896878013235276) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140421) (lf 927837188803641390) (lf 51132727140421) (lf 51132727140421)) (node (lf 909387) (lf 1044959919126413348) (lf 909387) (lf 909387))) (node (node (lf 7600842263877932630150) (lf 3539307) (lf 8117459208518689669180) (lf 7600842263877932630150)) (node (lf 93091568025198314593337380) (lf 1035953265466703877) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448521) (lf 7896125300132025040954) (lf 14027448521) (lf 14027448521)) (node (lf 15638077617) (lf 1022435875822960708) (lf 15638077617) (lf 15638077617))) (node (node (lf 14698143899) (lf 125354929586183) (lf 14698143899) (lf 14698143899)) (node (lf 1548349) (lf 963872585442574394) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 9298140911126400680014) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164280) (lf 1153006176531857422) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8412526037914533249156) (lf 1035923578652311557) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 981886979388424236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144036915261587614) (lf 1022398488803180558) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3293453) (lf 1153022669743390742) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1253521) (lf 3440975) (lf 8117423173124600873008) (lf 1253521)) (node (lf 91277957943850287122137102) (lf 1144026464598868044) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510062301381) (lf 9371981913024715604014) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859755) (lf 1130506872374657072) (lf 1859755) (lf 1859755))) (node (node (lf 5570224147) (lf 3539321) (lf 7969930293024530235454) (lf 5570224147)) (node (lf 9002839869819446395028) (lf 1135033558861054054) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 963872582892437562) (lf 14430134419) (lf 14430134419)) (node (lf 1007667) (lf 140752723771472) (lf 1007667) (lf 1007667))) (node (node (lf 12684796045) (lf 139648581034110) (lf 12684796045) (lf 12684796045)) (node (lf 4228341807) (lf 1035941174596911182) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 9298185951520720978006) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675216444) (lf 7010609502809062080526) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15503515811) (lf 963869285229969460) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 1135020364117164076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930430971941) (lf 1022408384810631188) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227927) (lf 6936768489915630878746) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 7674692301558441803812) (lf 1204357)) (node (lf 15637749925) (lf 918836587625283642) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 139646433427500) (lf 14027399365) (lf 14027399365)) (node (lf 135805189808295) (lf 1022431474689376278) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624270987) (lf 3490139) (lf 1153024871048380472) (lf 13624270987)) (node (lf 3288719405) (lf 981902375571374166) (lf 3288719405) (lf 3288719405)) (node (lf 100949364581849158054887438) (lf 9371864822732938641460) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927759) (lf 1044959920468590648) (lf 7449927759) (lf 7449927759))) (node (node (lf 12147957909) (lf 126452897726469) (lf 140752388145222) (lf 12147957909)) (node (lf 1107986675349635222) (lf 125354929586220) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 990910679371776148) (lf 927853681478058060) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007157) (lf 1153002877862707212) (lf 2007157) (lf 2007157))) (node (node (lf 999886538786652302) (lf 125353251864620) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499769) (lf 1135033560538775654) (lf 499769) (lf 499769)) (node (lf 6241869901) (lf 1135032458745413732) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099734106334) (lf 7010555462912068419604) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 172037) (lf 3359035) (lf 1153024869840420902) (lf 172037)) (node (lf 12550758563) (lf 1135009369739460666) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 837765196256067630) (lf 13758980291) (lf 13758980291)) (node (lf 128108608659625) (lf 1022408385884373028) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1216014783430647814) (lf 3408231) (lf 1153040264211398712) (lf 1216014783430647814)) (node (lf 12148170899) (lf 1026940570868416602) (lf 12148170899) (lf 12148170899)) (node (lf 8191291231262545068174) (lf 9298140896832749518900) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040927441) (lf 122058407960636) (lf 16040927441) (lf 16040927441))) (node (node (lf 12416393365) (lf 112160790323276) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 837768497341087796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748167) (lf 9298194953222417596492) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 1153025967607234572) (lf 8121147479) (lf 8121147479))) (node (node (lf 55528894275619) (lf 837765192095219719) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505183301) (lf 918833285130780716) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245099679) (lf 1022413881831981068) (lf 122610245099679) (lf 122610245099679)) (node (lf 3547567) (lf 1153040261795479572) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335879) (lf 3293509) (lf 1153022671488221232) (lf 335879)) (node (lf 26941189349391) (lf 1035940071326973957) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132458639373) (lf 8486466139891008454702) (lf 51132458639373) (lf 51132458639373)) (node (lf 614443) (lf 1022420480646676518) (lf 614443) (lf 614443))) (node (node (lf 11879456911) (lf 3391859) (lf 1153035866433257532) (lf 11879456911)) (node (lf 103916265447603) (lf 125352379449351) (lf 103916265447603) (lf 103916265447603)) (node (lf 941365585509941392) (lf 9298077849736501100602) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1071986469257216176) (lf 140752723673156) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14698111115) (lf 126454441500774) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 102265185566778) (lf 33539064504365) (lf 33539064504365)) (node (lf 8191327264458147414166) (lf 1035941172046774350) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1024123) (lf 6936723447322287325198) (lf 1024123) (lf 1024123))) (node (node (lf 56628003266595) (lf 95665565057031) (lf 56628003266595) (lf 56628003266595)) (node (lf 47834057990211) (lf 1135009369000722476) (lf 47834057990211) (lf 47834057990211)) (node (lf 729169) (lf 846754801915494414) (lf 729169) (lf 729169)) (node (lf 3244303) (lf 7674701301061115166742) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646745) (lf 3211601) (lf 1153029268558086192) (lf 1646745)) (node (lf 105015240155303) (lf 981897977390645326) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 7527109350565335220276) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023323630321834) (lf 1022431476434206768) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403094675) (lf 3391869) (lf 1153042463637340222) (lf 10403094675)) (node (lf 12416606359) (lf 1144040757645852679) (lf 12416606359) (lf 12416606359)) (node (lf 14564352197) (lf 8486484160886587736122) (lf 14564352197) (lf 14564352197)) (node (lf 111830139851395718072385586) (lf 140751984681048) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103364428988556) (lf 98964972404780) (lf 103364428988556) (lf 103364428988556)) (node (lf 12819325103) (lf 981902377114878038) (lf 12819325103) (lf 12819325103)) (node (lf 12765696388745191374922) (lf 9371981935014948159574) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141304224522429) (lf 8117450176030667472910) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2751782949) (lf 1026919680013271092) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 117655797940268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076771388835266596) (lf 1022420479438716948) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162395) (lf 1153024869035114522) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3522851) (lf 140752387784730) (lf 155653)) (node (lf 3825541157) (lf 98964099989509) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 119854821228588) (lf 7047028807) (lf 7047028807)) (node (lf 8707908163813707907236) (lf 1022438071625023508) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1812045835) (lf 3408215) (lf 999917876343930928) (lf 1812045835)) (node (lf 96218744414351) (lf 1035941172919189582) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 8486340042399976734772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 140752723509296) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 3539325) (lf 1153035866970128452) (lf 14161240211)) (node (lf 16577405095) (lf 139646433427463) (lf 16577405095) (lf 16577405095)) (node (lf 14832836805) (lf 1026922977675739194) (lf 14832836805) (lf 14832836805)) (node (lf 2007219) (lf 1044959922884509788) (lf 2007219) (lf 2007219))) (node (node (lf 87421577519247) (lf 112159246352428) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551866527) (lf 1144031963700510806) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610379350227) (lf 9298185953719744233562) (lf 122610379350227) (lf 122610379350227)) (node (lf 9445872513899808129212) (lf 999917874062229518) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335431) (lf 3522861) (lf 1153035864822644772) (lf 1335431)) (node (lf 3154485291) (lf 963872580610506759) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 7896017207143898185774) (lf 15638143177) (lf 15638143177)) (node (lf 9076870067985174806694) (lf 140752723296278) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217674763) (lf 3440993) (lf 8560172056890246201400) (lf 42334217674763)) (node (lf 11879702673) (lf 117655797940229) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 9298086853637220974644) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958119) (lf 1130507972691607612) (lf 1958119) (lf 1958119))) (node (node (lf 152837887811590) (lf 95668115906606) (lf 1153042464845299792) (lf 152837887811590)) (node (lf 8120639541) (lf 810743601041932334) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 963882478497087564) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 6936768482219049484300) (lf 8389566517) (lf 8389566517))) (node (node (lf 2617548835) (lf 126452897726508) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 810743593928343596) (lf 4765294659) (lf 4765294659)) (node (lf 16980353243) (lf 9372081023002843512934) (lf 16980353243) (lf 16980353243)) (node (lf 17249067261) (lf 7231970434992514236436) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1351813) (lf 3522875) (lf 1153040263003439142) (lf 1351813)) (node (lf 33538393350181) (lf 927853682350473292) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893197963) (lf 8043699246124900122670) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 1022421580024102948) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113811198713999) (lf 3309929) (lf 7305766440476973973564) (lf 113811198713999)) (node (lf 12550824083) (lf 119854821228551) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 1035926878395613236) (lf 1712209) (lf 1712209)) (node (lf 17248919785) (lf 140754334220348) (lf 17248919785) (lf 17248919785))) (node (node (lf 50031738707987) (lf 113260301967438) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276715) (lf 1026919681690992692) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804250415303) (lf 8043744299713359953998) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 1153040261258608652) (lf 17114783959) (lf 17114783959))) (node (node (lf 88255274378863047984037892) (lf 963865986695086126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758931139) (lf 1035926877187244076) (lf 13758931139) (lf 13758931139)) (node (lf 122609976598687) (lf 1022425976460066828) (lf 122609976598687) (lf 122609976598687)) (node (lf 3260681) (lf 1153006177068728342) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253511) (lf 3260743) (lf 7969840213335401267248) (lf 1253511)) (node (lf 34637770743823) (lf 1135019264605519877) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939107644646129676) (lf 981880384332185646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941707) (lf 1022438072832983078) (lf 1941707) (lf 1941707))) (node (node (lf 936845489248256140) (lf 3252619) (lf 8560280145480326545468) (lf 936845489248256140)) (node (lf 103916265447573) (lf 1144039658604183652) (lf 103916265447573) (lf 103916265447573)) (node (lf 12470404365078690807826) (lf 8486430117691059191866) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 958563) (lf 1044959921408114758) (lf 958563) (lf 958563))) (node (node (lf 8043618172539877081226) (lf 138549069316101) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389107757) (lf 981896879556739148) (lf 8389107757) (lf 8389107757)) (node (lf 1777753) (lf 8412697199984778100822) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 999895883829346318) (lf 2089211) (lf 2089211))) (node (node (lf 10847144907794593103878) (lf 837768495663366196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 112158239719468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811075) (lf 1022435872199081998) (lf 811075) (lf 811075)) (node (lf 3195157) (lf 999913476552523798) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 7010555471708161441828) (lf 155659)) (node (lf 7046897705) (lf 1135006071070359604) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 125352379449388) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 140754333892628) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2885902347) (lf 3211609) (lf 1153042462697816112) (lf 2885902347)) (node (lf 7010555477762724118670) (lf 113258758340686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 7600977391653600460852) (lf 1695823) (lf 1695823)) (node (lf 2072813) (lf 1022421581366280248) (lf 2072813) (lf 2072813))) (node (node (lf 151734014066692) (lf 3441023) (lf 999913479773749318) (lf 151734014066692)) (node (lf 12013854871) (lf 95668115193900) (lf 12013854871) (lf 12013854871)) (node (lf 14564237461) (lf 9298194943326812946490) (lf 14564237461) (lf 14564237461)) (node (lf 2023603) (lf 127558584352872) (lf 2023603) (lf 2023603))) (node (node (lf 122606218076303) (lf 117653515894791) (lf 122606218076303) (lf 122606218076303)) (node (lf 140200551768223) (lf 1135026963469008986) (lf 140200551768223) (lf 140200551768223)) (node (lf 122610245001371) (lf 9371981937213971415130) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529086) (lf 1044957168870948878) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597579) (lf 3309873) (lf 1153049058962374692) (lf 1597579)) (node (lf 3154468899) (lf 1026922978548154426) (lf 3154468899) (lf 3154468899)) (node (lf 5167996995) (lf 9371756733043346669614) (lf 5167996995) (lf 5167996995)) (node (lf 66527500754985) (lf 1022424877887946778) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13758472331) (lf 3375461) (lf 7969930289725995352120) (lf 13758472331)) (node (lf 3557187619) (lf 1135024762768031830) (lf 3557187619) (lf 3557187619)) (node (lf 122609573945487) (lf 8486466143189543338036) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718439) (lf 1022425979681292348) (lf 17114718439) (lf 17114718439))) (node (node (lf 118208171532435) (lf 98966650789940) (lf 999920078051573848) (lf 118208171532435)) (node (lf 12416622761) (lf 963865988372807726) (lf 12416622761) (lf 12416622761)) (node (lf 65426780905495) (lf 981896877006602316) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549813) (lf 7231952416195958210572) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013838499) (lf 138547525812268) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 963865983540641836) (lf 13624713411) (lf 13624713411)) (node (lf 16980353243) (lf 127558583541864) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 1153025968144105492) (lf 3227907) (lf 3227907)))) (node (node (node (lf 188423) (lf 3440961) (lf 1153049059096592422) (lf 188423)) (node (lf 59927477723149) (lf 963882476215304199) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679437) (lf 7896134300734210031662) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 1022435873675477028) (lf 893003) (lf 893003))) (node (node (lf 113811198828687) (lf 3441003) (lf 8560145037491505184828) (lf 113811198828687)) (node (lf 31339638464533) (lf 1135026961925505114) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513254010252525640) (lf 1144013269855305780) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 15906513073) (lf 140754334236734) (lf 15906513073) (lf 15906513073))) (node (node (lf 10671579283) (lf 119857371734106) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150619963546) (lf 1144013272002838580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609976631447) (lf 9298122896727891165262) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 1153002877996924942) (lf 2023639) (lf 2023639))) (node (node (lf 125906229469349) (lf 981880385338818606) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 918836583665713196) (lf 125907840344261) (lf 125907840344261)) (node (lf 1004422578034032798) (lf 124809469067276) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195149) (lf 7010555464011580047382) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253509) (lf 3457357) (lf 1153024870511509552) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 1144026463994478597) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 9298185929530488422446) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 1022418282294476848) (lf 1958091) (lf 1958091))) (node (node (lf 5570207763) (lf 3449251) (lf 1153029269497610302) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 126452763656294) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728659) (lf 8043744288718243676218) (lf 1728659) (lf 1728659)) (node (lf 974947) (lf 1022438075651555408) (lf 974947) (lf 974947))) (node (node (lf 12684845197) (lf 139648580960261) (lf 12684845197) (lf 12684845197)) (node (lf 16980091061) (lf 963883580558852174) (lf 16980091061) (lf 16980091061)) (node (lf 14564384969) (lf 9371927891819419615318) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366109) (lf 999900281875922958) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15503532199) (lf 927840484519739397) (lf 15503532199) (lf 15503532199)) (node (lf 127007486173379) (lf 981897974504865836) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859779) (lf 140752723230734) (lf 1859779) (lf 1859779)) (node (lf 3326229) (lf 1153042460952985622) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548883) (lf 3227943) (lf 999900283352317988) (lf 548883)) (node (lf 15637749927) (lf 1144013269854748679) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 1135033558256893996) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 1022420479572934678) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624254603) (lf 3391835) (lf 7674692312553558081592) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 1144027564110495822) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 8486421107193269551156) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484301) (lf 1022438074040942648) (lf 16980484301) (lf 16980484301))) (node (node (lf 1220755) (lf 8925839367) (lf 999920076843614278) (lf 1220755)) (node (lf 855785096216887446) (lf 113260301500460) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16443482261) (lf 9372080998813587701818) (lf 16443482261) (lf 16443482261)) (node (lf 1859763) (lf 140754334580840) (lf 1859763) (lf 1859763))) (node (node (lf 122608365592727) (lf 119852807585799) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228325425) (lf 1135032461027147876) (lf 4228325425) (lf 4228325425)) (node (lf 9224362949183415074970) (lf 1035953266674679908) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304358953183) (lf 6789140490831622602772) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 999900283486535718) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 102263507845178) (lf 11745452195) (lf 11745452195)) (node (lf 6107521091) (lf 8043618181331607306286) (lf 6107521091) (lf 6107521091)) (node (lf 108807751456828358694338600) (lf 1022438072027676698) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1215997189164187654) (lf 3506533) (lf 8117540271112959230008) (lf 1215997189164187654)) (node (lf 1482931) (lf 1144031961552699399) (lf 1482931) (lf 1482931)) (node (lf 122609439662223) (lf 8412697181293080428596) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718383) (lf 1022435875286089788) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268893333) (lf 102265185673274) (lf 140752388325468) (lf 10268893333)) (node (lf 34638710399003) (lf 95668115800110) (lf 34638710399003) (lf 34638710399003)) (node (lf 12618104419557713690646) (lf 9298185946023162839116) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023543) (lf 7010609501709550452748) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 810743599498428462) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 1135002771930857516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16980353229) (lf 1022401787203895308) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 999913476418306068) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 3195205) (lf 7969822198936891752496) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 1026932874152804428) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 9298086850338686091310) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 140752723410980) (lf 909355) (lf 909355))) (node (node (lf 7600842271574581174406) (lf 3285391) (lf 1153030368875036732) (lf 7600842271574581174406)) (node (lf 93091568025198314593337364) (lf 1035953267547095140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448465) (lf 8043699252721969889338) (lf 14027448465) (lf 14027448465)) (node (lf 17248690353) (lf 1022438074846249028) (lf 17248690353) (lf 17248690353))) (node (node (lf 12550627475) (lf 125354929872996) (lf 12550627475) (lf 12550627475)) (node (lf 4094124085) (lf 981886983952089146) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068439) (lf 1026933972792016974) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466033208) (lf 6789140487533087719438) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1026919682161262724) (lf 1035923580733145134) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 1026922976333217836) (lf 1630279) (lf 1630279)) (node (lf 6241853521) (lf 1022399588314824718) (lf 6241853521) (lf 6241853521)) (node (lf 3326221) (lf 7010609507207108591638) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384593) (lf 3457359) (lf 999903582692556848) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 963883578881130574) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724033677) (lf 1135002771931463726) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056395) (lf 1022421580829409328) (lf 2056395) (lf 2056395))) (node (node (lf 3422773267) (lf 3187075) (lf 1153035866567475262) (lf 3422773267)) (node (lf 9002857884217955877012) (lf 1135033558995271782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569923) (lf 9298122885732774887482) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 1022438076188426328) (lf 811091) (lf 811091))) (node (node (lf 14832279693) (lf 95666437472300) (lf 14832279693) (lf 14832279693)) (node (lf 8523341883) (lf 113260301844558) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278171) (lf 9371972927815693402198) (lf 51133398278171) (lf 51133398278171)) (node (lf 14020088513050138345532) (lf 8117414147233648443406) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15503581351) (lf 963869285364187188) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 1144027563506122796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139018789) (lf 1022413882368851988) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 1153018271965249562) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 1153024869706203172) (lf 1335429)) (node (lf 12416589993) (lf 927843786745823290) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 1144052852273938476) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394310) (lf 1022435872735952918) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476885643) (lf 3539291) (lf 7674701319752812838968) (lf 11476885643)) (node (lf 3288719401) (lf 1026938371710943318) (lf 3288719401) (lf 3288719401)) (node (lf 12322920481182758551566) (lf 7896134304032744914996) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927727) (lf 140752723574840) (lf 7449927727) (lf 7449927727))) (node (node (lf 1482901) (lf 139647037456389) (lf 1153049061244076102) (lf 1482901)) (node (lf 1107989974287171734) (lf 126454441230380) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1098999269854691476) (lf 9298086866831360507980) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8389599349) (lf 1153003977374351372) (lf 8389599349) (lf 8389599349))) (node (node (lf 999903581552459926) (lf 125351036813319) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499761) (lf 1144040759793533030) (lf 499761) (lf 499761)) (node (lf 8389369947) (lf 1144039658134372452) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099734106302) (lf 1153018271562596372) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 303109) (lf 3391803) (lf 1153025969352065062) (lf 303109)) (node (lf 12550758539) (lf 1144016568860000314) (lf 12550758539) (lf 12550758539)) (node (lf 14698520779) (lf 9297996778346138517550) (lf 14698520779) (lf 14698520779)) (node (lf 15638257865) (lf 1022413883442593828) (lf 15638257865) (lf 15638257865))) (node (node (lf 87420906365067) (lf 3424615) (lf 999920075904090168) (lf 87420906365067)) (node (lf 1532083) (lf 1035947767908483077) (lf 1532083) (lf 1532083)) (node (lf 8781587041621250719886) (lf 9371927873127721943092) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040927409) (lf 124809469460540) (lf 16040927409) (lf 16040927409))) (node (node (lf 14563877013) (lf 112160790339660) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 918833290633904180) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441748119) (lf 9371981929517390020684) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 7674728317161321299980) (lf 8523800679) (lf 8523800679))) (node (node (lf 29140078370853) (lf 837765197262700590) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953832472922519257092) (lf 927840484519739436) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140202699612367) (lf 1022418279878557708) (lf 140202699612367) (lf 140202699612367)) (node (lf 3383707) (lf 999920073488171028) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335877) (lf 3342661) (lf 7010609521500759752752) (lf 335877)) (node (lf 34637904994343) (lf 1035940073407561804) (lf 34637904994343) (lf 34637904994343)) (node (lf 59929625468941) (lf 963865985822670894) (lf 59929625468941) (lf 59929625468941)) (node (lf 109412288176133264657432618) (lf 1022424878693253158) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940559) (lf 3424627) (lf 8117540273311982485564) (lf 14026940559)) (node (lf 101716973740197) (lf 125353386246244) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 9371864826031473524794) (lf 1728595) (lf 1728595)) (node (lf 1153052362329948336) (lf 1022431477910601798) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14698373275) (lf 10604183557) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 1135009371282964538) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076798002144061571222) (lf 9298194954321929224270) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040507) (lf 999890386271125518) (lf 1040507) (lf 1040507))) (node (node (lf 10846892702916925472774) (lf 1135002772535476270) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630151012419) (lf 1144016568389681196) (lf 56630151012419) (lf 56630151012419)) (node (lf 193520221225040) (lf 1022420479036063758) (lf 193520221225040) (lf 193520221225040)) (node (lf 3260687) (lf 1153025968278323222) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646761) (lf 3244369) (lf 999907980739133488) (lf 1646761)) (node (lf 97318524477583) (lf 981897977524863054) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 7600896326860307644468) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 1022435874480783408) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 3416479) (lf 140752388079678) (lf 10403111059)) (node (lf 12819308711) (lf 1144040758250029158) (lf 12819308711) (lf 12819308711)) (node (lf 14564352149) (lf 981886981401952314) (lf 14564352149) (lf 14564352149)) (node (lf 2023669) (lf 140752723837016) (lf 2023669) (lf 2023669))) (node (node (lf 120956615032972) (lf 98965106622508) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819325087) (lf 1026938373388664918) (lf 12819325087) (lf 12819325087)) (node (lf 12765696388745191374874) (lf 1135024762164019286) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139104664395965) (lf 1153029266276384782) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3288670247) (lf 1026919677798285319) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 1135024762163740716) (lf 1646665) (lf 1646665)) (node (lf 134705812644005) (lf 1022424877485293588) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195163) (lf 1153025968546758682) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 1153012775078117412) (lf 90119)) (node (lf 7046766629) (lf 98964972961844) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 1135026961187029036) (lf 5436416069) (lf 5436416069)) (node (lf 9003056068993060733092) (lf 124809469132820) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 2885787659) (lf 3424599) (lf 1153040263674527792) (lf 2885787659)) (node (lf 105015105904783) (lf 1035941173053407310) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132620) (lf 837768494790950964) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 140754334122032) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 1153040265016705092) (lf 7748434236364146507923)) (node (lf 16577405079) (lf 139647037456504) (lf 16577405079) (lf 16577405079)) (node (lf 16443482329) (lf 9298185936127558189114) (lf 16443482329) (lf 16443482329)) (node (lf 2056439) (lf 140752253116508) (lf 2056439) (lf 2056439))) (node (node (lf 105014032031895) (lf 113258623778860) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819226783) (lf 1026940572411920474) (lf 12819226783) (lf 12819226783)) (node (lf 122610379350171) (lf 9371972930014716657754) (lf 122610379350171) (lf 122610379350171)) (node (lf 9335178535360133824700) (lf 1153040261392826382) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597575) (lf 3408175) (lf 1153040262869221412) (lf 1597575)) (node (lf 3020251171) (lf 963872583899070522) (lf 3020251171) (lf 3020251171)) (node (lf 8560262142083443769540) (lf 8043591159733843034158) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 140754333909014) (lf 1908841) (lf 1908841))) (node (node (lf 1206988890263601156) (lf 3473761) (lf 7969885253729721565240) (lf 1206988890263601156)) (node (lf 97318457376912) (lf 117656670634070) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609573945543) (lf 9371873829932193398836) (lf 122609573945543) (lf 122609573945543)) (node (lf 2089199) (lf 882808887701962812) (lf 2089199) (lf 2089199))) (node (node (lf 10671562903) (lf 95668115193863) (lf 1044957173300133968) (lf 10671562903)) (node (lf 66524279119913) (lf 837765198806204462) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106587207) (lf 9298122895628379537484) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564533) (lf 7010555458514021908492) (lf 7852564533) (lf 7852564533))) (node (node (lf 87650737709102135901454371) (lf 8926461996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5033746499) (lf 837765192095219756) (lf 5033746499) (lf 5033746499)) (node (lf 1810651) (lf 1144052852273938552) (lf 1810651) (lf 1810651)) (node (lf 17249059068) (lf 1153024868632461332) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1613957) (lf 3350935) (lf 999920074696130598) (lf 1613957)) (node (lf 26941055082509) (lf 927853678659469319) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 918829989548884014) (lf 14698504387) (lf 14698504387)) (node (lf 909421) (lf 1022424878559035428) (lf 909421) (lf 909421))) (node (node (lf 96217938911371) (lf 3342697) (lf 7674701321951836094524) (lf 96217938911371)) (node (lf 1482805) (lf 119855828107354) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 9298194940028278063156) (lf 5436465229) (lf 5436465229)) (node (lf 15906709681) (lf 1022424880303865918) (lf 15906709681) (lf 15906709681))) (node (node (lf 50031738707979) (lf 117658348462166) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911211163) (lf 1035926880945750068) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441649815) (lf 8412679181188222074958) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089207) (lf 1153042460281896972) (lf 2089207) (lf 2089207))) (node (node (lf 88255274414891845003001860) (lf 963865983540641799) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 98964099989548) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699579551) (lf 1022431474018287628) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293449) (lf 1153011674626949142) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384583) (lf 3342663) (lf 8117414165925346115632) (lf 1384583)) (node (lf 34637770711055) (lf 1135019265209892940) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114897932) (lf 9298140893534214635566) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941675) (lf 1044959919260631078) (lf 1941675) (lf 1941675))) (node (node (lf 1204243) (lf 3375481) (lf 1153042463503122492) (lf 1204243)) (node (lf 101716973625493) (lf 1144039658134208519) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761491) (lf 927843785873408058) (lf 1761491) (lf 1761491)) (node (lf 958547) (lf 140752723689542) (lf 958547) (lf 958547))) (node (node (lf 10403094669) (lf 138549069389948) (lf 10403094669) (lf 10403094669)) (node (lf 68723570810925) (lf 112160790216780) (lf 68723570810925) (lf 68723570810925)) (node (lf 8120901719) (lf 8486484176279750525014) (lf 8120901719) (lf 8120901719)) (node (lf 2056411) (lf 1153018271159943182) (lf 2056411) (lf 2056411))) (node (node (lf 11342766243) (lf 837768495797583924) (lf 11342766243) (lf 11342766243)) (node (lf 118211393167559) (lf 1135019264605519916) (lf 118211393167559) (lf 118211393167559)) (node (lf 811043) (lf 1022438071222370318) (lf 811043) (lf 811043)) (node (lf 3227925) (lf 1153035863883120662) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286731) (lf 3309861) (lf 7231916400593078714404) (lf 286731)) (node (lf 11342766245) (lf 1135006071204577332) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1135032458745249836) (lf 7047094345) (lf 7047094345)) (node (lf 65427854647335) (lf 1022407285433204758) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9597722763) (lf 3277145) (lf 140752387964976) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 1135020364721520718) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523139599) (lf 7896125296833490157620) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941709) (lf 1022424879901212728) (lf 1941709) (lf 1941709))) (node (node (lf 1243022085866012676) (lf 3473791) (lf 1153035867104346182) (lf 1243022085866012676)) (node (lf 12819161239) (lf 98966650126380) (lf 12819161239) (lf 12819161239)) (node (lf 16443449493) (lf 9371981919621785370682) (lf 16443449493) (lf 16443449493)) (node (lf 2056419) (lf 17181728990) (lf 2056419) (lf 2056419))) (node (node (lf 122608365592731) (lf 117656804573228) (lf 122608365592731) (lf 122608365592731)) (node (lf 1144019321196232862) (lf 1144034162723766362) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9224371956933029675210) (lf 1135026961187274842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1720444884832141374) (lf 140752387686414) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1335443) (lf 3375413) (lf 6936768496512700645414) (lf 1335443)) (node (lf 3959808043) (lf 1026922978682372154) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 7527109347266800336942) (lf 6107537483) (lf 6107537483)) (node (lf 66527500738633) (lf 1022425977399590938) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13758505101) (lf 3391845) (lf 8117504242315940200504) (lf 13758505101)) (node (lf 3557187603) (lf 1135024762163740679) (lf 3557187603) (lf 3557187603)) (node (lf 131405666967695) (lf 963869284357554228) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 936852083230507068) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642899) (lf 98966650126343) (lf 1153042465382170712) (lf 14429642899)) (node (lf 12416622745) (lf 981880386882322478) (lf 12416622745) (lf 12416622745)) (node (lf 12618104419557713788998) (lf 9298140910026889052236) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007269) (lf 7674674273965792755724) (lf 2007269) (lf 2007269))) (node (node (lf 11476983971) (lf 139646903238700) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 981880382318559276) (lf 14161584323) (lf 14161584323)) (node (lf 16980353229) (lf 1022395190134030348) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 7969876226739257507860) (lf 3260675) (lf 3260675)))) (node (node (node (lf 319495) (lf 3522881) (lf 6936804530807277813808) (lf 319495)) (node (lf 90671650296583557193433100) (lf 963882479503720524) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 42336231399437) (lf 8043708253324154880046) (lf 42336231399437) (lf 42336231399437)) (node (lf 892971) (lf 1022438072698765348) (lf 892971) (lf 892971))) (node (node (lf 6420178585566483398790) (lf 3457387) (lf 1153025970828460092) (lf 6420178585566483398790)) (node (lf 33538661720085) (lf 1144034161046044762) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448525) (lf 9372080995515052818484) (lf 14027448525) (lf 14027448525)) (node (lf 17248886993) (lf 1022425980218163268) (lf 17248886993) (lf 17248886993))) (node (node (lf 10671579275) (lf 125354929586181) (lf 10671579275) (lf 10671579275)) (node (lf 9224218816401005428890) (lf 918836589168787514) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 118211661586583) (lf 9371909873022863589454) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 999881590177972238) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 810740302977712260) (lf 1026916381478387758) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15369576645) (lf 927843783054671916) (lf 15369576645) (lf 15369576645)) (node (lf 1144036915530088606) (lf 1044959917515800588) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3244301) (lf 1153018271696814102) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384581) (lf 3490125) (lf 7674701315354766327856) (lf 1384581)) (node (lf 91277957880799342247591950) (lf 1144026464464650316) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 112713566560397) (lf 9371972905825460846638) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 846773493613166640) (lf 1958059) (lf 1958059))) (node (node (lf 1812127763) (lf 3473785) (lf 7969885257028256448574) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 126452897874022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698602707) (lf 8412679170193105797178) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 124809469624400) (lf 974931) (lf 974931))) (node (node (lf 14832328845) (lf 139648581017726) (lf 14832328845) (lf 14832328845)) (node (lf 138551150198964) (lf 981897979068366926) (lf 138551150198964) (lf 138551150198964)) (node (lf 14564384921) (lf 8486529212276024311894) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347548) (lf 8560117990604973473806) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11745419427) (lf 927840488210939956) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044291) (lf 1026933971449659436) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859747) (lf 140754333843470) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 140752387751958) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 8560118002699601379364) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 1144013270459334708) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 1144040757645852716) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 1022424877619511318) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3440987) (lf 7969840217733447778360) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 981902375437156438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920481182758551622) (lf 918833288083767348) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1957999) (lf 122058139525176) (lf 1957999) (lf 1957999))) (node (node (lf 12147957909) (lf 117656804573189) (lf 1153042464174211142) (lf 12147957909)) (node (lf 1107989974287270054) (lf 117658348077100) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16443285653) (lf 7896134317226884448332) (lf 16443285653) (lf 16443285653)) (node (lf 1728691) (lf 1152999579327774732) (lf 1728691) (lf 1728691))) (node (node (lf 122608365592719) (lf 119855827861548) (lf 122608365592719) (lf 122608365592719)) (node (lf 516153) (lf 1144039660281905252) (lf 516153) (lf 516153)) (node (lf 9224371956382669815962) (lf 9298194966416557129828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358887647) (lf 1153011674492731412) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1089541) (lf 3522869) (lf 1153022670817132582) (lf 1089541)) (node (lf 12550791339) (lf 102263642062906) (lf 12550791339) (lf 12550791339)) (node (lf 6107521035) (lf 8412553062806469427246) (lf 6107521035) (lf 6107521035)) (node (lf 13282196222757233557544) (lf 1044959918455324698) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1216014781350232070) (lf 3539301) (lf 999917876880801848) (lf 1216014781350232070)) (node (lf 12550840499) (lf 1144031962157006934) (lf 12550840499) (lf 12550840499)) (node (lf 131406606491791) (lf 8486484157588052852788) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040714415) (lf 990895278759051324) (lf 16040714415) (lf 16040714415))) (node (node (lf 12416393367) (lf 102265185058823) (lf 1153049062720471132) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 1135002774213197870) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12618104419007622332438) (lf 9371972922318135263308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523817079) (lf 8117414146134136815628) (lf 8523817079) (lf 8523817079))) (node (node (lf 29140078338083) (lf 837765192095219717) (lf 29140078338083) (lf 29140078338083)) (node (lf 1613893) (lf 1144009971319816236) (lf 1613893) (lf 1613893)) (node (lf 122610245099727) (lf 1022407284762116108) (lf 122610245099727) (lf 122610245099727)) (node (lf 3482023) (lf 1153035863748902932) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 3227973) (lf 8117396151526836600880) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 1026932871938015239) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132727140365) (lf 8043744282121173909550) (lf 51132727140365) (lf 51132727140365)) (node (lf 811083) (lf 1022413883576811558) (lf 811083) (lf 811083))) (node (node (lf 7600842271574514024582) (lf 3482023) (lf 8117504244514963456060) (lf 7600842271574514024582)) (node (lf 93091568025196665124454420) (lf 1035953267681312868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027432137) (lf 8486421110491804434490) (lf 14027432137) (lf 14027432137)) (node (lf 1153052362330144976) (lf 124809469526084) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 14698111123) (lf 126454441230341) (lf 14698111123) (lf 14698111123)) (node (lf 4094124077) (lf 1026922980225876026) (lf 4094124077) (lf 4094124077)) (node (lf 135804116066455) (lf 9298185947122674466894) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543862660726840) (lf 999889286759481358) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1026919682362613892) (lf 1035923580867362862) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 47834058006599) (lf 1035930175722176556) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 1022408384407977998) (lf 761945) (lf 761945)) (node (lf 3162383) (lf 8117414151631694954518) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646737) (lf 3490127) (lf 1153025970023153712) (lf 1646737)) (node (lf 105015240155307) (lf 963883575726948359) (lf 105015240155307) (lf 105015240155307)) (node (lf 121510062301325) (lf 1144009971320422446) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056363) (lf 1022424879364341808) (lf 2056363) (lf 2056363))) (node (node (lf 5570256915) (lf 3219847) (lf 1153040264614051902) (lf 5570256915)) (node (lf 9002857885867424645268) (lf 1144040757645852677) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569875) (lf 9371909862027747311674) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 124809469689944) (lf 811059) (lf 811059))) (node (node (lf 14832607381) (lf 95666571690028) (lf 14832607381) (lf 14832607381)) (node (lf 8523341871) (lf 1135020366399242318) (lf 8523341871) (lf 8523341871)) (node (lf 51133398212635) (lf 1035945570093285462) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852565098911132447113276) (lf 1153024868229808142) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8486285992611741450374) (lf 981883683739484212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 981902372551442476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280644) (lf 1022418280415428628) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 8117396139432208695322) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 1153025969217847332) (lf 1597573)) (node (lf 15637815465) (lf 927843786880041018) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 6862999539014284247086) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 1022438071759241238) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624369291) (lf 3318163) (lf 7969849224932702535736) (lf 13624369291)) (node (lf 3288703017) (lf 1026938369496236039) (lf 3288703017) (lf 3288703017)) (node (lf 12322920480632667160590) (lf 8043708256622689763380) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735119) (lf 140754334187576) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237015) (lf 10604290092) (lf 999917878491414608) (lf 1237015)) (node (lf 1107989973884518550) (lf 10604183596) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1098997070428668052) (lf 9371873843126332932172) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121131109) (lf 7010501415318493364236) (lf 8121131109) (lf 8121131109))) (node (node (lf 999903581552459918) (lf 125353386082348) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 466993) (lf 138549069316216) (lf 466993) (lf 466993)) (node (lf 68725718605901) (lf 9372081021903331885156) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445881521099733975230) (lf 8560117993903508357140) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 565253) (lf 3440955) (lf 1153030367398641702) (lf 565253)) (node (lf 837765199679471754) (lf 1144016568389681159) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758980235) (lf 9371783754641110941742) (lf 13758980235) (lf 13758980235)) (node (lf 15638257833) (lf 1022418281489170468) (lf 15638257833) (lf 15638257833))) (node (node (lf 96216999387275) (lf 3457383) (lf 1153042463234687032) (lf 96216999387275)) (node (lf 1466531) (lf 1035947769988956250) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125297806) (lf 1026919679140855860) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248936145) (lf 1044938474623098940) (lf 17248936145) (lf 17248936145))) (node (node (lf 14564139161) (lf 113260301500421) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 927840489888661556) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610110881991) (lf 1135019264605880396) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 8117450174931155845132) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894308389) (lf 918829990421299246) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 963869282075574316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610245034143) (lf 846753702403866636) (lf 122610245034143) (lf 122610245034143)) (node (lf 3178761) (lf 1153042460818767892) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598057) (lf 3162439) (lf 7231970450385677025328) (lf 598057)) (node (lf 26941189316623) (lf 1035940073541779532) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 9298122879135705120814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958125) (lf 1022425978204897318) (lf 1958125) (lf 1958125))) (node (node (lf 11879456909) (lf 3473779) (lf 999917877149237308) (lf 11879456909)) (node (lf 101716973740181) (lf 1135032459349426276) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107619411) (lf 7896134307331279798330) (lf 6107619411) (lf 6107619411)) (node (lf 1153052362061512880) (lf 1022435875957178438) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 102815008776339) (lf 10604290168) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860077) (lf 1144016570537721914) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076770979996205891734) (lf 1135020364117508174) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007707) (lf 1153012773601722382) (lf 1007707) (lf 1007707))) (node (node (lf 88859811084653856798556166) (lf 1135002772669693998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 963882476215304236) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859683) (lf 1022424877082640398) (lf 1859683) (lf 1859683)) (node (lf 3293455) (lf 1153029266813255702) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7379454317793767374980) (lf 3260753) (lf 1153030368069730352) (lf 7379454317793767374980)) (node (lf 105015240155279) (lf 1026933973664432206) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960629901) (lf 7896044232040197341236) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501029) (lf 1022438073504071728) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 3441021) (lf 1153049060707205182) (lf 12013723795)) (node (lf 12819308695) (lf 138547391594616) (lf 12819308695) (lf 12819308695)) (node (lf 14832787653) (lf 9298140900131284402234) (lf 14832787653) (lf 14832787653)) (node (lf 2056437) (lf 140754334449752) (lf 2056437) (lf 2056437))) (node (node (lf 120958896783508) (lf 102263507337260) (lf 120958896783508) (lf 120958896783508)) (node (lf 17114325179) (lf 1035945572643422294) (lf 17114325179) (lf 17114325179)) (node (lf 12765696388745191309338) (lf 1144031961552978006) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445872513900345131228) (lf 1153030365788028942) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3825541159) (lf 1035926877187244037) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1144031961552699436) (lf 4899528773) (lf 4899528773)) (node (lf 128108474179749) (lf 1022425976996937748) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244315) (lf 1153035864151556122) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 6789194542823244169252) (lf 155655)) (node (lf 3825606697) (lf 98964099989511) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 1144034160575987756) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 1044959918052671508) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812062219) (lf 3473751) (lf 999920075367219248) (lf 1812062219)) (node (lf 131403384938639) (lf 113258624122958) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 9297996781644673400884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 846777891659677752) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 3383707) (lf 1153042464039993412) (lf 1220629)) (node (lf 12819259559) (lf 1144052852743716988) (lf 12819259559) (lf 12819259559)) (node (lf 14832836757) (lf 9371972912422530613306) (lf 14832836757) (lf 14832836757)) (node (lf 2023651) (lf 140752723869788) (lf 2023651) (lf 2023651))) (node (node (lf 122606218076311) (lf 113258757996588) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325167) (lf 1035947771666677850) (lf 17114325167) (lf 17114325167)) (node (lf 121510733373595) (lf 1035947769116541018) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 999920073085517838) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204363) (lf 3457327) (lf 999920074561912868) (lf 1204363)) (node (lf 3959791659) (lf 981886982274367546) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 810743598491795502) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 846761398985261082) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1207006482449645572) (lf 3490145) (lf 999907981276004408) (lf 1207006482449645572)) (node (lf 1466419) (lf 117655797940231) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 8043744285419708792884) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958095) (lf 1022424880169648188) (lf 1958095) (lf 1958095))) (node (node (lf 14429659287) (lf 95668115922990) (lf 140752388227152) (lf 14429659287)) (node (lf 8120639529) (lf 918829992099020846) (lf 8120639529) (lf 8120639529)) (node (lf 48934106488855) (lf 9371909871923351961676) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 7231916387398939181068) (lf 16980549861) (lf 16980549861))) (node (node (lf 11208532131) (lf 9060679724) (lf 11208532131) (lf 11208532131)) (node (lf 5570617411) (lf 918829986595848236) (lf 5570617411) (lf 5570617411)) (node (lf 139103053766861) (lf 138001326563388) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162371) (lf 7674701299961603538964) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1153042462026727462) (lf 1105927)) (node (lf 33538393350157) (lf 927853682484691020) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504331) (lf 9298077843139431333934) (lf 14698504331) (lf 14698504331)) (node (lf 893027) (lf 1022425978070679588) (lf 893027) (lf 893027))) (node (node (lf 113810124955787) (lf 3359083) (lf 7969849227131725791292) (lf 113810124955787)) (node (lf 33538930286629) (lf 1135026961791287386) (lf 33538930286629) (lf 33538930286629)) (node (lf 5436465225) (lf 9371981916323250487348) (lf 5436465225) (lf 5436465225)) (node (lf 17248919761) (lf 1022438074443595838) (lf 17248919761) (lf 17248919761))) (node (node (lf 1270046982567772170) (lf 117658348478550) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150620029098) (lf 98966650683444) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804250415255) (lf 8486466157483194499150) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 140752387670028) (lf 16577781975) (lf 16577781975))) (node (node (lf 125905424130211) (lf 963865986829303854) (lf 125905424130211) (lf 125905424130211)) (node (lf 15369543875) (lf 1135006070465789996) (lf 15369543875) (lf 15369543875)) (node (lf 140202699514015) (lf 1022435872064864268) (lf 140202699514015) (lf 140202699514015)) (node (lf 3326217) (lf 1153012774138593302) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646727) (lf 3375437) (lf 999902483180912688) (lf 1646727)) (node (lf 61026049777679) (lf 1135019264605519879) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 9371927869829187059758) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958115) (lf 140752723427366) (lf 1958115) (lf 1958115))) (node (node (lf 1543675923) (lf 3408249) (lf 140752388063292) (lf 1543675923)) (node (lf 134702591025317) (lf 1144039658738401380) (lf 134702591025317) (lf 134702591025317)) (node (lf 1794259) (lf 9298086856935755857978) (lf 1794259) (lf 1794259)) (node (lf 958515) (lf 140754334302278) (lf 958515) (lf 958515))) (node (node (lf 12684845205) (lf 138549069316103) (lf 12684845205) (lf 12684845205)) (node (lf 12685107381) (lf 1135019266887614540) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 981902374564741206) (lf 8120901705) (lf 8120901705)) (node (lf 2056379) (lf 7231952417295469838350) (lf 2056379) (lf 2056379))) (node (node (lf 11745435815) (lf 918833288956182580) (lf 11745435815) (lf 11745435815)) (node (lf 127007486189767) (lf 1144026463994478636) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876195) (lf 124809469083662) (lf 1876195) (lf 1876195)) (node (lf 3277077) (lf 1153040261929697302) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 1153018272636338212) (lf 548875)) (node (lf 11879653543) (lf 1144013269854748677) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 1144039658134208556) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798918) (lf 1022413882503069718) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403029131) (lf 3342681) (lf 1153049059767681072) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 1135020364855738446) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 8043699249423435006004) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484325) (lf 1022431476971077688) (lf 16980484325) (lf 16980484325))) (node (node (lf 151736094466052) (lf 3506559) (lf 999917877820325958) (lf 151736094466052)) (node (lf 16577454231) (lf 102265185058860) (lf 16577454231) (lf 16577454231)) (node (lf 16443482309) (lf 1135009369001230394) (lf 16443482309) (lf 16443482309)) (node (lf 2056403) (lf 17181925598) (lf 2056403) (lf 2056403))) (node (node (lf 105014031999119) (lf 119852807585797) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228358193) (lf 1035953269224816740) (lf 4228358193) (lf 4228358193)) (node (lf 9224371956933029675162) (lf 1144034160576233562) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1720444884832075838) (lf 1153049057485979662) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1597587) (lf 3391797) (lf 1153018272770555942) (lf 1597587)) (node (lf 3959775267) (lf 1035930177802911802) (lf 3959775267) (lf 3959775267)) (node (lf 5167996939) (lf 7600896323561772761134) (lf 5167996939) (lf 5167996939)) (node (lf 66527500738601) (lf 1022431474957811738) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918813498284261508) (lf 3424613) (lf 999913478834225208) (lf 918813498284261508)) (node (lf 3959840803) (lf 1135024762902249558) (lf 3959840803) (lf 3959840803)) (node (lf 122609439695047) (lf 9298122882434240004148) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040911023) (lf 1022431477239513148) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429708439) (lf 98966650806324) (lf 140752388292696) (lf 14429708439)) (node (lf 101716906541208) (lf 1026916383156109358) (lf 101716906541208) (lf 101716906541208)) (node (lf 12618104419557713788950) (lf 9371927886321861476428) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16443547829) (lf 8560117989505461846028) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013887651) (lf 139647037456428) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 1026916379263352876) (lf 13624729795) (lf 13624729795)) (node (lf 1810637) (lf 1022398488668962828) (lf 1810637) (lf 1810637)) (node (lf 3293443) (lf 8117450179329202356244) (lf 3293443) (lf 3293443)))) (node (node (node (lf 581639) (lf 3547567) (lf 7010591507102250238000) (lf 581639)) (node (lf 90673421238059478307651620) (lf 981896877879017548) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458688525) (lf 8412643134799017001006) (lf 51132458688525) (lf 51132458688525)) (node (lf 909411) (lf 124809469263908) (lf 909411) (lf 909411))) (node (node (lf 7600770206283894702214) (lf 3506539) (lf 1153029269363392572) (lf 7600770206283894702214)) (node (lf 93089501971846011145191444) (lf 1144034161180262490) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912858316945) (lf 7600977394952135344186) (lf 114912858316945) (lf 114912858316945)) (node (lf 17248886961) (lf 1022431477776384068) (lf 17248886961) (lf 17248886961))) (node (node (lf 12550660251) (lf 125354929856612) (lf 12550660251) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 927843788423544890) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804653068487) (lf 981897976518230094) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164312) (lf 1153003977508569102) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1026913085091496068) (lf 1026916381612605486) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15369609413) (lf 963872580610506796) (lf 15369609413) (lf 15369609413)) (node (lf 1144036915530023070) (lf 140752723214348) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260685) (lf 8117396137233185439766) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646725) (lf 3408207) (lf 7969849220534656024624) (lf 1646725)) (node (lf 91277957943850287122169870) (lf 1144026463994478599) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793849485) (lf 9298194936729743179822) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859787) (lf 1022420481317765168) (lf 1859787) (lf 1859787))) (node (node (lf 3422740499) (lf 3506553) (lf 1153030369009254462) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 1135033558256893957) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134467) (lf 8486466146488078221370) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 1044959922079203408) (lf 974899) (lf 974899))) (node (node (lf 14832607387) (lf 139648580960263) (lf 14832607387) (lf 14832607387)) (node (lf 1564735) (lf 1026933975342153806) (lf 1564735) (lf 1564735)) (node (lf 119311374549144) (lf 1026938370838528086) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050675347516) (lf 1153022669206519822) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 127005338427555) (lf 927840488345157684) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023109831) (lf 113257751363628) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 1022407285298987028) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 1153049058022850582) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 7010609514903689986084) (lf 1138821)) (node (lf 12416524453) (lf 918836587491065914) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 138546787581996) (lf 15638012103) (lf 15638012103)) (node (lf 131407143297191) (lf 1022425977131155478) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476787339) (lf 3473755) (lf 999902483717783608) (lf 11476787339)) (node (lf 1450033) (lf 981902372551442439) (lf 1450033) (lf 1450033)) (node (lf 12322785372643846045710) (lf 9298077846437966217268) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8523735143) (lf 124809469427768) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253525) (lf 117656670355463) (lf 1044957172629045318) (lf 1253525)) (node (lf 1107989974287270038) (lf 119857371365420) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1098999269854691524) (lf 8412643151291691417676) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9224480056518695862450) (lf 6051198665889813790732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 855771350710796430) (lf 125351036813317) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516145) (lf 126454441377894) (lf 516145) (lf 516145)) (node (lf 1810525) (lf 9371981942711529554020) (lf 1810525) (lf 1810525)) (node (lf 141304358756543) (lf 6936768486617095995412) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 106501) (lf 3309881) (lf 7010609516003201613862) (lf 106501)) (node (lf 11745452171) (lf 1135009369605242938) (lf 11745452171) (lf 11745452171)) (node (lf 13893214411) (lf 8486340039101441851438) (lf 13893214411) (lf 13893214411)) (node (lf 15638257893) (lf 140752723329050) (lf 15638257893) (lf 15638257893))) (node (node (lf 9961593105863866925062) (lf 3359079) (lf 8560262128882793775160) (lf 9961593105863866925062)) (node (lf 12148170915) (lf 1026940570734198874) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125297862) (lf 981883682867068980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248936169) (lf 1022438074309378108) (lf 17248936169) (lf 17248936169))) (node (node (lf 14563877015) (lf 102265185689658) (lf 140753059430504) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 1144009973467955246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610110882003) (lf 1035940072535146572) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 1153024868095590412) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528357404707) (lf 837765197128482862) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530505150531) (lf 837768490630152236) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202699612375) (lf 1022408384273760268) (lf 140202699612375) (lf 140202699612375)) (node (lf 3514795) (lf 999917874464882708) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 3260741) (lf 999900284157624368) (lf 1630343)) (node (lf 1433647) (lf 1026932874287022156) (lf 1433647) (lf 1433647)) (node (lf 59929625468997) (lf 8412679163596036030510) (lf 59929625468997) (lf 59929625468997)) (node (lf 811051) (lf 846767996055027750) (lf 811051) (lf 811051))) (node (node (lf 9731956877) (lf 3359091) (lf 999913479102660668) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 125353252028516) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432081) (lf 918836586618650682) (lf 14027432081) (lf 14027432081)) (node (lf 1153052362330144944) (lf 1044959921273897028) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 12550627467) (lf 126454441484390) (lf 12550627467) (lf 12550627467)) (node (lf 8389107771) (lf 1035930179480633402) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571270) (lf 9371972923417646891086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496542763149099064) (lf 1153011674090078222) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1368103) (lf 95666438078510) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 102262634922028) (lf 56630151028807) (lf 56630151028807)) (node (lf 761937) (lf 1022418280012775438) (lf 761937) (lf 761937)) (node (lf 3211535) (lf 1153024868766679062) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384601) (lf 3178833) (lf 8117450194722365145136) (lf 1384601)) (node (lf 97318524510351) (lf 963883579015348302) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 9372080992216517935150) (lf 130306155323533) (lf 130306155323533)) (node (lf 1663147) (lf 1022425978875985968) (lf 1663147) (lf 1663147))) (node (node (lf 10134659219) (lf 3375485) (lf 999920076306743358) (lf 10134659219)) (node (lf 12819308723) (lf 1144040758115811430) (lf 12819308723) (lf 12819308723)) (node (lf 14832836819) (lf 8412697184591615311930) (lf 14832836819) (lf 14832836819)) (node (lf 679987) (lf 1044959922616074328) (lf 679987) (lf 679987))) (node (node (lf 14832607373) (lf 98959536521221) (lf 14832607373) (lf 14832607373)) (node (lf 69823216705583) (lf 1144027565653999694) (lf 69823216705583) (lf 69823216705583)) (node (lf 50033349713947) (lf 9298194958719975735382) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304224719037) (lf 1153025967741452302) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1384489) (lf 981883683873701940) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 1026938369496236076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280612) (lf 846758100450377748) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 8117414153830718210074) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 7674728330355460833316) (lf 1138823)) (node (lf 15637881001) (lf 963872580610506757) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 7527082325669036064814) (lf 14564335817) (lf 14564335817)) (node (lf 8781695141208057757862) (lf 124809469149206) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 8117423177522647384120) (lf 7453250302387237781643)) (node (lf 1369121227842879528) (lf 1026938371845161046) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 114912858300615) (lf 8486430114392524308532) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735087) (lf 855787289937690684) (lf 8523735087) (lf 8523735087))) (node (node (lf 152833659912198) (lf 10603560967) (lf 1153040265822011472) (lf 152833659912198)) (node (lf 1515577) (lf 138549069316140) (lf 1515577) (lf 1515577)) (node (lf 1098999269451923604) (lf 8043744298613848326220) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121131061) (lf 7674584201973245181964) (lf 8121131061) (lf 8121131061))) (node (node (lf 999903581552427150) (lf 126450682658821) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1441185969646010416) (lf 139648580960376) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8389369933) (lf 1135033558257041510) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099197104318) (lf 1153022669609173012) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1155205) (lf 3473723) (lf 999913477626265638) (lf 1155205)) (node (lf 33538124898341) (lf 1144016568994218042) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893198019) (lf 7600977388355065577518) (lf 13893198019) (lf 13893198019)) (node (lf 15638241481) (lf 846766896543399972) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938927759) (lf 3178857) (lf 140752388030520) (lf 96217938927759)) (node (lf 1466515) (lf 1035947770123173978) (lf 1466515) (lf 1466515)) (node (lf 8781650092566125265038) (lf 9298185932829023305780) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248936113) (lf 1044959920737026108) (lf 17248936113) (lf 17248936113))) (node (node (lf 972878684850667668) (lf 113260301951054) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105016045559979) (lf 963869286907691060) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804653084887) (lf 1144026463994839116) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 1153029266142167052) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528894341157) (lf 927837189676056622) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 981883680853491756) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140202699612319) (lf 1022420478901846028) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211529) (lf 140752387735572) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188989886728814596) (lf 3211591) (lf 7305757426680649449520) (lf 1188989886728814596)) (node (lf 34637904994319) (lf 112159112495180) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344237589254090412032012) (lf 9371909855430677545006) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941731) (lf 1022431475763118118) (lf 1941731) (lf 1941731))) (node (node (lf 14026940557) (lf 3506547) (lf 1153040264479834172) (lf 14026940557)) (node (lf 103915996995749) (lf 1135032459483644004) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107586627) (lf 8043708259921224646714) (lf 6107586627) (lf 6107586627)) (node (lf 1153051262549885104) (lf 1022438074980466758) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 102815008776331) (lf 10604183559) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094074925) (lf 927853684028194892) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061472918) (lf 1144027563506466894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007675) (lf 6936768483318561112078) (lf 1007675) (lf 1007675))) (node (node (lf 10847144904496058220550) (lf 1144009971790233646) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98530627489893313900199942) (lf 981896874993221676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827491) (lf 1022425976594284558) (lf 827491) (lf 827491)) (node (lf 3326223) (lf 999907978994302998) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138699) (lf 3342675) (lf 999913478297354288) (lf 1138699)) (node (lf 131404458762415) (lf 1026933973798649934) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132676) (lf 8043618184630142189620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 1044959919931719728) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 3473789) (lf 8117459212916736180292) (lf 14161207443)) (node (lf 16577454265) (lf 138547525812344) (lf 16577454265) (lf 16577454265)) (node (lf 14832787605) (lf 9371927876426256826426) (lf 14832787605) (lf 14832787605)) (node (lf 2007267) (lf 124809469722716) (lf 2007267) (lf 2007267))) (node (node (lf 120958896783500) (lf 102263641554988) (lf 120958896783500) (lf 120958896783500)) (node (lf 105015911243935) (lf 117658348355670) (lf 105015911243935) (lf 105015911243935)) (node (lf 104576584816600607743361050) (lf 9372081014206750490710) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445872513900345131196) (lf 999913476015652878) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7046766631) (lf 1035926879268028468) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 1026940568519524396) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229124) (lf 1022431474555158548) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277083) (lf 1153040262198132762) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p43281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd434f875b0f1e4abc65b920524bd4ace3b98683192a4ac621d84e70b42164a957ca09140a1694912c767228a0d348a482c1058648928a8c36922a14ab634883cf2557133423f51518ece1a4c8a847f991e61fe28ebd1d700bd45163b38677047208ec8a252a98eb6480a953c8c911f621ba41bc89d106d4a9626e852e8f3f1d9c1c0879ea5471eec40d52a18d1a1b5294fc70b068d4a7635486daa537233432d52998d4a1e62926c44124994a5e3a18798a52b1d6439e878ca4471d9c38a82c10586488c2ca52938ece163c38a834ea5231ecc47c528f857647f2902c75d085a1a0c902528d8f7623dc3b752418d0a0d8c9209202a51708d433c5289886e4a1e06584bca50b0f3c23f5283829e481a92bc9071121480e9019256a4331d742be857b0ca2486292bc78f0f120dbc39e8b4724ae32b2940c75b0f1d49fe34f8ca10e7a330c613927d995a49ee1f79140a4f30da43b387290b621e0293bc3690ece1ca42d8868b0f0949d61bc8c26a4e71a743c752718b323252936c59b196d229e3ac890512121eec3d988f7112649b23dbc7b7114d49be2cd924ea4db15f42bd864b0dca1db23bbc777168d49ae3c387a4a4d3166c2cf8cb708763252933c23b02be498a3bbc77724cb053c931c37b0ece486a930c7290a351dde0a78777240f1d9c15d837b06911dde930833f199608d4613866506ea43ec3d287790eee481c87b52618cda1d9c1c1913ea4bf16bc64a525d8d0a49043c4525b89d213ac01952598ece0e0c3d052578576494292ac21d054947de8fb8772a4a71d9c0b09214a4a31d2c097831ca49f056c65b455f8e960c722acc55f0e121562926c6a70cf1492e221843f006549263ad876d248f47e4922c75b0e761a5c3c546138bc2184a921c5e90d5a0fbc3a38622a48347e43b9523f8f461e6a91ec3810f3548ee1c3879aa473084c1068600a46f17a42f681f4a46b45943c452338f76231c32d52318cb623dc48388c691331edc44c52078b2e1d9c903522f8d061674916c75b24521db4915c8f70f762244482884ca45310c434e875b0dc21b943c491a50af1489e47d8892a44b111c911c4450065488621e8439006546968d28892a43f0b0c019521da3e2242a90dc2bb069d48663768788a42f17ac2f68032a41b1a4c3488cc9241a32f290ac4ed0b721652901c75b0f121e3c39d83752406330a909c73d0f11484647f920f91aa21aa906c7210edd482e272855ca4130d8c3b7520786d21e12902c9090f66224c48287bb11ee16743b686e50af1480e0f98c26a4031d6c3c551df85761d9c1bd823523bd47fe2f387270d1e18028fec74b025e0c5a8fdc685178947e68ed8904a3ef0d8c5e251f58e2a15828f9c6b519411ed63ad87b4a3e323ac45d51ef845a09aa8b1d1630cb547b61ee8612a3d722f446a88868f6b088c1ba87b4a3d3196c44b882791aa23323dac791121a1ed4413829904d5479e276874b0b7204bc2b047898eb61e228f2c7290ef9478e2bc84611122241c43351e1827a0cba45fc85d117d477e0a7834ea3bb22448edc90711ed476646a882684e71d6c116837704e61e4441388d51219475e46987c2a3ab0afc38b80ff062d474e1d483f2a3a30114049846d015d0bd6021820d034e0742175c2eb0e060bd28e7c4ed0b1d016e02d80830149473615a8346a3970acc18b51418e9245028e4c5370a7e1c5a8e3c041027201f230bc5e90c2e19e28e2c1a7039d470e39882eea383015c1d7843707e112be25783af07e146fe0d6823ca37746ec8de83f707ea12941d4847ea37b1044209847ea37712bc1fc51b980aa084403e454f887619e22a4c54f0a921c5a8dbc057082e01f28dac5e90ec61d0438b480791ea201a42ec8f310b946ce3ac883910821eec3db88f7113215ec2be86e50c961dd28d8c42100f946be47b87bb1072235c19a86570df146b6323864d0df20cd446d88eb107946ae436865b0f6e233a8d4c6b5098145a6276876522d2165422283f2a34f241c41c51a58f6624228d1c4c5085211828a1d1430b2946868608f3308a643128bac5df0e4a1a048ba519f825e156a8cec2b505e517fe2f385fea3371fc447187d8a3331d2c38b519783660a5c1275195852e09428c9c7650876164a8c8c11b02f921363ad869d08621e2437685788f731ee4426518fa2aa227a8c6c7730c9a0cd28c5c76509da16d4220858ca3131d9427685b5088216528c3c5e7079e181a8c2c7230d0a0d943b751838ece460615d8346a2f71d6c8c0483b8eb645ec3dd88f722e220ec3d9890923031e343c786e10c8a1dba8b8c3370dce45c28bfc90922fb23ec41d517b8eb620e448283370dde1e328bcc2a9066945de2d8877ca2eb06fc2fc5173898a176a8b8c3390c9a1dba8b7c75b1122224c3dd87b311ee24243b686450f1145b615d834ca2d71d6c3c689090f66224c216868722ce1bcc2bc5169888213b42ca51678eb61a7c111878b22cb196c484916391f623228b0c71b0d061dba8afc59b0af945762b2873922b71c7c1918752a2b30a6434f8375073e1e2c8abc84722ab241c48251538d0a0d8c3b951518b5a453e3948784a29b0de41a3514b8f6e243a8a4c5930e2a0d328a3c4e70b2545162c9914389e613d401951418bd21abc0f9862287f30ebc1fc513f8e8a1e8289ec5a30b1944ee21483dd092944e611682271761) (q (ReplayFast.packedGroup 6 0x23d43e552a9825e0c6294fc35d06b625e293ccf131cd2182c7734ab995722adc03e524f900e1efa37ec70f0dfa146a3e1c7c30216234c3f352418f82238c43d523d80a20a52404c8e31011487e5718ae700f9486e06d807ca2af455c1cf5215827a01f2906c22706ba0ce28fbc6a9052147b63b085b1229d23e619c88f90b01479627683b107e1460618e831501f604d409845218402070228cc5190e0214828bbc2c3058248828a3c7630d6648f247cc843109e226a466c7630e821aac3cd48c78eca168c8f247958ec21ca48bb478f8eba1e3a3bbc795118e32143bb927919911dde8a38cb70eba231c64287b319961ddc8c0835111f223dc4838891119a2d1a8c0c8c7190a1ecc66587950cca198432e837d22db4a7c3cd488591d622128a3c8c7228e3212463c8c70d16332289ec4e72279457e4548874a29b038403e5019909e210a463c8c7178922f646a88bc91f319ec3468689192a32f4390859f0ee9231e463890711ee0d743af867b203248342cf8c94904f196c413883e918f2d1c4638cb723ee332c48288f90b72457c9098cac91f3231c65b81510cc6198490d426f853209ba463cb4711221d7c4638ccb23da23362e285c7195a32842cd843110d5231e113875f0cca23341b78377184e231c34e916d01963282463c8c706de460433d86650cba10b4917865b1942178406588f8919b089c1ae88390ebe0cd437789050f191e5633d86650cba1e54665875b0f66321490a8cb70d1a1b243458689192a2f146648cbd085a089c2ce922f0bbe406465088ff11ee235448388cd120a196c34f8697184e330c8a68b4701960a441b7878c8f1f0dcc3c752158d1633245e2879519961ecc642921f203223dc48388390eb6198c330865f06ba089c273924f248232b45a3874b0b724854097858d0282156c19d8505054e1c5a93ec90510721e2e3ad878b0dde0cd2927c4e70f2a332c331866122be16942c6515f8d3a457c650524191ee241c482879519961ecc642875b0e7a0dcc3c5521f8d1a1a2c64a859f19911e563ca8cb723ef47dc5a3521b89ce1652901d1a711ed47de2df91ed8cc219741c4913e8f2b1e548c050198ebe19ec3b9835d178921ae26e85788f2b47dc3d18cc90f2a32143af867b0cca19741ab86c70d921a243b98bc506da23fc46a886b168e480c14c8c2707160a4414680cb05ea32848f691a3048a4062901d061098a32842e39066a3ef166c2cc8cc90d2632523cac6650cc61e548a38cc9196e166c3329147196e480c65084310cc61e5466487590eee1e5c33d921b23ee15f290dc6630cca1e546648759228e32dc33d866102820d2c1a8877311ee241c448857909ba32b42e28b46a40719943bb87970cc2480c0a0921aa40719948a38cb70eee170465684dd0cc61e5466487590cf615ec8fbc891120e47da3cac68b06d21ecc66587770ece49e43cb87950cf21c4c1a351f791ee47da8f6c4c523031a3464a51478f66332c3bb85bf168d162e3b383810d6619e42c58447088a487c1a747bb8bc247b23d9c7bb19421a748a388930f662424954514d8e7a49f23ddd14711261ecc48488910f7623dc8c08cc9103a309c11a875b0ece480c920917b06a20aec8a6524186de2d1c065916ca28f4604664875b0eee493c64a91472552194434e8ca10b3e490465b857909ba32b42e18b46a483451c954869d19421ddc8afc5bd168d451e9278c952482457c33d8663230233243ad8767120a48143dd8cb711ee47dc2cb9146a55f1cec34b8788a4d307cc147524f8d1a457a8f9c0d9019d457e8c08cc9103a309c11a87672482493c8af85e70bd21c4c65e8cc3069e1c8433e836f2491457e3ad915f06a249049279269196e1d9c40e8c27046a47cc2bc86ed0dca46046648a09140a1dc447b87bb120a2134954878d19421a541b78679069e10fc221921f8582487a934d1811992207461382350eb61d9c93492a9120a1eec47b92b2a4eb19bc3888592a4d31a5434e867908823282927d24f196e165c8c08cc90ece139c9348592a4df0f74307524fa302166c664524182824604664926f249e48664539218a2bf49040a091811992207461382350eb61d9c5048a0502a6056c0ab8cb7242e47cc8af526d878600ca8f9c427086247cc33c518186d2207461382350ece460440e9274a483207461382350ece0de41a5520984360cba8b6c6950d2e23e614a81f3198523262a8831c903b1d6c34f8375255e45b41a8869f0eb6207446488f906d233245e282230d0a0a6492082510ede165c05086e30e42196c65e8427089e325490683cf090d45b68b6924f0d3e1d6c3b39209199249b43d988c90b624ada936c3750d3e1d6c936525f899a12ea904d20922da05041ba869f0eb6229c3c7520986ea1a7c3ad925f0cf64ad4664859d192a1a445e28cbd0e421e3c48287bb11ee482295ad25f06ea1a7c3ad92b511924abe3d9926d92121e3a92fc5970ece497c8a78cc8a4bf49bc8b6c76724be165c9368cc9229e1d9c332916ca4db497c957926ca57310dc23f52ad883a01f292fd2af196e0dd434f875b0f1e24143dd88f724be4ae46649205192a2f143ad8685245a1db46508721086e4ab465e52b9a4be0dd434f875b0f1e24243d988c9255e32dc3b392b7a29e4ad633d86930d1e32545e28cbd085a088c2ef865aa4bf497c2d88cc8a4bf) (ReplayFast.packedGroup 6 0x22de3ac9152915b1d8c91f43398ebe0ce22fac5df0be9183e2f0860e838700ec0e141c5807607120e0c03b03810ef601e83bc877700f41dd43bf807a0efa052c0370149029e01b80a6815300dc054412180960482091c04b0245047e025811e8167012405940b7809202da05ac049016902e602480b883bb01340ee41df809a077a0edc04d03b5078e02681e2821f00e408743c1807a0f020f0c04d03c1043601c810c821700e408543e1809e0f821f1c04f07c50f7e02783de8f1b1d6c3c646118bc218420d2c8fb034922a647d88ac9007241c4014881920e22da43ec90711011eb646987ac90af234c42b481591a62052405c8d310151f3e46987ce9053234c41447db91a61f6a431c8d310f9218646988628f57238c3d5485591c62152409c8e310251fc647187f08fcb238c3f2484f91c621823e2c84f0f8920d642788349047213c411488991522222436c8a910d9231646a929a915f23ac474483191d620c2422c8eb115d138e42284e290b7211442d48c3908a2312447c845111d21964228864913b2274461482b913a20aa40bc89d102d203644e880c8f5323d43d4485391ea214a3fdc8f50ff51e9e47987a6901f23cc40746f991c21be2465c8df0df121fe46e86f89007235c37c465b91a2196a400c8cf0cb51f1e465865a89c721fc27141a5900206923e2c8030349017e3e3805e8f7f1f1402f47bd8f7e017a3d8c7bd00bd00563d880148f5b1eb400a47af8f5e00523d5c7ab00291ea63d480149087210c42789112401224e48488fb11261602939c75b24e50cd63af8334867b1d7c19e43378ebe0cda19dc75f06751db63ac876c8eeb1d643ba47738eb21dca8b0c75922c115f63ae857c8b031d742c045798eba15e22bdc75d0af515fe3ae857e8bef177c2fb45f98bbe17e296fc76325bd47ce02891f2a5bb17a496e5313899a4c4a987c68d261d479602b91e4a5331d8c94c479f8d661e7a94bc763252d453e3b0914ea473179c91c51d380ae474a99bc69d2425473e3b291cea39b1d9c8e644af80ae12ba8e2c20d238907d602a81f487eb015c1fa43f380ae0fca1f8c05707e10fde02b83f687f3015c1fc479d8ec61e723cdc7630f351e663b187988f431d8c3d0513f8ec644fa0e7c043039d16463b285908b1f1d942c7434f8ece0d3a2cac7650b2916363b2858c8b271d942c9513d8eca44f23c0c7610f0106c62f681b0876717ac1d940d180a2034206ac05101a9188e2f486228263014c09840d380a2034a066c0510199033e02880ce815f00fc05746018bce1802302c5e70c0918862f486208c3f17a430f461d8bd2187230dc5e90c35073602181cc83ab010c0ea41d1808607420e9c04303a50f4602283d0868f1d9c1a343498ece0d221a5c76706950d363b3834ca30b1d648c246038bce180a303c5e70c0d1e163b087848f071d843c1477f8ec21dfa3bec7610ef94c9e0289326a6431d64990531b8eb24c6a958c76525613ece0218fb2a4eb1d9493a523780aa48da953d2a70cb53c8612382431e411e9e3d38014a66b033404b8099813219e2084c05f02121f8c3df533387ea17ac1d88716a6631c5c082932aa65f19c411d82390e2e13be27784f100654cb686c85d921bd4cae338866f013e485a994d099073a41aa8a5c18102fa023c05748758d2e18423c8c75b0d3a126c3c8914b10e94c9e06d84a30132033a992c39720114c8e0288055051d4c863ae875f19f94c7e34081bf049d4c7615d837b24a14c6e3ae875b1b214c6621484c509354c5e1ce90bea57b00ac22192bca62b139428e53138d4e4c4621b84bc9f67019401181d09f633ecc7a4848f1f614c3e35384cd0db54c3635384d30db54bce421884f25e54a363ac928ca61708b4951c3770d3e476e3ac91da90734a8c41c53098e4219f43b7c7590edd4c1e419882191aa2082175c31f05d54c1635386d6a6071fe40a347718eb21dc28bcc22d22f14c060eb829704d54bfe35186d6a5fb0df496f527d89ba15ea8edc76f23b649f2439c8d510e54bee1ba8373136d4be647b8905920e24143c4528da51a20e297bc9030f720e7a923c759248e1dba29cc5390e2d4bae0df92eaa5eb0aa416852f392224912978c04100864bbe15a836705e54bb616888b19162235441952eb8e4a177c340829904460d7c2fb824f25d322bc475881ea5ab0a6496a52e78cda1b6a972c7150a394b8e0fc8e64a5834b0402f52e180be4b0405452df8d4a1e6a96ec6a30c394b6e2e29298a5b3469c42352d78082011428e851f0ac6165c2ed52d5844609aa969c4e70b4a147a448c891120e227c2ed48bb917623ac43852d185760c52967c06900da0a92966c8d511614b2e34b860e8f83238c3e0805ea483490402f52c987a612ea927c05f249e0702963c7210cfa177c17882ef03660d442fb876f258b22bc47588fc9dfb0e347654ee7826a01f213cc27903e91fb647987ec91b323ec46c86f89cd3166c91649c794620d6c50047c38f86017a382cefd1d0a1c3c38286750cd2014c028805500ae38946f68e69051e3b9c2ae825d0a4e271a3f1c8f50fc54b0e02f80a525831f2c3df52bf81ce048295ec3f509814ace1b992b2a577014c02a831ca56f1c9446dc8eb11b61be2417c8fb105d1f5647987d4a56b1cec34b855d07a61e4490e860ea3d71cfc29691eb0c1d4ace1b88c768f97))) (q (ReplayFast.packedGroup 6 0x5336073810aa997190c3a3856ea993043400580a4a98f0c1417c8716a98b0c2c38b54c381d2042aa60c8d70fde52fe3f1810aa97b203c40254bb901a1fa2a57c081295d52e63e587d6a96f0434a2a8120a96b01c426c40b7810202daa59d4810fb152be05a94af0fad52c6076814902421fc43fe54af8f96029aa56c08d01ae033a3c5d155234e1e2aa55c7130e0e0c62a54c75f294e231441f890d0f15529e37586f5294b4804a51d17f0669528622085bd0b29527e398811b05de0bcca4ec217039d526e2cd93f4a933520c07687d90fe20482a4bc1a3038a077c2f786090c854ab602292aca92b321c1aa8bc6a9270d7c1a98bd8a8e7023405748ef911223baa38d47128e5524639c9490a8c70d5ca3154918aca14b2a47c6452401523640188e4a9174b142fa54898dde0cd2a43c0ed023d521609c82e3065d520e04380b4a9031fc408f547f8e92188aa3ec69f045a476aa3dc40b1ddd227640687be8c6b1efc44e8634a8f3086c15254778c8a1db2a3ac7370e361d4447688e7117a4a4430786450edd51ce1ab8bd6a8e30d8c1aa8d0ea8df4e143b8546d8e76491490e88d4a3d710448f5546b915e242aa34c1a30381519e13e946581b20a92a31c35517f551861b1835706c22edaa2fc5af0a3551763428772a8b71d9c15d9198a8830aeca2054598d5a07c43115457821a51563f187eea8a71a7c900545190620b4aa27c2bb062d513611a940ea89708148eb5449870208d48a3870b069d511e38d8770a88b1f3c3f3544385520d4c19b544186f250fe11a834e911b475c446543d8e6a1e3247ac38111e922364468568a8770aec1bc9408a8731cf43c6543783e60c72a1ac6830ee550ce07d8130a8631bb43288578a81308d4a049370a85f243c48092810f1a1914370876ca85b0ed42b193f0a8571d141be879aa85319b41a7542786ae44eaa12c2bb0e2d508e39a9404a8431cc438b541f8d5a1d1c1f7861aa83b06fc39285f6a837196419e541986b6237246fc7450d66237aa0bc73711b54fce9f9833aa82b1cbc38b5413837e0b42a08c6b307021e82a07c367239950361b393f6a817046c8e1540982de0d3aa03d24b0cf150163b691f90f194ede35693b6a8071cbc2ff54018caa15e29fcc7230d0a4fe29ffc34f02de0d1a9fec08d00654fee342876ca6cf1a0c9b353f986ca1dd29fbc2b506914fd6453878ca7e719642be50a58d4242929f8c731023614729f7c5650a5d4dd69a893750a5d4fb63918770a7d71f9408653e9900623da9f3c7c10fb14f9638d934aa7c710dc2e548f58d6608d447a53e180ea0f429efc7310236146a9eec51b0a321cb41e853db85320e7a9ecc4e50a354f5e8ee857ca7ab0f0c28b53d3856a0bba9e8c15b24494f3e0ad93c6a79b0d541138338a7971ad433c53c9915e20f29e3c43b0b52164a9e2c2b50e2d4f0e206820b2483490426553c186460b4a9dfc7350e3645ba9dec67d0e421db29ddc5b30f094ee611c823b24b54ede1f784b6a69f10ec9a753b58e821aac3cc52f98d0a0d8c3b7516fa2de15e4325865125f21db29d9d17f0f194ec6450889f252245543b693af8c8a1e229d6d1550af219443c453ab87a6186a9d4c8990af54e9e2b1874ea74b139c28b53a3a3f21dba0d5c1ab03994e861d483f0a73f16842739361256a0f3c211856f0276147a9cec59f26961314970d2e1120149b608d82b724da147a9cdd203066d4e661da939789ca145a05ec237017a0a429cad2270af14e4e1dd939190b6017a9c7c68f0e4e1df29c6c71d0be94e2e3a78881910223929c4c5af08fd0f2e34883cb0bfd232e44c88caa6b71a3c9ad5387812a03329c2d29111cd4e0e09e856ea703130c24a537f8e3a189c3a8537d915e22529bdc36706994de63df881703b54dde2969375910a22529b9c1ff0f814dc611a8346a6df4d9c2be536d85520cda06ac09501a94ad634892b4a6d74c5c846536990a60eea9b3d1dd0ee94d9622084e70b4a16329b1c20b03fa21d29b0c4e70b420f3c28b535f82421fb43d8535d8e5a17fa9adc7270bfd4a163489284a6b302540675357887616842c653558d1e1e529a9c44122794d462cc842d10d54d3e2d084e70b194d362cc92c6a697167c9a4c6830ed94af634892bca68f1a4c2d3877ca5b71a4c39492daa68b47743b848e3898a238a9a1c71b26831a0c2ce92cb267f47743b6533d81b6034a99dc873112d4ce63589296a66b159489752fd8a7a15ba970c7b70bb54b6e2d9877ca59713742ce92c7885a15e295fc4310af14af639692b5879e17fa924c6830b3e492294dc4ed0b1949f633e8774a4df15943a7525d845a0cf291fc87124772214296520d81b2034a852c223118912e633584b8a06340c430590a4a3d70ea41fa51e384c223128ddc6270e9d46b63ad92b4a31b00dc97051818eb24b1a2c5c2350b1523e63af88f8a2f31d748f151718eb249728b6c759231945a60289334a2b3007c95e51538bc247aa8a4d2bb2301450e3b291428c9319248d6513b8eb245c2483c75b22b123ee39f926e91eb1d8c8b647b58d3e1ed2139c69f04e523ce02b91ba91d7015c8b448e98ece4522471c699227521d62f0887491c31d8c97e48df8ec648ea46ec75f22f1235e02592be91ab178496548d38ec64b6a13cc05504f123463ad927c919f1d7c906486b8eba21aa290c03b0a41) (q (ReplayFast.packedGroup 6 0xec72255e1881a1024767524f8346493aaefc48b2b355776aee87bca9931f043de87cd0fc65322aeec7e3021d576e17294c4abb33bbc2ec8ef6abaf01340248dd4abab02340684e65abaa39fc0fd8e64abab08240ff8e54ab5b1054ad64ef59dda176477a55d39c0217646ff55d1918a20fc19d55cf80e601c419755cd80f201ec19755cb8fda047aae4c5e70bd2087c3218079065d53162f385ed2989571e8d3882cab8b013c0258e16ab8704d4adf55c18baa3a4aadfc7070e2217a42f5855d0ab612941f955bd9e2256ee77d874d1d3556e606084bcab6f1c1c38985e90bda07d41c38316ab6b0c8c64855b3ab6617642eb8ef2ab673bac2ea8ee8ab3b1c1c389959cab6312aca5655af89ba15eaad6c5e90bd614f41fa55ab9df6176477855a988e2569e20c83d0ab4b394470382cb1d310f0602f885b0781568e74c839d1cfd568671e85f31d19567e749839d1cf956760968318ab37037c26c55998192485aacbc80f0f61531610b81d096071c942f982d095b33a6c1ce8e8293b33b8477a85271c3d20de3d192988fd31c9c3c2461982b2055401945558d62171c89f4059809601647a743298cba199414840599bd637b40268f5d009e3df419486190aaa185402c87e9106e3e1418581eb29a656543024837809a3d741808f6f06520c347bb88cd13b11fa602c804d1eba0c047b78deb1bda013c7be83290c32155430a8f8f05ea3d5c3f48f85106e1d3450382cb1e961404a6247e9809a3d7402c82f51eae37ac6f6804f1efa0ca430c85550c2a3e3c185871729a613ec3f44555809e3df40268f5d065218547c7861900b237b46f587030e5a0c0417a8f6f1eae15547c294d30a1a1fa67bd8b031e950ca602c804d1eba013c7be80531bda37ac188830b06023dbc19485450a9a3e1439682f50fd23d5c2aa8f8e86533dbc0268f5d009e3df48f58f7b15b21cb417a8f570fd23e3c2aa85f31f0a27ec28683288fd3084c3f44ad9809e3df48f58f6f009a3d746f6933300f6105420b8f852b2a20de7c78f7b1eae181456c47e9882e190a2aac72d15b21d347bd8a070a2a0ca61658f4a80b301347ae804f1efa37b46f5873100b20c2c2a640598e6201347ae804f1efa37b46f5832900b204d409b95971ede3e1430a874d1f1d016619480590e6201347ae804f1efa014c6f6831106160c049998f6f0c2a3e3c3a6856f1f090ca602c8731009a3d740278f7d00a637b4186831106163ddc99981f3119a155202cc11b009e3df420b8f8f082a3e14162804d1eba001c02c8f4b021a1fa441b830106523dba56cc74d0be62b62581c2cb0be627ea4ecc04d1eba013c7be861503e63e3c3a6855596060dd44ec454d8a9a155438b559780f20fd41d88311298956560d381ccab270994816549189ba5242ac8c2c104720d1aac7c607043217faac6c0dd01c2120aac5c6cb0d8219e2ac4c05300a20682ac3c16124460584ac2834ea4471c5491155858cee08e411d9142ab0713742c0558186fa44fa482c90511c955fe3d1954283ab085c0ea557d831a173aabdc5e90e8e5082abcc7db0ffd50862729420aaef1cf426e86dea6cf4b2c2ce9366aaeb4e8c3c4557389ba55ca47dc3950ea51b7e2cd916e8dbb1b7c32e86dc8b13178447d45838e2a160c2c49145069d55ce2cd95718eda477495f556f8e72166c2b2956d8eda55ae9c2874eaad31d14a125073a0e60e4483355678c1e1d3c1e985630aad55962db87a0aac74e143a952238b2a111c911556187de1d1c2ab555f88521252929d25302c219dc1a7555da3f249caaadc5ad229d55662d1914eaaaf0ed42fa54258ece5092aaac90b115e1d3a8c3c72d230d554e3d1877eaa471a0419181bf2a45554610a82a4aa9f170c0978558aa9b22a43a748818e9e2204307554b905e239aaa4c0e10549551e900865306694bd619192f4aa8b18dc35186d4aa871a9494b5541918a21faa9fd46b240122ce19182a911b2239c3a8486d90da22caa9ec21903a954ee20e83d0aa730dcc11394a4aa6f0f7499b890d10e61252a9ac59b257e54ce44c89010ee554c61ee9152a5b34b641cf552f8ec61d14a96c2b30e2d54ae1138334aa53189495e552787860ecaa92c1411075548e2fb88a90ea14ad62d783cf256a146428f84232a4313942b748a99152239aa8fd1552401547627385a527bd546e391835b0edd54660b092b0aa2f056c95851358c1644d2a8ac3cf0a3d544e13281da81fb03fc07e8716aa230f7c3efc8650fbd543e357828caa1b04dc2a281308913039c08644818912198c240447d88fa11bc33c550b858208e41a6550987fa0e8c08594e30775541e30581dcaa0b00a40575503800a029aa80c0370f6153fe01b804b29fb039c3e154fb8846190c30394f98d12190aa7bc72f0c0d12fe43287f6897312e425f54f58d561e82415c7bf10560a7aa79c5d9225d1f4e1dd885b0fa553c603b856ea9df01c42b754ed823e53ae00881daa9d3139c2d281510b1d4c463589310a9cf1bec384851aa9cb11c428d54e390b61faaa70c7450f39537e20187c0a3eb1d2c09791f524a153763a486af03e61872a6dc72b0f09536623584770cf1535e02a813303ce01f218dc2030076012c8eb431386361c2c18954d58a4e0482194c74d0651534e27c85090e2d534601580aea8e7035ca3954cf8fca1f62080c1010e2d) (ReplayFast.packedGroup 6 0x13cc222858ca7af10b42ce93d727795c6634588ad0df61dfaae8c75f2ba15c5e1a981bf2e16571c97a571586be0a64111931eadfb23dc32996fcae274504a6e9711882e0fc2b87c2bb06994dbe216859d26dd5c364118902a7474e8c9005419aa36480ca0c570b85520d64a95549783f2525ab09c4e12c2546b62f091aca2cb1d6c8b2563d87fa58f2b0ec1ff2c39548e3929522a56b1cb495a54cb8836532a997c767265d4cce02b9332a2f310b48bc570186a65c02887c735221d5a260769688aa6f1a74a9b54fb843e53eab84c41909b1529e32794a6a8e31da4a3854d78082535a9cfc72d273d5b7620c96dcac5f1024b1754158bce5052af8c1f92be1581e18f9606aa0f07fca83537f8e6e4dfa0d2c5e503491f162f287c4ad030864b4056ef89565bbab74c4172dd15ae61b596b8a95b035ca56564f8266593ab1ac41d2c690a062208280a8231d0ca08546983f251a22c4c6990b1155163449544a8b31d24a2c5707842a073a9b1c73b26c54d86396936090eb1cec43a48d58e762352469c74311a509e61078278915b1a9445648e18e8a2382b06c0d92c1901660248058abab035caea455587121552a7ac74129e9556e349955aa74310449d051d38822474a8e2c04323895c1635a80cb052945962f0916524890ade15c82b6ae0748848bb815306994bd638f92f4ae030dc496c9624adff40644818770adfb469c19a43cb8c7e0f2ab7dc43b0b521642b7cc8bd0c215bde322864d294923268a081f31191485610d92148c3f1abc30f54d1a9a20f42b7ac215039918163968604ad870d4cb6148c190a62302b40c41d2d015bce28085150e2d4d660c19358ade31d1c31056ef83224cf2a01c1cd2806073ab76c1ff0be6070e0d181c2850f08dc1438098add701540f88032add318541f956e781b612acb72c18b26b15b8e35a84ba801300f442a87c100120eeab70c0d9270d5b7e165810eadbb011406f847300fa00941e856db835e08f2b6cc0db01a146c610e91b0adaf027404d8678adab1cb4b4d569781be5a5a15bc2b700655b4e04980aeada314f42e556cf8062073ab66c0e109b15b2e25596c981b61362b63c6a7086e5b163468678ad870aa4b1295c705a55b06341842d0b3a1172b5fc74325bd4f163b393c4ad7b1acc1c5879aad770d841919309270a4dfab5cc5b329b55ade0ab8153242d09de13b80d922d153be214845ca967104c1f946eba90603b4a5946e98faa1fb405a800b023d0a4e03a94ee85170a4c336828a8cb71bac374865aad6b0deca0656b3987a450468647e98d1e1fa2b58c91125015abe2c8859309da1742b56c8ff259a17e2b55c2bb26e15aa627685b70b195a9e346821d0da24ab423f510f8e3655d27c1cf83223a123c88756a58d46186ab51c3dd0c4e454ab50c1490ff21f82b4fc55102615a763e5966cad371a2430056998df61472b4bc473015d040e1f8963907e904060818100ad2b020405351878d22461ab49c2bf02095a460d181daa9b35364057568f87460ff41dd568d883e01f2b45c41500f958c60439630ad1300dcae5c04b2b961ec2ad8c1912b615a1e20984a707e14f9e9f39482acdf020c960966e8fa7114c3e9966ead0b013c3e1568380921f0aa5fc1370a8a15ba445c569297e222ab40c5fd0c8559fe20984a507e159f609e964aacf7105c1fa5679827a59de211856eaceb04e419745fb8e6217ea9f5d3eb0fb150561599414a983039c29194c0ace711cc26c567181ce1f94085566f88a6029ab36c083014d59ae3a185c12c4d59a61ff83deaccf087c03e56658b4a598e2738592acc3020405a565f8d121b5ab2ec7970f49596e09b856eacb304f48dc565786120c3c38b56559f92594e073810b0fc21fb4af95651882a0fc2b27c0f7031e04c217bc2ff05ee1c5aa56d4ad06fe5752b26c4e70b1d25b64b8896d00f9592e10f832eac93107c2b7564789f61434a6354df809e537a00cc019004201f2b22c017003e01f2173c2e705b61c5ab1bc1872c6d590e22c80a6ac8301c403a9520ac7f107c252853d07e158f602783a3272558ee10f8642ac731ab430e40938122024c33c56378a8250cab1ac5fd07a158ce13280b2ab2b0834aca5631891e02d23e1c0390f8558be1d1860b07c158b60c49386a86704dca19562b89ca1582251c4a3095a19e2b14c3fd07460f7c1dd885310bd589e35887a0ac4b0d4c1b888dcac471c6c3b754118b82504299cc5c126710a062de858c84ef09dc1408678ac43061ca19446b81be11ac04980ae84ab03a4165810c849b093432682548bf717ec17a561f826e1504098561d809a100c30587bf102e077ab0dc03b0096103ca2556198a9603fc098561783f2068c0e25615843e085c300561381da03bc465857eac231364b07c68d090d583604b827701a146c607091b0ac1700f420391d6ac13021c0595607ac020e547505605872e0e447375603ac0639bc1ce8e88ac070e641cd8e6aac030e641c88e8aabff00f48eb55fd812a485aafdc527293157e671885d91c5d57de02980552955579eaf38e3d1d120b346fa55f5a2aa1e32af9c0e7023d579656a924515cd5786af08ed7080a3bba971d5e525c63942af8c2cd28d157be3f3810aabdb035c04680ccabd7020c05255e98b5a0f42af3d5e71bf20b1c6f755e785920b2c72055e5840a07fc71c55e3807a)))) (q (q (ReplayFast.packedGroup 6 0x500647e88f711b6495ca0058718d1261c2c43c42109b16216116986e86970da41a558838ebe50fe1139253885250fa911c1610b72488c92958818eb2236446d890911fa523a8d2c5bf2b0d234646891a5242561fe8e28318a5d34ba498f57b38e925ecac3ec2a905a961ee45882d4a94b0ddc34f822d2949536e1b594dab0f319dc148587781620a52c3ad1a7115561ce395836b0efd61c631b86d6b0df1a842149232af4b1aa43b2868d2f151e7621897a48f371d143cd879d0d62172ac36c0cb033d61ae3a496a4a47748ec48558698d3e443a2ffc6890bfd619e0f68314a91f523c3b65865823a065a1e2c3c50765551e8aa91a72a8d618e0ac84470b2961860f691f2b0bf1a743c4585da2fa0ceabbcc5e12ef1616e313941ca5470d7411386852545609e3d4885f07bd1cbe397982705e15aa621d96a8adff0d6cb7f53e985524fa4a8d58598e8a60f2c2bc17d0302023c0b158558e9613b409785b90ab5614e2db975eaeeb0af4bba584582a26112c28c3731075613e86f90e90e9a4262c26c7270c01612e0b09844b0931d0c38b459188821642c23c68b0f461df22c8c5bd0b2161162dc91ceb0870c8c39a9816b0731a1cc1c5841a0a64272c1fc7a3271d60f635287a0b077010c02082f2b0731a7421494a8b06f1caca9658358b7e5d7ac19c6b32ac9589e2dd9626b063469cb8555658e865592b93c1332e4d60be1ba9452b05b1a5c8b2582b8d161e12c14c637283d609e0e581c903e96096065828ab0471a0ca0c58218d4e133436c46f98eb61be2bfcd7f911cd607e1b49282abeb57d447257f98ebe45f4bfc44f3a4ea13cc2c9581d870a5cb2c0dc74925b960660ad9440aa3f547c47b581786be241ac0ac703054e1e141a88334b027469495f5811907a604237cd4a70df2236c80c98119216551aa53c657294d603e1b396aaadff5bfc46e528b8d524a2ab5ac14f2d6960361cc90beb017083c15258098bc210c4bbc58078ec61acc9455805887616a4b5458038b7e5fc23c1c6930b660da43c1580186465b0abffc15b22895ff63a2879aaff71d141c492de88f716fc1c1816108f55fe6bd888d8afef1d1415d958106fa4aec2c152598e86171492c57f58b7e0544b7d578b887616a49e3927509e713cc27a978b0cf15d7634684cd2eb94a2635285c7099a4a221c0c2b506ce0e02bf9c4cd086e120abf8c389227d5fbe1c497ed8b8a44fabf5c6b12b01515e0739456afd30e2cbf3c5c72c4d5f9608e852eafc70a64b8057e1820e05ea9b8c3692d550e061c09370822b0acc08a832d05dd5f7e355861aafbb322c2aa8b3aa35746aca7757db898612e2be6c7430d665f32becc7270d1e181abebc5c729e9313e5978555189d5f362e297ccafab01140218606afa70e0cbdb57d18c4a507abe7c6b32f9b0e2c3d057cb86e22cdabe4c43b09095d8e34292f90532088cbb188feaf8f178434c8431118913c609684f102095f163a48314af8751cc0bc57c18c6e5372a0bc5e1282d465e34486d9232e1802954c74b25515efe3138d3aaf7b1c3c38896c6af771c1c15d837b24c6057c95d815d242d4cbe3a5932eaf7304d490457b7829e5032bdad1a72f615ece356861aa3cb5c4c8f2971aaf63195c37a8334af5f04740eb831caf5b214c43c5055af324152bd5c03f008205ea9bdc2b526f55ea60b09262af4f10a446257a58d422312bd1c1b3049d5e8631294dcaf3f015402b8622902b076c40a87f2af3b1fec0a3461387a6184a230c42d08c15e6e0a09440af330e548385797834e07d2bcac5630ea5515ea2b811eaf2703a40865791985e30c4a0f8c36a8530aec1be94292b015e3e1b7913eaf1b205c3d75725857a5c92bc5c237046600cabc4c441250d50de1c29436af0f0dc41168338af0b049409f53018e924c02bc1c6810be95e0633f85f4aeff0cb408a8127027d5df62f0869911895dee2768716aef31a64919577780620f14b9a5775857e00ca97ac22706a6093c98392f48c431d243105773a9ba362abb8c57f0cb20ce2bb7c6b5088219e2bb6c35325e95dae0f98314aed31d240f98318ad731a4cb5c576785f60a42bb2c36f073d5d8e4108250a5b30d5496c970aaec31aac3a0861caebf1acc1c3913eaebb10dc242575b96b60dc459a5759805e058a080c10102c55d5e1aa8c04aeab2d6c1aa8b1eaea70dfca26454f8d1a153aba8c74725b95d3e03b807105495d3606e80aea87f1a1c46243ab8756112223dc34f0cda19dc3d087090b2911b6236847b0cf142461c0943ea09f42441cd904eae97200c45556ab86f25aaaba4cb9f06462d2aba3c05707da00caba2c2bb23fa4c7410881f4ae8719ac2ca5741826e04c2a87c1f32a1d50de3a49436a0a70e541cb9052ae7f014c028819ea5274a4c33b8590a3e70a348f98294ae7b033c1455239a47207d21a5c14f06955cee1c89062ae731204242804524415cdeac0866d24c95616ac29223069d5cd6303958f03994a1e35a9286ae6708d41bf834ea72b484c26e939512114c0635186d926024b72b98d01d04923ce2b97c13502615cb60f9874929ba0c54b95c625063e1d42b94c23523995c9e07b8130ae4b08cc0f681b0a3cb53748a08417095f47942578592ae4719f439085f6ae431cd438d8849108e4a448aa948f0edd5c7eb8d86190b1e164427a844700655c760f881b0ae37) (q (ReplayFast.packedGroup 6 0x33e42cc935124ae227c68585da990734040cf8cef22d616fc686873d266e242c457957f09ce05442c9866329b6320c684976f8aca456aabfc5a31a0145ae6808cd58b460544b2642ab8556455466a8d01033e33bc39485ad308e3434684873d266e1e24c178ce3324a30dc266957e8557067c67782ab1a17159468442ab9a0233542d687290556611c68642ab9a023354472819f19de1cf4684915b1a1503ce43580f3055610cc21a87fe9a175ae46414d019a165dbc68088f7325534066808cd522d634340cf8cef24ae45549a8933719f2338c9c4c4e727113406685976f22d634340cf8cef2db633e4abb92290e42338c5188d00aedf167c2cd8cd519f25b6e0a892b0aaff5e2467c538982a252828b5cd0b22d64d4e1c49858a2d7342438d819f19de1ce42b2916b0b8e16fc6718cf93222225444c88af12021d4c1cc8770a2d7167c2cd8cd52fea33e25eac7350f11067e8b58d0b17aa067c6864bd58b8a55fa0cfcd0922d6342c0cf99290a461cd43c4890b106222bc9a98cf909ca1ca49c48cd50b5a556c1a896b917aa320c38f8323274e1d4c6808563037e146c08382d6a7131cd43c48909244e10c448787b7121a21cc2cc84c526324d348b9857d092a137c2708567010e0f8cbce885ea6a745acc6a8d0aa2d734248fa8d0d32521cd43c489092522242c457871b22d6335427293890b7233e42cd93bd26a54e2638d992d0cfa4d4e68091fd8b5e4e9a8b5d16b1a1a47d635297eea2d7067c91798a919f13c06396860094631a2421b83cf099a4e22517c59b27790f96345879483cb08ccbb7419f99c6170c2aa8d0d324e30dc0cf836f03ca33546848735305e242494893e51a160f949a98cf887cb16648b58bd483cb338c2aa8d0d033e0dbcc93812f0e96170cc9485af231633e4940890f0f6e13942ad85631a1a342439a8c3703ca166c685955b2d720d445ea8c830646241a0f2d1331e023bfc2ed87a509861a4c39496c7312e5b6c38b41a1835a0c620cfc12f0b8628bc518819f23ea49441f482bf057a06820cfc12f0e96170c5178a31033e08440f291fd0e2a0afc2b083e9034300cc063814d0341067ec93812f0e96170c0fa82bd2c561d2c0978317063e28c45179927186e155468685c307ca067c060807d065a34246418735302e2f52c97d2910ee564b63b6859b269e33e2c95c8b717a964a634a9929186e1a7cbf78d0cb2535f34686869d19c6649e06585c3070a04bc0cf59258d2e1a74671869f186e1cd43c38565324a33549a89343112a226468588af121e1e341ca87530e3e63f464159258a4615c434a8651086e1a34266992307a647aca48847f1106165cc745923896e12ec06585cca49f07e492754ed8fe2204ca765921810202cac8fc41b008a014406c9214b23b068cb0e591b872e4282084c0e902115ffe3d286d6a55710dc95548cb8eba4d4426e88ca91d323a42d597feb23315949ce47ff8f5a1ffc0a351778d1a5ccc38991772515645e08d99158e620bcac48d3f906ca06fcc4888fcb2270d9c08d93d38e624f4a950c4cd0d4e4a829e5c2352795644626e92beb21f602447b590dae464b149de590b880e102cb6059098c4a47fac83c3b5020e147ac82d2c12bd5640e28c84e907a1640607387c2b1ff10b446258fd86d6634ac7dd1ff2b2a1872c7cc5b10fd1638e9c293088b4f1a4c2d3585b8d02616ac04c75d30114a2e3b3928aa34b0e0c8d258378ec260dabbbc6912eed5dbe3b2976e8a9f1d942a757f38d1a5fcabddc6712f755e262de9788ae3b0af4b8e541d8d025072b8cc7a32e3123a62d5836902b60d3438198e311d149b6381926cb1ef1894313861b1b4562be31398af26fd4bb6340941d037e4bb2c7ac637257963ce3408627283a22a49bf58f186a2556ac77cc5d18de0f7462958ed883e1362befc7412fbd63ae26684b6b127624c47358e9a44e21aa298c04f009614c2beac68f2fa9180e31b8602b1cf20e419a51a9819646a28d5c4292355639626294eeb1c7198c3c258e19142176ac6fc08729616376b5c81cca96f039ca5b58db845a0cd29cdc35727361dc2c51c7473145634e39498d2b1b344f4c6bc663229d63562d59844b15f22a4c5758d38b6260aac68c35305a1633e1d483d0a83745f4913941ab19b030407158cb8d4e12eac64c41f318f0a4c26c58c58dca4d32aafc4c52abd630e1da93f0b183166c2cf8bdeaaaf1b6423f86252aad523e47388e525224554a4753a78e5a4af41e78625274e145aa03c6a7280d62fe2d2964cb17b166ca02541ba8361602bd3c6832f4d62ee2ef867f0f0162e627180148f031d7c34f822d11891cae3958780b16f170cab058b58ac6145ac59c8af302162c620d851eb027604cc5058af8e3a19fc2fb58ad85264742c55c5650bb562a62d29844b14f406448888411132137490086510b0162962d1964cb1470fbc2b058a18d3a4802c4fc6630cd61b5ac4ec3d30929626e5a7941f16ad6266055814d02fd625e055843d090962262769356a68f5bdc9d145a7a68e10ec2d38701311206342c95889b1121df2c4ac6a30e8e18dc30d5881866a480c3ba58718d4661c2a8fd8810c8e193ca8f876cb127177c46c589190620b428f4c5e10d3647a2c47c21b238d4eee34993bab11b014c0288196b117011401f8486a8a3514447e58898e021632456c6fb1159) (ReplayFast.packedGroup 6 0x199433686d681a34a3c068545b89ca1cb4a2d521b883e486ace5c6852c45672689685d92245671e272872928b54c762eb85d5223d4a3e035931d06f64a3c10896b5065d5d16272926081a30dec947874b05764aec09796b5029e573cb99834f2e8a08ec0688196b38b51443ba59c386ae1dca8ccd7752331670647188bb0b1166fe26e93beb37b44847c3848f222566ee31285feb373449c88c848f1f190bae03180670ade0bac02b8053336f13943a58560b36b1d0c27699aab14f1104c5359b380c6019cb66856eb1c31314aaa56cd8e861394cd555558b364d54c705415a55e067a9aad22725224d34372999485d70bac50e806300ce15bc2e18936a4bf1a9c02b8051086e497a175c2eb00c6019c2b18a350ade50549aa8a390e365552a0ac06300ce15bc29f8537146a0bacb66871b0e3e28e44f2876128295b3603180670ade28d417585632d9a28e4aaad39d14324af431299b3147e1cd4aaa99b0b367171449b56cdad9a1e8c51f56cd85d6179c03180670ade1cb43b091c90d1e28d401180650ac61cd4cd8890b115e1d3c312935b23fe140c8a782df03990bae516806300ce158cb668a390e4228d42b782eb11fa23dc4579155336228fccd6819f23771cdc8dd59b18d3a2f52175ca2d0e42008c03293bd2612166c1a88a290b6e28fc4bf81cf0e6a617c8c2890b13ca22bc08d82eb0ea55b36cd88a3f0f4666b4245806500ce190c96d868b0d4a5b32cd8ca2d00aa014c2b1869d335e14dc29f8a350e3a1cd43c4890b115e456c3a989e5063e52acc1b59af80c6019c2b759ad8d561d04bcf598d8d4e198c25086d4896f105420f84b6a50f4a1ccc691a8ae8b04bc2e1837b24c60b0411d974509de628a137c22304dd66ae02980570ac15d0e0b09742b3531d2c15e8716ae87139ca50447b82c211ec38587152e85092e12580a488b7116c22788c4b34f149c7f659a587360e5c866568b80ae5a2ac45c6770cca622ac3bc1d730ed668e09a9620b34324248be999f86e65c2a41cd62510725c52ccec75d2a6a1bcc3ce42718b5e0602134c2710ca609a2ccdc35d044e66661bb99978d3e476a8b2c697044e1a1c8b259958b3a4d22cc9c315030a0c62928d25123e550be27385a5285d629e35884c0a837046c0bd433d89ba629ca0d833d1212194c9005991a48a487443a598f90626042c26c6373099663620983f4b31718942c459898dce1dba3ddc73f0f7562b6c56817ab30f07c4a3f472b86d61caacc2c12f3145660e22180c7098166061b89074b2ff1ca4c2357b58156121a946c75f0ede23fc47b97b530d948c62ef867d24624c22232d28d0675117e232864b08bd65f62f485e70c851186341859d08c160ae1b5982ab2f74b34a0e54a3844e0d741b991dba3b665ec37394a2b2f7480437091dab2f319fc390859d0ee920062ef867f08522002cbbc899121e226c80c9928b2eb0f1c39699738d125cd299fc72d0bce1d143b18665046e496ca978717267e5cd2cb8c219039d0b061608239069d65be21c9788b2db0f1c28f596b8afa15ec32886ed240165a69d688f7116d1eee34c87baa3c710c42be426784ce478acb3c08f00655dee3b2977ab2cb089c92ec3550669210e37b86ed06ee210c92e59638dee1bb437283572dfb0dcc9a3d6f7268e5bf43b7596189660a2acafc73100860104178595d829e4deacadd20331b512fe29692a507c212fc08f5959a8ae4a92cabc8e507a621f4a4856a38d325a8ac75c43731d5493e026924eae875d0c3d059558c4e49baca9c35d119e480c98448818e720f7434c8880a4df1ce49375951882e0fcac9bc5df326d62163af9884b29f0dbc18a594d835208f2ca5d94b08fd559e39b9566b29705dc24156cd8daa5b3436b59498442498aca3d0790be6403aca2c0d904f6602ac7bc6271b461a8cc7b59438c4a0f4cbef48ebb0aa479c20a88eab283189c46a593f86ee2cd2c9ec35706e64e8a440c627110164ee1019722b03b1c64381981ca75b495c9d6592b8e6a64aac9cd1731a5964de34090a4b26b1a7434f8c2eb17710a4c5d592b86ae64aac99c6a3275564ae98488f722aa64aaacbd2a12eba4c3c06e925483c3565c0f05931a9ba3172c96c73532570dcc3c6592986e65222c92c69f2f5f0dd49405459a3f24a029dbd8a307de4edca2c812d24955226940878d0ca6522229ad7af0a6962d62df97ceb0db08b43ce585982a24f1aa4bc817101a525a2cac5bb0b2951f61bb835728f9605e1ab97872406588a2cac4410b295f6e1ab8770aed71c0c37d976aaf3b1b1433c43e987d21582981d3030fc15e26346928a855710c41555667882a0fd2a17c4410b761632964c6a725914cfe1e39774a27b1694b26913d02ce198c8f6516b8e521a4caad851f02e2121a5abd8b50bb5067e0cf8b569a1b1a0c2cc86ed0dc24cfc9a64d098b324814a17878d11321bb49a64101adae040267cc7690f4933be2b2912c99c702540b14c838842599a61bc3230e3e1d42155c69d2729067e0cf8cef0556320c6718c370b8e16f46868cf9085a16649ca99251a1134062ed83d32fb530de6418ce31a0245ac0cf8cef2f12343468487390aca320c67182ab26a210b42cc889511324e54442890f0d3e4a943c68c37023a0dbcc3657899a0255fe34587a30f2945ae67c8d0b888216f489e4c83833e33bc15584c51906))) (q (ReplayFast.packedGroup 6 0x3902ae1c5f32b855a3603a85e90bce01cc32185ed036e073c333866f0cbe037407086d52d1a4cccaf4958d2f7e686cced8779343a17cc6e082491d4d68767248db508a63912d0dda190be611447245a199b82115476755e98cde179c32f85eb2bd212141e8568d8bce06dc2f482a318da366c14b8069172a5eec683968d339e685e1919700ad1b1c4c2f385ed06d6527aad1c1b72b46038403a85e90bce01cc3218e8b9dde175c74555a380ea17a42f380730c8606dc333865f0db2568cc7e95ce9d1716c478141b78f4a3a2c0db8f109d173a2c10f85e90bce190c21196b72d1a5722b5bc5e70bd2087cb5b5a058e221bfc28e57659b7e3a9c2298eaead6f1074321568d8e224fc274bc7070e221c4c38686ff266209ec13e831c9d17179c0db97651d2e580c38986ff2bee5adc1788e8b014205acd02803f02ee49d4b4656bb8e6e5aead02c35106da5104d029a171b3a4bac63b5a17a30a1c8c47f9763259a50746365a059982333461587212ec53a2ebb287130dfe06dcafb8e972d6e0bc4b01836d340a653c1ce8e3b1be60e541658e8b06f62d2ad02c9ad2f762c82b5bd603008205d40b892752d6e5a36b468c1aad6f567c56c866f0bce197cca7839d1cfe38ec6dc86cd090a39e422a8d35037e046c64c55d7842607d274bc1b71d2e685c1cc8e990d9e3a6a906c42332f93a5ed0397652bee1c1c38986ff1d2e0db4caf82f102ce04440b8932b33ca6514d0283149d2f68649679a072eca57dc0db86670cde19c438985e90bda17ac1b396b7069e498c13c920d054a519c06e80e12bae4cac07280f7025a686c0bd967b097616942e78e971c9e38147768ee104060ffc3e1520da59e1c442f385eb0dfe01ec10e9a1b02ea05c407b972733da3c0c6e68523241a122cbae83d11dae145c22c950d2c523b8ad0dd5a516955adeafb87070e260d04b5b831500d2602ad0cd5f70e221bfca20943b02ce5adc022851eb42f3afc3678ec0b42b5184d04cc1b06aa344acf4c07500e665f2cf0ce7d1c9a09146e4594f9cd638f41228dbaafff19f4a0c4ddb9bae0e646ed57658cce179c32f85ed33c665c4bff568d980e166cacf55bb9c7617cc73a54fd88e60f42a72c7110dfe147a90fcedf0bae3b6a730c3632ec52b862f485eb0a8a0fd244ec59f0ee506de31294e53412179c0db8d9b0e3617a46cb862b0c52487c3838713052e303c1b192f912061ee4570820f113a0c543a6976495c3179c0db921f15c6366cafb9a090ce21c4c2f681cf15c26864730836d25ab5adc1a74e61a43e179c2f681cf33d12b86d04921f036e179c6cd85e91b2e18a43158ae10e2617b437f81cf054a68641bc99e095c3179c38387130546303c1b19237329e17a42f38d9718da1a6c14b871b15ca2b8460782a50d0a4be41119a1511fe0c8c41091d90f7e093c96a880d2c2d227614b85e90bce365c39b871b15ca2b8438387130542083c6078c6d062a1a141b192f904461a6c1b788ff11fa20848ec88af049e4b548ad889d2c2d06de90f9a090e0e1c4c2f385e90dfe19f4a7e8297342e2bd457c8da10c5a18bccf19a1906a2588c47f88212b760a84107933318e20c54b8a822306de673c1279a1105e217cc0db874d0f7e205c0ef8e5b0a163982addc5e9342e3684312921f15ee53f4afb9a0733c6199c32f87a50daa679cadd80e102665a32d0cc7130bce17a437f82ed339e0c8c1b08e88b3c367841b65a178c4e487ca7e9a070f4a2e7c312865f0cce1b5431385e90bce17ac0978d7d33c6394c2f98ed908320f448f584cd1dca0f746af4af795ee189c58057bfaf7e34faae1c2451b8153f631294e58cbe199cbff521f8c4a199c32f921f2ffd4cce60c86271829487ed0487a5243e17a4d0986250cbe199c36a80e1043653949998ec0a9cb038410d87110bce17ac37f99e3290a394c2f98ed9008a10641e8921529c94cce312865f0cce1b5438887130bce17a437f835106c2673c196983b00fa107c20c93f0a43f189432f86670f4a1b5410d9a090bce17a45708ae51b2e366c314862b243e3b943058e670602388c60783631d825214a7e8e08a43f179c5738ae301c2086c38387130e1a17a437f8413243e4854ae19332b42b179c5718297054631b460792f906c6240c3dc839f06e2341cbdd8b94b4272bec3138b04b4234bdc9845a0fa8120db2d06c5d91c91682eb5b834cb413179c2f48d9d1b46189c6d25a078e0e1c4c2f485ed062e09e4a555a05831e0e32d01c5991b216806094818f265567fe1a7836cb3fb49d46c259fb8b36167c69757b58cde197cbda52758bda17ac93a59f98322587acfbc0d700f967d6154835b05a167ce3bc8e7c9d07394c74182451b9d67c67298e9b05963822ca8c5e90bd6654293ac61924e916363bc858cab470384ad159efb3ca67b60b3811302e24caacf5c369033d67a638986ff33c1679e38986ff05e2179c2f48f111ca63a6c70482cb339d6796383871304fa09ec18a59e38bce17b4b8358e7844e0aa41ce839531ce4c7acf0c11b05e1677e2f385ed32e167761548725044e06fc98f930705a1676e72685f31da5676620d851ab3af3704c828e2ab3ab1f048eb87cd0fce0294ce9c00b021557f607d95fca7171cdc38e862727161842745ce8b073a39ca192c3250f79516e2f3945ab3a31084cbe59cf999633043138cc6b39b) (q (ReplayFast.packedGroup 6 0x4de46ee97bf1b82020403a80b91cb601341c78ecf0f9600e4cf18e452d2a07e43e087d9098a02d2bdfd3791bba086c05c8e5b009a0e3c01c85e70bda5c1c06e8e4503f25efc0b582a51c56095cca7c0870f821f6405957bf8bda179cb838e4500ea1f8c75382cd329e023cbdf594f8cde197cba6847f02da5efebc98e2aa6f302e472d97bf071e4de2c40da1930eb05bc76953799c8a07e406c821b054a095c9bc57bf843657862f385ed039d02e61c780b91d9d0e3e1fd95e0817302e41808e152bc6640205cc211246e095c2f385ed2f7e1fcc3ed838f1cea09ec6ee80b90916123cb838ecd1c8a65441028ed6871f0bec76285e70402391417a82e1071e3a9a03ac7ef2f7e01d2af0c5e70bd258ecaf056ad8f2e3b6203ace5b2d5a01d476a538783064e1a03ac2fd1d8a204401c85e70bda01d4c3a98811dae653c0d1949da93a3912ca7d51303be076c6ee860b04ae064406984b31d99620603a82fd1d8a04d4029804d1022087cca78e450346544c0ed8ddd04ae064406698812c89653e10f804300fa62061fd87bc80eb01d4c3ac1f903f661ce72299e31ce901d603a804d0bce17a43de8e0f2c763b5ab56c7ef2d595efe18096adabe63852b46c04d03fe1ef2af1c04d0096396c1808e14a6f3013472295e303464de2707c3fb1c1e100cb03cae11d9958061fd84f12bc151a61249468abef053490b55e98e4a1c8c60655c3ac02581c74455a9808267b2ad1c21333a148f60288055052905760ae80550cce19c41bf923d02bb1c4c0ae55a1b2be2842acec0410bda17ac04a80f9006551ee2d784d8a667089cc404ec7831e041274bce051b9653fc70f4e559caa3b6a745ce8b081e10347744e8ba8f63bda73bc40308023bda735c5e70bd656a272aceef0c16397a6d5cdab1e21390e33e87212d5a4ef2707c409081e3b426d5ce670c163b920aec15d2e65057e7888ed90be6394a0aec15d02be485a572c6710e26682a2eec18d0699079ea0e98752e1506de7078ad91c1e079c57285dd0d9a06dc388865f0dfe16c48f68dab0a2e146c20e81712bd136ae0db98fd2b9257dc32f91ed06d216c42f385ed32e2383c38386670ce21c4c2f5842332fa01b403b82130ade0c5418c959d025e00cc1c6959f051e0234590994f073a175c73c45dd836e199c38885e70cbe17b42f586ff0db239fc2d891ed31fa0da40e98e511c86107c2ee82451b9a05c4a7e851e8bbb107c2b18f031b56199c33885dd0bce17a44d689af1832303c60a8bc917b649d438e873706460aa4603874f1d32239c09e91b922fa2364b128573176a38d478596e7051d390e78185d51ded383e0f38e0f0d9e1b4c74581b69c73175c7774e0f87ca06da706c42309e12b66333865f0dae1b6c56c8db7843e6742278c21d32f9079e0db81e70e221c4c2f3865f0bda17ac37f8db7007e16c43c294db02d605c470695f7340e147c28d841b026e15bc1e884f1015600ca706c7110dfe482409e851a9b6f06dc0f399e315ca197c37f8db70da61dfc3be987302de05d47069209026a018c0358e9728f1383631299e69b6f079c57281b70e22197c37f8db7008a57a4033807b08360a942d891ed31fa146cae699ee9b6f19bc2f3865f0bd2120c6db97bf1a6936de0db86250cbe199c36a81e733c62b942f385e9343a36dc15293711c1a1de4bb28e0f266617cc1248dc09c1f303c1aa8d069c1b179c7068ae315ce49d46c285991b923bac2298ed29c1b686cced4db78cbe06dc0f387070e261bfc032806d04360a841079a07062a16c43c28369071a664cd0041e78c4a06dc333865f0db2079c6db8e0d0b6217a46d081b726661a04d098af70cde179c32f85ed0dfe1e14a6d927506d2673c0e98d8f1a221c940df82271c9a1664bdf84cd090e357c1da9809115617e2706c1b70b62079c31385e9036e197c99985e70bda1bfc3c2836906d6067cce781d32e2e06fc1cb8e3a9b6f197c0db86ff03ce16c43c285e92666179c2f6836b02e2673c0e981bf1c7637bc1ce83971c7a390c17e96531c19079e0db85b115ca36dc0f385e7036e189432f86671b36303c36c85e90dfe1e141b4836b1a0e673c19197e318da383c73e8b95072e0e147634e0f8bce2b9c57192751b0a19bc38885991a6a11cc8b54db78bce06dc2f681cf03a6085c1b5960283cf06dc312865f0cce1b5c36c866f1c1e079c2d9848683cf179c333865f0c4a1b640db86d71c1e13346ab85e909aa17ac1f98d9b1b2e2b8c38986ff1c72079c73b860b07ba39546b98db7237239ac3a683231cf6673c28582f09b6f1c1c38895a083cf179c60785e91b2e2b9c57187070e220a641228c6d1b86182c1ee81e71b6d38e62f38c0f0bd2365c5738ae30e0e1c4471d8e470532182c1ee8c6d1c72079e6b981e700fa5686093856d0ab9383e2f385eb1a6a569c2f38c0f1c1e38ec6da8e45048e116472087791c99383e2f38c0f15ce2b8c7078db9048636fc3bc8dc90b3267f2707c245049239d4737845933e52b960db86670bba179c32f85e90bda17ac03a807300d2073c32195a32d1a1b6406f84d709a60f44af195a115ca365c6078d9b1a6a355c314862b0d0e1a642148b9523ae5eec3f98d070ebe089c8b1886f11c635cc091812f1b62383c1228e0cab43179c2f5807507a217b403981cf0bd24cccadd839b073a5684ae795c306d6) (ReplayFast.packedGroup 6 0x1c1c38983152bb657dc72e83f38f7a1f2c0538dca84f7014c00881131bf6011438387110bd20bf413d932b26f2593c2ab84ab2dde0e1c1f9427b84f6059c6ed40bd802256cc20c87110dfe146c08985eb0bda0114adf80530066179c1e8844b022e4f7c6fd85e903a602f49608e77099a474a960d5f700925ab491bd2c12d2902f6029866703ee4b8c91b807d061a038405e55bfab661c449ef85e70bda5b840e985e900221064adf91eb1cee57146fd96ad002237ecafb85e70bd610641e8844b01025a543e687c90f821f5491b825701655b86ad987110dfe146c08981172dc1378e13d8de2adc300446fd84190bd256fc8f58e772d5a378c01b85e900221064adf91eb2b8a179c2f583d1089637ec02285ed00a2036c019807d00fe07dc3de87cb014e5ab66e385d51b9139de73b8edd081e3b8a6f1cde30baa379272ec04f009a3972b03c42d06e64592753cea71dbd57de01d80371b6948de0fb923725c5578e01c803b1bdd577e1ce8e8eab6f38842018e16a9fb0dcc0cf54b980a2011433785e70cbe17ac20d8503027a0f44cfb8484a93b087c8e35379894e474a779c6670cbe13c436d4ed99dde123c7714ed7829657da76acd5517da0d746704ed18f9e02923eec8170fb93b3e20087c09d9b179c2f5841d1d8b16bc1e84ea79de6149c70e477586ba1dd2746c7110bce17ac37f99d907a1396e1b18bcc9c5719f439092469c1f39ac02286670cde1c4438985e900ae474c8f5932b097a14442a881049bf7179c2f5841929f9370602980fb293903e6a5c80a480eb10545704011802237ec76a8ec501f23b4472d85511d9a013c2008ed702d205d40b98e2b1d4e370401b80752bd61f343e085d91d9e3b647078e8d2bb60c0436692e29daf03e4ace4e5b81f256da70ac7070e22186602980570ab903e676285231daa17a4ad685411d9a571470a861900aa396c9bc8ed70806182c0ff891912b21ec407c87ed1c5656660768120a6f31864769c06500ce65f26eed8c117c918660088dfb0082044c90b807f1d8a3b542a08e150c324de476985232b3238ac07694b102421fbc3e58ddd1b8216640534ddd9d8a3b542a08e150a464de430c80111bf6010408992172b3238ac07681210fe61f6cbda856b2b5a3b340468ddd2c625264aef8eceab333b4c0088dfb0cbe1bfc0b38165029a3a9c3c28dc100ea2c7c2cd8b16a95717043d24ec59daa00446fd87070e263b14b938e152b320c74a5586192d5a1732a55ced52bc656b476695991cb61bfc0088dfb1d8a5c9ca5595db0bd253ec76b860b12b156660088dfb1d8a5c9c70a8ed500aa1864af1813b2b31578e0088dfb1d8a5c9cadbce1526f2567638886ff0a2d4de60088dfb02d24de230cc0111bf601042f685eb24ea18649bcd3791c555666ad680552e4e0104333866f0b9a172cace8211246e3b1c25d81132b315676adb807b0add3b1676a80111bf6010433786712b3a014c09980f72c42064c0c892171d8a027c0b883911d4d567670a80f92b3a38aa07cced5002237ec02087070e2603e40a6818d2576485a9fec05127f956769bc8ed3002237ec2eb85d51d9e3b1c768537981da00446fd817502e63a9c6e080752bd652043e64ec78276592273ac19f19e20f746724e4581ee67e21f9c7070e22173c2e481910ab909ee028959c80eb092412398728023004403a8e8d040e080cc3940119d8e004470a80e707e609ec08643f380ea3a342f385ed058a4de213dc0e700963b3c01c85e90bd61f843f387ed23ae0fec1ff8ecd07ea148c09040119d8e3b3c03a8e8d0072014caf183f30fce09ec6ee80490f7a1f2c4038e751c8a0b2c12a810d1c56039400881c1293a3704b4a8249343261d4753549d8bda17ac01f99669ceb3b1c76780392bc601d413d8ddd00921ef43e583f30fce014c08387130bda17ac37f8043293a0b14177810d01ca03a40198e2b011e3704c40969484f70fcc3f380530bce17b413d8e45008657f471580e9021a0b140e9427b87e61f9c13d8e751d8e3b3caf1805300ea3a3401c82cb04aa04347158007002257f43de803f100e370412281c084f701d474699e31c8a0954715818333ca5b82107c20f04f648da1f9cec71d9e578c01c86670cbe475c027804d00923b3472d8ddd07e601ec20b923704f61b621f9c0391d8e3b3caf191d7009237740278ecd0bd217ac1f984b31da9578e1fd840b07fe581c768549d8bce17b40e953798596074c7224ec780ea3a341ce93789c1f082c1038ed70da239d205cc8e70e9d01d676c81070e221bfc28e80391d8e39d405c86cd1dae0824af199511c2a383c02f8865026a01d43e5949d0fc6041c38886ff083e2b842b78ecd0a3e16bc291810b09b2004c24583deb2a301d4bdfc7e32999527606f80db1b823774a4e962d8102029213ec27d2c593b1e76380b8a6f339d4763c6d31db10e3e3f194c28173041c01c87110e2617b42f580b91cb601349bc8e7503f60e5c76297bf04ae09746ee805132a20e3c01f80d7011a00cc76380cc871f654405c8e5b26f239d40fd804d071e00e46e0949d33ad65469bc8e750172396c01c804d00ea07ec1cb8ec52f7e09746ee805104ae1f8c2f685eb2c5a0254034803301ca042abdfc38f0f821f64415839b293a3a9c6e0866f0cbe652c0b594731c5658246ee549d8bce17b4122949ca6f3))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c05e80130a06175c73c8e191dda012cad6921f1b77577c164803900225adc7778dbb05dd371e1648dc70bae533470c4dc7859200440098503299a38726d8c01100260b243f194c30a06142c746844b1b8e53346d88dfb1ba2370470c85d71c39374600880130a0638bc2eb8e329b63004c6d98db12c6e372a6e3c7cb0fc6376a6ddc0bd0026004433386710bd217b40fb8e6529725d9c0fa42c98022004c164850b2b5a3812164c0110026140c2858e031bfa0b2405e80110026142c6f98dbb1c0e36dc1ce8df49b770044009850b1bf636bc01b8503009e02f46f98e8d089608242018dc71bea36ec06d92371ba1371e05e80110026142c1ce8df29b77100c05e80110026142c6f982091bf636bc281804f1d1a112c022813d1b763744028921b042e37bc122918c9b770044009850b083604f402291b91be2182c6d78503017a37cc746844b0cce19c42f480b12d2a097414787cd13aa204c03e9507042e068c6f742f3802600442f48dbb26f20bcc7164dbb9bbe56b46f342f38bd24de4b738ee0817b0044009865f0a06142c746866f017a121436880450bd20bcc0289379041e678c9718dc72dce57f47858ee108063a5a179cdbb05e6371a6e9d4c3288a59b26e3c0110026140c28580bd02f536ee32f80110026140c2858e8d0cde02f42428dad8da63c32179c2f30022004c20d865f0a06142c746866f017a121436880e1008a56b4b1b8dbb1b5a37a46ef8dd3080653fc10581ff1bae59646ea4dbb85e60044009865f0a06142c746866f017a12142258dbb2d2a1f343f294cd0da6388a6ddd6531b610bce32f80110026140c2858e8d0cde02f424286d31c1102f600880130a06142c6fd80bd1c060b262eb8dfe817b02f40b580111bf6004c28182c905e6175c6f28e331dfe530cad687e1243e1f54b1842f3802237ec16480bd02d617b42f397070026140c7248de11c5e01247768ef12b5a1b3c90f8eef040a100c70742c9817a05ac06e80111bf6004c281841b0a160114388871300a20234107921701ca041409b8ae100fa397490f81f7043a1f0c1ff84031ddd02f606e85ed0bce5c1c0088dfb0026106c02280bd0592647c90a866f0cce015c25d8055008e014c00880130a161bfc38982f30a0617a490f8dbb1c923abc70c82cd296e28041ee89ee9b77004400985030bae0ffc7268e1d1cc607e4c8042c9817a0044009850b0bda179cb8395e30a06579c08787e70592175c7268e931dfe080cad68edf05eb013c1ff91d6859300446fd82c885df100c8eb42c99d1e0e6475740bd8022004c2858dfb1bfe140c2eb8e02802702f40088ecd0bce17b400981f70592073c17742c980260b2400880bd1cd6179c2f682f50412081429282fb341a5314b8382e12c0a39ca432c5e70bda073c71d452583ee179c2f681cf25c50bd600880bd1cd6576213ec0d904f90bbe77b82051c95004e1778011017a39ac74585e91dea14946e3801323d615442888e1b29fe574a009c2c9063e149417a82ef1b8e004405e8e6b1d1636ec76e80130896004405e8e6b0a22574c3de87cb014e002c3e14013802202f47358ef51dd2179c2f583d10a2201e4ae987bd00be53fc70787cb10ca1f0c70d95f90016004cb1080a70a461314b344525802202f473582c91d16179c2f5851108f2574c1e884111b76383c0b695f885df17641648011017a39ac74582ef1b76380401c87bd00be1f8c43285251c1e57e4718816d1b8938c676d810b29fe004c70c83e306023952700c011017a39ac28895d29bc75a743de4ddbb3a6029a17ac039007600dc17a8dae9b77397418095c48a4b148c0088e6b1db6013c2938eed1c3204d4b108e2f1c1e14446ff42ef8022376c05e42c9802202f473595d9002202f473582c91d22176474742c9817a00442888de31b761bfc7358e8b0e22179c2f585a528be0f442088e3d059238046e3816d0f8603a471842c98b2e1c4c2f386ff0e9a1764ae98dc51db605b40bb95f91d5e0bbc07482c9192a32f465b888b0cfe14948bc4e3d8022179c2f587110dfe02f4288945f07a21044735804f1dba176476d4e0f81d21f0a6f1c5e70bda07dc6f1820b040a073c71e4de39d32081c1018e7f33c639426edc5e70bd610447624dbb802202f47358e8b0bd23bd4aec8dbb2ba6376c748820b1bc63b748f5855129fe386a6f1c20b006e179c2f6804f0f7a1f8c08796df058a074c7254ddb802202f473595d91b76574c77a80371d1601142ec8e8f0e9a082c6ed85851bc63b6c02787bd00be1f8c44786670cde53342b48e190a46014c0c395fd0976172a6f1c0110bd247ac2a894ff1c31376e00880bd1cd63bd405085e92bf2376c76d91d30966383a6edc0e92d0936ee008851101790fce1048201040e3944aed8e9885eb36d4aed8dba84f7082c1028e8f2bb6392205ec011017a37ecad940bd817a17ac00885e7083a0f44337865f090a1b4413d8e7b0baa39f213dc0bd0022107432f85e70bd60f4433784852d6e09ec1ce95c084f71b3477d40bd80220114ad987110dfe146c08b81132b7e02f4029927527be09ec6f185eb0bda00440228053006601fc2f3841907a2112c38886ff0a3637ec38386670ce21c4c2f4932b01b64de403e8e7703ee0bd4b9385572dde535c18a821b05190bd62f381911bb60bd4afb83f3009e3b742ea8ede9bb7) (q (ReplayFast.packedGroup 6 0x1bc35497f30b5a2b5c57e8a870cfa39a45608e3132fa3c422d6c043230e12fc01f80452fe616b4702871b0e6a0104536874f0ac6146449c85970b422adc9168a7c94db1c6c01f80452fe6239c472929122aa1db42cb859b1cf6622c37f854f336229e249cc043230e381438d8041008a14642cb876d321a23f447b88af22aa49bccd88a73130a13940df851d0e6227b22d6c7350082011456e89a9151a1c74cd8890d12164b34457941d0e9e49bc505856315561cc498a44bf80d60104022806f0e5216b473c41b7897e1aa455887310e5228445838af7036e29b449c859d159906de0db8e310b362b32558c4bf156229b42d78e7b80d60104022806f1cf31464728d5210a3d2ac625f8ab1160e38660358041008a01bc72884e51c31394602080451d052ac625f8e3d15c624e4566842d16021c7402080450b3a2bdc5088e1b1baa0c7c1a8997926ce23f447b8ab1115e495c27285790a3a1bb4bca4af7897e38f457189ad27f223fc966941d0c4a537457b4e3d808601143968e929c631684c45854e927312fc5488939160d2a462738041008a1ca473d4939897e24e42628a9112bb16944a4c06b008201140378519231615ba49ccb0127ca24043db859f008201142ed85631d1923362ef92b6897f12fc46697e912ba12fc46697e90082011471885191272139c2728949128a38f42d88964927301040228e310a32165c25f88cd2fd2147438c87310e5a1ca4495894f12ca19f43b688fd115e24e48ae89449c6312fc035806f0ade24e61c3966a919b01ac020804500de1bec71844bf80d60104021804500de39e44668e8b1ca224e4272856f0a32165c25f8aa5150e2b04c88889912024ef47498ad6897f39e4466871b00820114035806f127213942b785190b2e1c5474580431d2229cc53c85650e724d0c5219187097e29f4caf93bd063e558a748ce79119a3a2c728893909b61c542728041008a01ac037856f0a32165c748871b008612fc749c6890c0d3a4638d983b32be0d4418f877111fa23dc4579257257e2a54747c5650e721d4a49cce511cf223340358041008a01bc28e851f0ac615bcbe6895d127e1c6c9ce85af127139467458e79119a01ac020804500de1c64398872d1d225f342b785190b2e12fc5528a8715ae2b0433e9572897f3a44be684bf156e29f454d8e052ae512fe3ac85df277a23f447b8885115e495c7288a7314f2159439c84dd24de5244435852f11b618b431383a501de12fa728c67d00d601bc2b7806d065e39444c89573131139460218e5113ea2a540df83230aca4042728c3630cfa55c472886f71d1d3a464ae8949127e24ac4a7859b0cfa55c437b891d1d1f0c8cc484e8b808201147458e8d8b4a1462745c06b00de614c2b74e79808201143948e7909ce39ee2d1851e9cf31ca402080451cf239ec2728e838b62147a73dc5cb2ebd39e60358041008a01bcbe68e198ade16c428c48cd80d60104022806f12ca2a3457e97cd071615bc55585190b2e39e45639911112a2214a4883dd15e238644664e79808201142739699316939de2cf992e9cd7136c96b4e5193da27c4725c4dd2a6938f62cd8e3d116e247271ec59b09ba23dc92b92cb0af624e40a085af2f5538ce020804525a538c638487430ade1472716c68326dd387e22996949c3b1c5428f4e1b94220accad04e19870e5d7ca6e914103e6386436799609c330e1c0348017003a53740f997130d9e5f34b9e4e178566657a702c67d0d0a2662701c71b2add380634293329bff020407c99209bf7177c919881b263d37d69c287569be750741ac92e89bdf0cbcbb54de78e961cc4159977a9bc31c9cbea4ddb86d637526ebd2f32e15375639882b33075374602a80530e2a1c2418e4dc780aa014433b866b0529104620898ce9b8713ec28687169b831704ab042f3894a0bca6ddc011076a53926d8c03f0bda17ac9fe4ae180220ed4ace486580220ed4d024815894e0bce2f485eb29650b261d183de83a3205408f40bd80220ed438886ff0226147a009c8610fcd004600880130a16140c6dd865f1d1a19bc24282c9017a112c2f385ed05e637540fb8ae11ba621946e387cd0fca043ca6682c51ba2074436692e32b4a0c04710486583ee0824102886495c3197c00880130a06142c746866f090a02f46dc82091b810bce6dd82c90022004c281850b1d1a112c1798dd31b9656b46e142f38022004c28585031b7636c43f7865f1d1a19bc24282c9089617a41798ae101ce53343f381210f9e148cb4a91eb1b852b8600880130836375c7708ae11c3d375ead68e172c6e38b26eac0110026142c2818dbb1b62197c746866f090a0b2401c844b009e0f4c3de84031b82374c6e387cd0fca53346e886cd1c6a3c2cb1b95b69ba33c3471196371c6d371e00880130a06142c746844b0592197c33784851b82374c05e85e70bda5a540548dc70d9a65c47414dc79c6a37a4b738f0a9b83373c3668dcc9b770b2405e80110026140c20d8dfb1b8e2b846e0921f1ba2013ca6187e71baa175c6dd8e789bab004400982c91bf6371c6e08dd129861f9c6d887d70a06106c570921f009e04dc0298039008a3bac1ff963123ae37940fb99f69b8f00446fd82c9007202f400985031b8e1f9c6ea8eeb1cfa38740258eff2b5a487c1ff91d70412081c78196b71d2537560088dfb1b8e) (ReplayFast.packedGroup 6 0x26664c08e3d14b61a0c34f8a53133228ac111835d1529294e4c08a5b0d061c84529947d12f9294e52987212546088c34f87310eb648c42168e33144d294e1a88dd4937b1c843918a6c9323016c39a89d6930b1cf4aba498194e626044c289e71c7a294c02d89bd06c24c2447b91553249261601f80452fe6261471e85ad1c0a26424c0ca731302010c0228a5f29ee1cc401f80452fe638147198985132339a44c84a79845a665a539ca730e62010402192ef0d0a00fc0228a91142e5fcc7198a7895231a141ae822733322a4254ac37723b52a4602d803f008a26f497d97f323b61a744df4a8786ba476a53cca1b1cd2289a539c05b1c7a29cc4d889f90d3e0d8c1ba9459261129ce02d803f008a1c8c53989bd25f25fcc47b89bf22aa66c44eb4a738d3e461447b91552f5d29b671e89f88c071a2402180450c05297e346898094b71cc49784a4f863e6842524c043008a1a443034a43a2ae4a02510c03f008601148068f2720ee09243bc905c929365dc9a647d7809664022d6c03f008a10ec2d4960e897f194c12941b7a30a1dbc1ae89e2810b10b42ce939480b706dc020804500da01bc25f85ad0bde297c39a871d00b6252431286431302288453280853362290c52485190b2e4fecc8688fd037e22bc4f3926f0e621f5a524c06b00de2a92510c4bf00b601b403785ad0bde25244c086430c4a297c38e81b70e6a01ac02080450ed21ca45488e7b149e165c5108ac10a3a66c42b7927b1485288639a84db09ca4eb452488e524dd252625f805b0b5a297c38e81b70e6a010402294dd14b6189c957890b010a22bc532874f24de1ca42b187d7a62a292202dc93900b50d2e18f8e1680b7016c1a586250b5a297c31387d7144201ac020804500de14644a4856f283e2af2510ca5f0b5a0d2c313862500b653742d28abc927f012c9af47d78b5a297c1a586270c4a2ac43138625036e4f9447b915533622ada1dbd9b123f24f921a5c05b036e297c39a85ad06960edccd88a79130a2a44546859f14da643439881bf13d90ede02d81b714be1cd42d6834b255e1e341b783b709ce2a444a485970fae2bc44d08a6d321a1cc40df89fe8faf01ac020804500da01bc93d856f0a3a1cc46f743b786de06dc55e895706e6289a1a5c71d12160214457926f0696264454a84e515810d2e04284e715222b044d440858e3a0104022890b121222bc948874f277a158c2cb851880b710b42d6867f14be177c0db875b04ae00d42cc893f069628842b185650ace29cc34e84c533622434484920f10e6231491391a329de125424d8085269a15f41db804f2c1213843ec87d70f561f043e5822500b529ce0208045151a29cc53ec729262928861a581b714be24fc2cc894512722a324a2d173231e66c21a5c34b06de0de4510434b928a24fc2cc85ad14be1c740db87350bde0104022806d00de0d2c54386250c8629f43a787510ac60c7c57b976b0a392bde0db87350e2a5cb253ec1b714be1cd42d6806b0082011403788ed11ca4b349d6941d09b629f428e8aa5a4f615ba543ca21128a06dc49f8a87269a226448792af29ba2a92543c1b714be1cd42d684db29ba2a1c56092af15492b06486890b259a22bc5414aa5a9fa06da543ca5f0b5a06dc31394fc944325140db85ad14be24fc39a878d121a242c48492cd115e489c8be934d09b61bdc54186250c4e53745104a838e3a0104022941d0e9e158c28e8a7d8e621ca45054a21b2ca067a1a5c34b0b3210b448492272f3615f21a5c1b7255e0d2a4abc23528820aec93d81f30e925c148a4434b846a24fc2cc81b7085a16b452f871d0e6a510415d81410afa2254457972d15e20d2c4ab4945927e24e44d4493f836e4d544738a5f0e6a4814957922f128a2a0c49f94dd303a189453649458b5a06dc33f8a5f0e6a1c74c5e836f240a4abc2cc93bf268228844a2927b12ad28862d693d70282136c0db9205255e297c38e934114fa658c0cf927b144129f6065806b0082011403797330e0614742b785c30339297e2d684bf036e297c49c8afd0b3e1c849de88f722aa29f42628a8715ee2b049a092af154a49ec5754af7897e297c53e84c512ba2a1a53ec1b70f0e24e43d281b7097e16b449c8afd14be167c9de88f724ae23fc96687210cfe01040218a7d0bf240a47ca83b90b4a2b049a092192aaa03a44454a7d897e16b449c89a515fa297c2cf93bd12021edc47b9257037e28143988e7b14fa39ac9a64a7d8b4a2b022d6c5ad1c7a2b5a2d6ce3d0b5929b639a8041008a1c6c9f288fd11ee22bc92b874f24de158c28e84db09ce13949a68a948b5b29b425f81b700da01bc52985ad0c8624e456e871b27ca23f447b88af22aa49bccd88a9b24f629f2536c6250b5b0114021860515ae12fc52985ad15ba24e63948e188b5b4f9447b9155036e4abca6e8ad2897f06dc3c384bf0f4a06dc25f8043230e16b4312893914da2b743138ab1a9ba2bc2536c1b70b5a24e438d87350c4a010c8c38a6d156238c4702899915ee29f2718c043008a057c33e81b70d5238c453c899115ef0d8c566c69d2ae92ac60db8625156219f43138e69156f53745414ab1836e29f47028e6894db00fc02297f2927300fc02297f3097e2bf4021918715ae19f4034803f008a01bc5438e691582168421d9611090116b60db84bf0086461c01f804500da))) (q (ReplayFast.packedGroup 6 0xf422984052725005e02d8035003a010c022801700da273200bc017006a016c00e801b136e275c159995f063e01ac4918555137e0d5c398867d261223f4457937f13a61aac8da980309b654d44e44035806a006c044897c806b02244d2803f0112244c01a403f802e007402180450cf653dc7024035802e1c6c1b88357045a022400e82c5008200fc01a80432c46605c47e88f700de22bc8d3829b066a0a9c37782af0562657c18f87510ea6103c8eb87bf0f7a1f9c40687cb021a0704af58f168113088c00b83630d0a01ac00d87591c7a02241b88933145615542ef9309143623fc47b986f0f3a285c2d68a26811338f414c801706c6006c00e808914560d2cd0840899c7a088c14c801706c61a14037962326122b5a037c01d11ee240c8d387b9066a0e7c153831f32bd01b634494f680d7022402d89df135a0a640fa808900b6277c00d8a3b06e2005c1ab801d058a293c70d401b94b6007200bc01d0e62010402192ef127228dc49c805b13b600741598dd532be0d441b8831f002e01ac1cf40179272007457e801700b6276c1b88e3d15ba1c74532867f089a0acccaf831f1baa0d44116884b1092211c457917d310a4dfc19a8a8d15e21bbc3a887530c4a1594a0f8aaa802f016c9678939003a1cc45248add01122c1c346806d00de181435286d91baa1d8c02d80170036180c33c83670479181602180452b7639fa301c01d0e6211a473d406f927200743988a4900de1a3457e805b13b600fc02297f3151a1a8456e85df0c4a1b3424084830b2e109c21d8ac713521d741118681326e1f1c44b88ed108a4afc26d86ed150501be49c8089160e5fec4b2406d9272016c4ed806b853226a2034cf9b059a41aa00ec01d140a24e400e8a0b0e3601a40448a110d4a01ac47e88af24de27c4bf7892a80d7007449c8a0b25f225e2034c01d140a0074312806913f20224508862713fe26c4495401d80d601b4197801d01122c0403781f59c7a2b8a037c0890646016c4ef8991135901a602180450c090076021804500d21814036806b065e26f400e806f0036016c0fa89d715ae19f40668a3306e25062066c74506fa4b42037c05b13ae0d843018ad7261223fc4109715134901a602d806d00d60cbc4de801d13ae189471e8ad725d6269200ec3610e4601b40378323003a17bc33e930911fe23f49668831115e01a431286430ea25074b9185f50eae1bbc39c81bd080e0b4c06686cd006a245c01f85d91e59245ecea8005000e0294a22810a819b00fc01a8f31276a53fccea8fd1009e245c2a890a880d30c8c00e8361261223f4457937f106223fc966872300b601a4020803f006a005c0218045129e03344d090151e5e428c7ce8f6d283a1d5c0de8049080e67524d0c323007e00d4022862f0c5a26848ba8f2b1ece012404092c2934318b431783230082010c2f98b031f263d4c1569682929f0c8c02d89b113a626444d0401d808601144e1860513860c8c352805b00d6006c00e806d00de253c4d881f515a65fbc1fa856f1536159481890b693871c8c1b0862500d601bc4e1856f1c7a01040228a9b0a3249bc2cb946e93871a94bf789c30c06253a4e1c06d00de38f432149bd927226f471e8adc937b24e457e832300b6276c036806b065e26444d449b18e821a9400e806f0c365fbc2aa83f093330aa4b1295c731a1264602d8043053206fc9679006931341ac7948249201d2616392941293031ce446549738446241e14c87d18d0237ea226c5df0bc22b743018af084d71cc48ce41b785525292044c98112e606dc4c289890e6a02245058dd506a20d2c4834089930a37840448ddb13f10226345808906a247b2044c97306ea1a7c4c089890e6a60bc48691d904de177c340916701121a2c111829904d620844c2805b259e010401f804504a2093c3e8905d1baa11344f385b303011f46021804500da01bc4c89079328e113484780a7292e1f424c8c427007e01143bc84871322113c2268a2093230dac4f34989930a06dc57e8ddb140926164c0805b259e25cc14c837504461a7c0db875b00860d7cc2189850e762bf43b08de10d162b5c5758681107206fc2f486a31bf628cc804900b084e0cfc33c498592e62604c2181b7305e2434410971515fa378456b4981930206dc4b989a91baa01040228979134a1cd4c17890b115e456c2b1856514fa26224c0c1b7135226944b9837506d625e41a88735305e24248be88dd06d225f24b9c9731baa06dc02d89db06d625ce02d81b713b6634c02d81b713b60da402d897300b626dc4d892fb334226443c6495d86ee29e20dbce3d133226f44c0805b036e26c44b989cd13220d948c288ff259a5074312895d139248bc9b389bf1386507c4eb985b13a5257602d89731362461447e88af00b6010402285a50a32275c48ec56322b506de4cc89bd036e26044ae897906c21a7c341891d130a262248ed28f123925764cc89bd13021a0c4ae8a6d06ca278c39a8ad693c71a7caba495d86c6088c34f89810eb64c2491888ff085a10a49669763089a45d44fa895d13d906de4c0868314a6278c4be81b71455278e94f930a836f177c34f86830eb6088c0db92a311fe278c9668821118a0d940df9175089a094a529c75b00b626c44b989cd136e26448c285df055223f4cb188da9333016c71e8a5b133227344db992b13ad) (q (ReplayFast.packedGroup 6 0x23f44188955150200e44fe82d505ae1bbc18f985f15ea5aaca2080cd02d6059caca8f169cf739ac47f8821133e1a1401b803b1d06094c1138223033e60644e84e6b933e1a148c289fd0e62046c7358abb09ce1694741851f1c861dcc56883cf1cf539ae4cf86851d1a067c1ae8e6a9d1b267c8c289fd116e3a2e1b3811b133e00f401c859d14b20d8c7218fa3079e2b42721c67d26124b14745495592aa29643418e79007a00dc01d859f1c8623fc907882108c61964129899e9c87255452c859f0d0639e43b949559c863a3455d859709ce0a044aa4e8d899a10dc73c899f0d0a390c2cb928515a23a2c42288fd1cd53a2e01d803d0e4217e2721c03b007a28c47218ad09d070d4448c835d033e16946f74e7b8b3e296273cc363133d39ae2cd87729c7b0d841ab8c789c6707ecc824e31abe20b3440587e70911386e39f83dd0d3210c426e923f0929005e00b8ed69c33005c90d415d802e0572572c01715c9385e00b92749c0b005c99f4dfb802e5a2a6f9c017233137be00b93d09bc7005c9db4de1802e45da474c01711d1376e00b94069bab005cac34c83802e5dd2583c01724452c0600b91a489e7005c2794afd802e4cba57bc0172f492bc600b97f695d7005cbc54ae3802e5eea56ec0172e8d2b5e00b971e95a7005cb814ac7802e5baa15bc017056d2b0600b9214957b005c8d84583802e160a55bc017277113be00b84ee9563005c9364aab802e452a552c01726612a6e00b932a952b005c8a2458b802e162a548c01724492a3600b924a9507005c9104a7d802e496a53cc017242d29ce00b914294db005c8dc4a65802e46da019c017006501f600b807c94bf310414c8bdc94b73cdc122901a94a71c8493e4a4f8ec66122524c017083e453251dc04f1d9d28de1aa98e694671d64918433d8e7a0cf2515c03b249d220638e8880944f16cc8b54a218eba61b250dc723312104ae2e1812a942f1d9c9e54a1186b26772505c72333e91dd63428774922717b4cd448438d3e210a475c5b911d5180e35989128887036c30142c987fa0b22022c443008928161b199ca92af0de44ab49ff83f25a424fcc5eb32dd11ee1c1847a93eb16ecc5341158e6204524f8c731278927b6398952e85db1cc417649e78b6e66d24f1c68d2aad277e3ae940093b71d74b0949d78e6246024e9c2a931a127363ac97a693931c9497649c38e465bfa3cec75d0f3926fe1ce97988843108497e48c98e9223224dec03d2c7926de17495948037114c00487cd014e0014007801a81235d3423580912b1526c6229966c93535d541ab8363161d26861ca90988c9b4a448be82a92a36193419a49918e7a5bf2489c2bd071208cc0f68913052925f618e831501fe5cba4a7c01702b6160cac24241802e19c496a402180a2015c12084b90042173422098ca8beb1ca48a781670a3500864b8805100ae090422d848b231617d44b0894b1276166439a894f12d2148c0318021003e01440298065229e0da4a6d8163065e24bc1918f691f9e52647fa494fa40a4abc3c489590d2a25163a3979e904f0da43f445f5a4be090222dc65d0cc612ea120c9711322209c0128067128617d449d83d1098a139c120845b129e17444d08563128a258222dc9531276019c01283d100c2007c01180650b3e11644b48729039e02bc490851f1e3e06fc08d892e848326444a985f51276019c01283d1128613142ef869d0eb6018400f802300ca25f44b081cf015e2484cd8901f1e76090422d890c8beb26444a989a912d219f439088270876250c02b80550d1a11fc1da89613362243496685f50c4a189c3108958935b018400f80ae9353209c21d86932d5e5f240b5955a9323250c4d489ad132224bc391934b11ee4554cd88960935b26442f388271352167c4a189ad129d26a641389a9127526464c889a512d126b66f385d0932325844a187353362242c457892f123a209c02b805100a626b47c189910ba126b602b80530aca251c4c8c4ed132126a621d9284934b1a3ca6d49a189da015c02993a50df615724c8c74b0ab925f602b805122023de424790fe904f173c413897092f33f7c2478fe2904f209c4a1894f12cb252c2cd8968904f252c4a1894f0b3224ecb5c869308621a743ad802300ca47b41a88369039a461c4978921126e254c1b9999f044e529c3408826929f015c02899bc927310741e7864292674d4499d88e292574a84987821d099a1a3421b975d08fe03741da801125160a92258c4b5096219e2178c73105e1248e5a6859f16b5245e09a9619298d244ebaf874503220c723cdc2b30f35218634e84dd0862604c296884b8ba61252069c63d25fd033e99380d3019e136404b86a92d89212600b8c828f371d2ca1046ab809a5e340ee460f806e378a1efc7db10c202d400783de8c0b0e8c1fe83be8c07129c06745ad8f361732226c767056a55ea1a5c74b0aae157409785ce83eb0f74a4841e78c1e22ec24a412b802e1ad43a383ef0c4646a4cc181ef249613bc095856081131cd439d8d8680df0d6411382a9037e1c9434088ff11fa23dc96688211062469c8ba824f33ea0b5419d8409040e383a036c72506b2089c6f992ed0726079a035c39d3235016e01d944a808b08dc064809e8087210480c8899120615fc020c64b0ee500fe1a080fb063900d60b38196803b005c0298ee68037) (ReplayFast.packedGroup 6 0x2142d785b10b4a1ce46c78d3f1a1a3692042c64f0eda02241d284fd09ca136c38085af0b4a165c6568cb7192a3cc404287210d2e32f43878cc28c9f1db41d285a50b624c6c272871509b616bc2cb872318d23cc469586832696501447e88f706de45543c4864f0d3e236c63182a9281233ea044c76d074a0222634c6e10e7a3cc46b3408989fa139426d87010b5e16942cb80891e5e31a43908f31a2de55dc6868d2298d3165c2d285af0e02136c27284fd011231a2797cd671a56360439e86830e4250141b98b892d6a33ea044c5ff0c6e3cbc6018d8701120d8c34b91709e5f3cbc6918be30e7a65a2797d34d240a22649578901116e3042634cd811a622b6c684922f240a0dd46a992af172231a47628d9290bf5e7c576476d8b6216bc1d28d3d0b4a16c426d83a50eda22649a68d8c8edb13942d8890f1af616c439e87890d3e4cdc9578aff1b3e35746398ec517391c3e31b85fe874b16942d8876d0b5e136c2728f2f0e6a13dc27e84ff0e12165c798890d1216242448788bd110a22bc91387b70aca176c296853110be130c1e983ff074a1c3c9a68a63248218ac9b187549e7b159477b470f8e023544387926f0c4a189c2ff8d828e1f1a9c56584eb0e221c3c380871d0e3e360c65c86890c0e07245468ddb14fa025c25d485fb22264e21d2c7350aca176c296852f07a60ffc1d28d511b121ab430d86250c6e1d3c38e8d82874b21ac1d283e110be1e943f194cd1f713cc699b87350b2e4abc3c4869f1e622b2c6a88d8918ca3b145c54f318e6a1e243288565275a15e44728895110a14bc8ad87a528ae3ee2797c735155e35a4692934d1132243cc2f8bd5255e352c34f8d7718ba3b145c0476d8e6a16942d8931b09ca1c542d7871b1e5e1db468f8a990d064f9447b915533623cc46a18ceb305e0d5c1b98c55248e35947628b788edb13dc27e84ff09b61c042d785a50b2e3cf438d87350ed93cf638d890b121222bc94893bd269234a479dd9bb24dd1db63b6878911ee51da762c1f31d891db643e871b0e6a1594298852f276214b43c485db0c8a193c1ff876d100623f407788af2ca6047c93787531f5a1fcc10595fe9e632de40a79733305e3152797c71b0e6a136c36f4f2d8b924cd2795d8b10a353c9e25285c89e3f0dcc900917f28853c5e04181468c9b0d6c3264ad189da16d45684ef78ea64f0c3a74ee9acd65f9c0984ee781da052276ed3a91d153b5e745878d25022264a184ecf820e146a766c20b327507460fd94ed0fb202cc005800d03a13b16356947f07d6032c1c28295046e08cc6418033025250da74cc21505d92186745888922be0f7443044a78826129cb644e8d8a7a1722745ce8d121e50f474c92451b3e3b14940869f0d3a3a2a74cc90f287a24042cd8e989d1b3b347468e918d16453a746c90f0f1a1cf49409273287a4914420835129120da40cf8ce51d223a3219bc6f7066d3b362d88ecc9d331e3439e8e989d9b243ca1c890f287a165c4808e99a48a49cc3c692810dc2191434f876d1d313b1648794389d333a2c6cf4e979a063214a0e8bd69d2349ec6784e8d8d3e30e2745cd7b18e649ec6ae4e838e6260dc32f87849cd70dc47354e7ba62657b4bae4e7989ca2b42735c3572519378e08d82f095eb0834bcb4aef86ae46ccbc340f9acc2020407c4ae989a656e20f5c1eb0c7a606a568d41f2486084c0f883ef0e921ab4bcf8de30aae628c0968137151a38642604a37809a5e344ff4a118e4a06fc51b8a1113a60e5cc18882c957758243ee81da950310dcac680d923d612ea52cc75d31fd27f621c83b28fd31c8c3f4499f885a4e52231c68308c5255681590210c16401248cc697242521b61ab8373240224248be92910ee221a6373916c8b13162490e933690cf13948d64463806e00f4216859d08c51fa601d803906b661f21c0c86715760e0457785ab0fd227f434594da8fd325541c08aef10ce2aec2d5886d0fd22b4448c88e9033e00ec01e803905520d4c1678833259a21a2436c91910ce2aec1c08aef11d2067c2d5803b007a00e41a8836b13fa267c154886d15ea25541678833259a45d4c1f8ad092ab0c8c574486d844e0aa401b803b0072667c1b9883f107a2084418825305aa1b84b7b486790ce0e04577886d2ab6166452c486d87022bbc436836b13f921b6436871f15d121b61a8838115de00ec01c886d05aa0aa4cf5486d90ce165c1c08aef106620b496691a710da2b449c78369133e067cccf87a315e921b601e8869a2ea267a433c38115de00ec01e803910da067c4aa89fd0552219c52c886915a21c94aad899f06a22746c3d917490d30e04577886714b216cc3f483cf006e00f401c8f3d02e23eba433c037007a10b44e8846310ce495c9a68037007a10b44e8846310d220c4422886d033e25544fe82a907022bbc01d80390dca17e416a8ad106a263e24e8c687133d21b61c08aef06d2267c4aa89fd07022bbc01b803d0b6247b4aad87e90cf62964568842d08c621b48ba4955870263f45774381933e1a144aa8a81006e00ec73588ff11ee20848aa8e7904a639ec11382230dc21c8c0cf89d130be27f41c08af49cf739ec55d8e6b11fe20844cf868512aa2a0401b803b04a6089c111819f13a23a0c7458381245a2bd2741c99f0d0a39ac47f8821006e00ec129822313a2089c0cf88f722aa)))) (q (q (ReplayFast.packedGroup 6 0x1894bef5077878600ca379c68504461d6421886a10de6231444b88ff257e1b949fd46f38de61b8cab850318d3254c2812c4dd26ee6442810c35d044e1a14cc48334a03f1cc42f487492a5940563919248950f089c543501187264c7a806c3712032636a803c685333538660288e18a00b06a40e64ff58e061c5428b409b8cde199c25d4095812a026c1484fcf807253227d6c5fd2d9e58d2000c04b0dd202d400087b09f3b037c20c96729f2b112c6e94f3b81b6014409e88489dd31034265428d81f65cba01fd6ab28820aec11a83870e8a1acc18a831d051a0a5401f813501b23ba49ac4c0f8eb24fa24c8c2a906a61c8c4c84c0d8d6a648a605c5a3118e198cb314c09832e066c06585c897ff036403e4beda17217648584be18bfa54f25e9c05300aa0c4a109c055042601f25e0d4f3224d22c64c288b122e92c661248b018be60a02548c6650cba48f24cec68714b1255e14293270cf121a621685990af91dae32586e50ed615e2140cb191f5a30345808bff09ce0a045e9886906de255c607899d02b6545c2d2859315222f8422083510d062fb4aae877296333eb4606828118122f4a580c28117a62c0493b8c0c9603255c607886906de3a2c44c828117a63f3c90c814116322f0415a8b0126f52c661408bd31f9e21a41b78957181e3b5c484872306c23e524cbce8b11324d32140cb1912ae303c4cb8c0d1632255c607828132c62ffc60587350e361b7a796c625175f1cd461b499b8c4a30da434cfad181a255c607899b17a621a41ab83730b3e166c5f08bff2a4a4ac24cdcfad181a30244ab8c0f13360dd458c91df175d30262cf8f9d0b362f849e78bfe9337266c7d689570f4a43e24cdcc09181521a64ab8c0f06ae0dcc4cd890922fa4a444348f949337255c4cd8c0e9813165c7d68c0d12ae303c39a871b1e5a2f4c436996306e61a5c34f951f291e30245d782a72e593cb638d8957181e50ec79d8baf12122c641ba8f952d6a3cb27d6d8d306d22f4c4ab8fad181d3ebe222844700653eb64cb8b1897ef0504c5f49579f5a1e8c4ab4b0186ce08e4a4f495796322c045ff8c0d12ae3ebc5e9814f2fa62f041b095e90ee223dc92b8ff50b8a171c5fb991117d93fd67d7942917a52c067d78bd3133a2c0458c49579f5e2f4c7e78bff1fea30342cf89569feb3ebc5e9899d1f9e23a45ff4fcf8b361664606915117c13ebe58c935318163ebc7e78b189fc71c6cbed4fdfa38a0bc27e7cfad0f2e17142df85c717ee2ffc5f687390aca644444a9257110a22bc44f81f52922176c60483d3098a5f7c5f086250d9e16bc4df87549f5f302c58c85c50b7e2fdc5ff87390aca166c2cc8c0d17c2556cb5c835117820aa438f83232ede239c472882f10fa0b4cb2992a49f5b1d1496f838916313e762cd84e717fd3e568be92911f2a1dc27c9c74525313de67f682fd217d3a0e1b4950a99ab08b41bb8338932f33542d8899699ab0a047bc8bfe932f0dcc5fb84e50e96266c4cb835106a63a0c5e0499ba87a302a4cbc9110f7224248be890b115e20c41b98997133663f46058bc10e6a30dcbb6962522b60c8c207820510560e7a140c28119aa63545fb42818b4a3e8c6078c0d09ce26741408f9317da10ec34e8be10b3e3eb45e9816130962a445fb83511f393eb6436873518153e8e2df94e899ab168c66a86631f270544b314cd59f26303c2df8cd49f2755641b48bd306e63e4a7cecb191f4624249488f9d0ee53e8e58c873d133a4abc99b982f18122fb47628bae9f3b1cf4322864b0d0621b49ca8be117a654645ff4f958b3e166c5f08bff2562545c0a0942717a53e4e7c9836b17813e4e39e878d121622bcbb78c0a9ef30dcc39e878d12124a448be922709ba4d445f08f790b363034aad96b906a22f0415486f90e3e302a7bcd35117c221ac32c864b33863034b5c8bc11edb0aa41a983349ed31e8c96d4f678e2e145c1da80109e77267458c80d106f62fdcabb933717fe2fb4798c5bd1ba93cb61b08bc092af545c5f046ada2b64f24a21406d855201b2327c6af046a0de40f9944112ae47cc04a82948af7086410f82f08113134c15180c308b61b6a042c64f0d5a16c4042857b0b5e35049a88895110a022427b84ff1e5a36943d2856532b23ee2796c8af1e6131a618f82f08af713fc2cb85af010a193c63486ad0b62136c27b84fd1e5a22dc1b188fd11ee3d4c442925719b615ec0a18d3f0f4a1594a488fb92a124412796cbe717b60d5c7a946ad8b4a02142cb85b10c9e36446348cff0b5e34bc34199c311fa22bc27e87010d5a362c7968d851b1e1c6c79d4f2d8e4265546c746ad8b4a02142cb85b10c9e36446348cff0b5e34bc34199c311fa22bc27b84fd09ca1c24380870f1b0a1c843d28d8f1e5a159493786ad220a18942f9861d238a40927a9c6832a664d42634c0850b5e3d4c6348a71156e49945b44f53810a16945678ab71e5f49945c64c698c9e02142d89351113224046348b0927ca2c12634c64f26a222544578089010a16c46348f2f199a3cc6bb78da49e5f16c40428ab732ba2e82634c64f26a2226448080850b2e4f9445b8c188c9f139404285a51ad616bc69385b11afe136c2cb864f11ee495c9a6476d880e0efa327c4e5116e2ff2044c08909ca02142d78d270b4a35ac2d88d0d1afd0e9694383850cee2a340f697048113) (q (ReplayFast.packedGroup 6 0x391aa7bc011076a394c73399f102be585aa7ac6912e69427e08282c1213e0d3aa79c4850d7a19e2a78c01108b211446e254edab6a34c2779c6670cbe3bcc36a54e5870a0c4aa71c90b1062243496681bf29b345d4c8382d4a9af1cd41b982a93166456aa67d70b299345fca1e40cf81b6033aa62c13d2411492e36386789fdf037ca6c4e3b9fc23fbc3058fc681f71e949e2402d805a38ec07d924aa983108c20f86d8a97f4fe4a3984c18d4e1302a5cc41f2d95525e211841f0db9523e88396292229522e008840907fa3b8a6e9c4531ba551f677b85daa8ef20f4418976ca8df4064b58545980a2015c25c545583e200caa27d0bd072a43e2a25c6a524b144d688a9135208d0a8e216916485430a84151807ca3f347e476b544586e2270a020c59b008150e61b9837516491dae3b9876b0ee148a62cd92288083658c1b98ed732ee24242bc9291008150ce3469820a863469c915c37131b5294e529867d144223fa914d22924561dc2a14d3ad113d50961b9999f22fe3b5a72ac9091dad3926154873b294938be33e828080df23fc037997a8d574b8c008803d1c5e3b6c72f8dc51c92395404183a303461aaaa09cf891fd65264800427f8e061cc4d07427584ea09fc33c52e1a5c21dcaa04c8152655466e8cd992091af21741f143df91ae0f7c3f9519389da464aa03cc83062d25f638a897c9c0b08cc70254058eba5f1a8dbc67d236d2ba63538ae881131aa4044540180925402141c09705054b4e27492d2a5831d1496053fd8d1661327d6c2191f59070e0fc81c2878b10e41e253f98d4e63aa120c713048111ee2df847aa7d3170ccc2410980720422558c7151561079e34c81e6a7c71c8cce244f38eca13ca575c76515d52b4e33b8ad2a7af382ca5b8e24a78b4f1489946738cc219cc24353d1832e15040ce53cb831a47ce03591f29dcf021c77353c58bae449a9e1c5cd0ba21104b3153bf8d6a61e4b7153b9b0f213ca9dbc057006629f41d4851ea37f1cb4a8a4283850646fa9dac37506e630b29d8c14f2753056c2e653a586ca0d6466c4faf9f5e598a9c9d425156e498a9bccb4b161a2d2459c900716454dde0b891b28363121c33b81b115054dbe673835319454566a399159015d03560c480d4a6cf11c40c0535fa00a19e29accfcd2683594c7cd533f85b20db299dc7232ae54cce21d93e2a6632d24586835d16714cbe21b96e2a6534ca4847532b8dfe1c4c3888aa4a65340bc305907ca64f02b40bf530b8a1605c42404a37834628da97fc35d033d4bf653485991595487e2cc8c04a36746cc90f524fb28e423a5b1d24f16ce166c5b14f9f873a3e7a97dce0f1f351d5e3ab850509ee140c24187168eaf36ec3ab42df85be06aa7a9c59b1ea54a1621b9284a5e70614a1952f1811e02ba0d0c23d057a0682977d2ed02e6120a04fc43d013d4bb632f866f08fd41de5419077251d427e11d8032a0ab0c2c14a49bfa0aa26fc1cb909ea5d301eca7852d7843a2ffa951c13d25454b464f695cea47f29f496840b98e3e236405c4415882a0fda3abd4d30901185e3b197612fbe48fc30b47558eaa1b843ab52d5844e5742882c5df0bc2365a0e3d35b038e4412969c72d32d94b46396996d00654ade18b8c83078638720b1d2b72fbd006600c964502c54b3e1af8be4a5972a3425d52c5992e166c64752c186fa513a95bc53d29e94aae587835b163d4a8eae6856ea53f1ca428f528f806629f41d952878b36167c695509b86da05f2828d051073a0e5c84d527dab020db2016c029005949d63479734a4db11640044e3b80565d626dcc0111b7239bc73f8b191c75496e20a92fc9c3b1c0c70e402d805a058a7ecc4eb09ce615a7d3cfa72ca63f62927c5990b3e2e2a5b8cb7516e22dcc59e96bb16dd0026004924f001f00f43e087cd08b2590c0079392a49f1f34a81524badae00ca923c243050148fe1d783f0878300ec2f98409078102dea8087d5016d48f67df96531fd948de35897e7020148ce01c95dca4633e7c1ca8faaa45b533cb04465d8e62197433482e70c0d489620287d2a4473d04b168f8097ff01445ff49b19fe63ca44d89078a4435914057521fa0d60e6482c511ba23644a4201910ca23710341ff911aa0a341441ca906ca43b175c845521b842a086c17852198baa422a8ccc4192331484690896c0a42f422c90ac5d5210947ce82c839520e9476e84591b98bae42028ccc0df233146de98487212915030e06180e2a3670a5c8d951b58d5e5e7a8d9c39b2651026611b8099051d46c615982f09603091458051ad9f7217547de51a98baa44ba8d2d3a107e246761d8851ea3335914b4b42ef809e0bba8c7c065039d46063a282b3062945e634692aaa2ef53042b7517391ae5154a66516f882a52fa8b6c03d272545ae2938aa0a2cf3c3c3b187610f494536202966ea2971d8c3b285cc8907197c33784828fbf123cb1887df059145263d887c10faa1f34b3084c5014d40d681a81fb20b14516a71860495fb0aec57e51438e8e1572882c3c700653d168a09713274200c4b9a4df58e360d841918df52c45074612e81d09e7f44148a18f4508a23cfa8a1c45308aa441a882d1031e82116489151019eca123c83e4f218406081c807401b880a006a4c4c98914b73c8452d50ff898a176c45188a1115e489cc628752a16f15944489910a147) (ReplayFast.packedGroup 6 0x18c1978bd28a6b1c5426d83dd0e7e22148f88534ace7089c3af9778a9c71c94a71566f8bb2435ab34d26f1c06239c32598e8accf650c937565f8c4a0f4cbef819eacb304a4b49564f80be1ef446187a9037218c2b22c19f29ba64d2a37c37728de636ab1eca952f5158b626e89dea46b1d6c34f8223246949061ff92408983014402b84c0862f0c7418b95cd14d9584e92a86d4abff178434d8a58a8ab1cfc39c8da087d71d24bd9963907d65152afec2990446093aafdc685214957e634c83dd10e622f424e98770f7557dea2e9447286a2f8aafac337033d57a69ad8d06abc708b41bb94a8a59f08cc96751b58e1214721f3c63b07cd44ee38d874e9d8b1cd439e8cf0866f1d248da8ec48087658c1b980432276477419b55df8d3e21b2aeed141033d576634e886ca8a71cd4a2955d3907e48aa1fbd1bd07ed02e615480b894a7177c5295253a4a6225a459c71f11655746bf991eb27f1571e39685fe866f0cdcbb855bf8d2256fa29ac5350f753b3e26d8ecf05a533561bb8cd482bb05741bf97891b8e3782ae0c7231c5956fe1e7872d2e6956ee22384451b8e00ca6eac1612b1237520f3c3dd03cd0e9676283a49ecf1c1c7b355b983665a6aadbc8e7252256d6984876f0d0a0a029c9c76509ce407a607c723181d0f9e1f397b295c72b8c9c955b385660c72ad2c6250ea955ae38d956b288d568611a82a4ab3b59dc36a558daaf611fa9afc6890bfe3a4c35b935eab0f04ec92d55859342433266ad45322fe335205bc049016d55ee331866b0da955e62d198d8a53b0ca494e528f951a4a3aa09c5a3282552d6cc698caa33b599c8f5919ca12f52d484b839d20cd501e5e99406a17343d41ca90b8aadf07f4103902eaac30aecab0448380220ed42415561956e0d3a2c1c5830b255576c819260aaaf085c1894f678dfe1c4c3888f66aa672f5c2b28bcea0e30e6c1c890709e8317647a0553186aa57aa320c6410c7e01f2a97c1a92e0d54b604180871e290416a8583430476041401955258cc619ac36c533186b24cc204fc237013d0a3eaca828eaa43146420c93dca3834e848e0960ea107420c843551f899a1a9cb2f95a6aa3743cc2e990f8aa2b0acc8e144b5896a09da829d84120a60e748375507a4c21e92a5ac39b0732415aa51c0e92d425e4aa46d74d00525bd29ead9a520d60e4483a52aba1ce0e6c846509d9dce55e4a415095a13a431c1ca9094a13b0e441cc909c8dd30374b694359a5560d641b28b5a800729f49ea803280031ba400087b10fb2000ca405463a25a3fac2939114a1071754841521fab2a4014b824dddb182487c6ee54238e12145a85dd0bb22621d348955413b1ae598a774c4531dd10a3e802828ea8031cc4a9653b182ca1462717c6851c5d4c7633c809332994b3e0f7828ea40f64fc5ad51a98e36508a482c735120a1d428c8c71d0ea144867ce851895c332543138c9281232b840484f278bbe1d7c154974b22e90cf619e8f26a23b137476e50e182a2164a7eccfd921c1438e1af8bda81233a4404850dba91a5dba86ac399072257d43a94defa63a6722575d1a922651b0634b846b8d0a528a07dd17d25224082048c0fb1bde11ac04887a533910246235941308d603ec3b287a507360e6484590bd13521b2c07086c128f20544575809102fd11ae07d8def08d5434626b84d500f911ae3d2931d01f643440a8817f08d6598a868c9a92a053dce03c94b49e6b1af48684f27a242176489548b589ce4f0c2c744bf8baa43d219ec5d50bae447207dcf27067a03ec3b384bf21b6176486a90e521c21b4c36686bd0d8e1724255906521c642cc2458f730412103c79a96610faa500225fc33d01f612fc45a50d18d8e42ca45ac8b5226542ce06f96d29e4f0cf479390db21c217642e484cd21a93c9e07d833d1e4e12fc45a4ff78bb242ca793c92b0b9244ca45ad12b0bb20e6c89088ab8da6421a449c4311126628219ec0fb067a12fc7ec433d81f60cf43d291a90b920d8c49598c0867b0cf407d87a523524ec48c88cb906be301225fc5cd2762481a19ec7a50b3203ec8d485c912564ec48c892cf258903ee86880fb067a33f46898cf3097e436c87090e50bb2172486a86d3099a419466c83970bf34d4444c8e8a897f03ec793433da1a203ec7fb975728c6682426e835506a60dcc39e93ad1d1622ac44c833d178d03ee86885f919fa344c679859919b203ec64395071fb217248bc8a312eba0ed46828bd901421a040df9175115622d48aa8823097e484aa83c35f17b103ee9ef811b23221c5427584e90a320604c8a808f006611cc0d497bd0b9203ea2fcc5f92a294656340919513c53f662ea90dc8bf34344a318355180a6824a83873d06e61e3448692cd1d1622641aa833d89ba4f7c08d91910e2a3f6428c8141322a05341da833d0b0206cc53e86e70c9607242fc8280aa0f0d541a98bc6a1a3541c86894138f4a4392868d5071e4f1e9489683910bb243e489191331e4e17342e49115031a064c0ca848b1fd6149ca094ff7a1ca436c2ec90d521c21b4c2e685c91e4e12ac832848b21a23dcc1cb90c9031a064c7fb95fb1fa9541e2cd95072a2a54661b18bd0aa2b1e94a8155078f4a0d5ca81c5d521bd53fe67384c519b153f606d98eca4971af49254499898a1262a3bd4772885391e331866b0db50f0600883c1137a))) (q (q (ReplayFast.packedGroup 6 0x83e008803d1e22399ca7b8409100e5a320afc11133c6006c03a86710e0e1c4c0b78e352e064b8c0af836b2f720c720afc7070cce1e8400887a51e22399c204804d1c6d01d6088801b0e0e199c33787130bce197c2f485ed0dfe5c1c06e8177322a2b940b6815f2bce083c36984750f321dfca398865083e63b4a5f915900ea15b40cc82a126f1083e2d881110bce17b4b8381770ce205b400883b52c02057c5728713322a524caf38713322a179c7208df91c523b04744820313f6383a0afc11102ee13c2088c5e702be04441078b011cb1083e08896030222057c580865f0222199c0af86d908ea037c389991515ca006c33785e92b9a5ab4a5f915910ca47b42b68075292637e48bb8e12822304440bb816f0cbe199c0af86d90bce17b48e295e103a6399403d8073058a21942d792e909b2148c245820f0e0e1c34179420f802200f4a458e5d0f6248cc42e82c91bf9044608887790f4a083c00d86670e260bc493e42f380ea5022107c01b02221de438387a5307a0bf40b781770cbe199c0af801b0db21c1c388870d265620542b08865083e4e0a0afc5e70bd2057c10c8643084621920afc15f2c061c4cc8a95c882bf04442f4801b00220ed438986ff0ef2677c43294fb05e2199c93e87a482233c3400dc42500361b4c08884250cbe006c36882f32916377c3339a0702be1504ace415fb3c656f4008803d076a3a6c788815f205618d2088c42500361b4410786d31cfa1094088801a841f006c212817502232c64432401b8b62044400d8425041e373cb2e95c28d5700441da87130bce0bb4a498ec12eca53b4744420f9c1a1b3cad54111884a006c1078011076a13c40b9816925de141c08844f1b3c61c4cc8a94c510c9083e70684f100220ed438893f12b99006e2d88425003605d4cf1816f0ce21c4c178820f1b9d19c67068864803705bc0bb842533c605d400883b52c021c1c33386710e265c0c6db82c51c6a006c971972f2b5a377c18e85410b4a0a4c54d947904ae0a540c8961f0b96039424586ab109e21ec7748db31c1e36ba427c011109e1f940868dfd2c5e37c26e7c6670cbe1b5200dd70333c61b3c00d4db7ae061c1c33387130cbe5724bdc831d2cba1b5258cc0e1083e2b0254dc0111c0e374c77744258b6210942838a9b2c06109454d817315ca2c642f395db1cb12c660b981690e26179c2f69971163236dcad182ed1b7f524c7194b198cbe199c36d8a55acba2952552c21f29092a6e0ba84258b62109454d8aa516031c4c2f385ed1b9e074a552c8650cbe199c54d86d929822a942128ae50e26179cc8a8b012d5a580c09e94ab0add2a9621296031536109457294950e2664547264a9b884a21942f385e9084658ecb014425884a05bc0bb88650e0e199c38887130e1a197c37f86d92d8a2a942d794b8884b219438386670e221c4c38685e70cbe17a437f842332fa58ecb62821902ee05bc2d78aa52972109436d4a55ac0a3a8473944258e260bc4107c6710e265974cff411180220ed438387130bda17acaed81390436482408880331536083c06c946717fe4b8c18e9479084a0314b4f8b1900220ed42f397651d8229546df4ef1abb6580a71ac21b0e0e1c44389870d0dfe0bf4a338aa49ba737346e98e349b9f52548e1401b80223bc46e7970500354bf610d9484a48f4bf42cd859f14a138061ae8e009c9f0d5463f4b198022179c7858dcb1632393a76dc5e733c20a02760c0111c8217cc75f4dbf80223afc6df8e290812183a73ed5db02e6394e00885e71d823c446e78b191ca53936a498ec09b7300441da85e71d6e39f47818e4d33b6491a580cdb929262c02759c01107fa101476d4e6f883e00441da866f2c2253f403095a89c6f38247078e369bbf377c1078e5c9cb336e41cd8b009c67004401e8eb31c5236fc7208e6f1cb2101c122804d1c655cbe0ba8864960300442f38dbf1c822c0475f572380ce018426c4ea1ac0a0e6c750571f84021f0aa4ac011076a197c2f682172805524ea30949329295c1672981f91ccd377e02780491bbd5c0e383870d00aa083c180932aadff1ef44298604adfb086417655538d16554ab7bc60b15415b16333865f2d895bd6333865f0dae36dc36d56ef83265c9a9dad3b518920dc466d56eb8d4a53e2855c5d521555b8e2eb9050adc31d148e5559d826e5924ace5241891e4902b6fd0f30bb243d2b67c6bb2f3949361598fdf2301452e8a5924cad8b1504b6256cb94fa146a81ad56f20695b2635b86c30125464e2e791930ba149362e6924d0ba15b16a60965aad6f1a9c33c84a10db522b64569846ad63128492556af88265ab623a959aa9f31b74a7c86daaa37546c87a53dda7ba107428c45438e52150cba245ff843217fc0e956a18d4a1a9c2e756998e960c628dac6fb236911b66dd846ca2870fbc8a15697afe61444bae5593850a12c212dc25b2b2554fe39a953f0ea559be0ff82eea057080c105902a8bbb064c8f943478bba0d1a7a1ca21107d3d067a08f42a5cf199497355d78aba104428b50dd8c2a575a7b8c4e50a3d097e3468767087a08eca79425b84b6097a7acd03720b609747b844efacde43721f4c03309de0fa22a1cdbb239114e62a1853884bf097c7ac569189ce146aac9d5931ebd11b62368518ad1706fc3408252ad0b4f24b1256839a220dc463a51f180ca) (ReplayFast.packedGroup 6 0x377ebd0819e9bb71a843e84dd3864654fa6e7c56120a9373638d956c9b971e34a448ec49b93515c7df44b7884655ec25b4dc5ae4e05e225ec6a70979370e1ee90249b7f09d436d4dbb8d0619f46944db98d0a1a0c5ef4db7866e3d120f3c73f03cd1e66ad087989b6b4cf4144895680030004ac94db380025ac26d8c0012d9d36be00096c89b5b00048a54dab80025ada29cc0010a71097e000825e960300049af46e980021ba225ac0010969079600081e495cb00048594ad98002492a558c00128012a6e000931c950f000479a402d800200b213ac00104e92a060008fee94f30004a794a7380024b4252ac001246d1976000865c8133000404c49578002255a527c0012da5245e00089168f3700043cd44b1800212c250bc001142d291e0009788819f00040674a378002531a4fdc001149d27c60008dc293db00046f349d98002591a13bc00104ed26b60008df292fb0004ce348d780025dea080c001020121960008dda90c30004945484f80025b5a40ac001300d153e000854e850f000414347d380025bca3d8c0012d8d1e8600089f08127000404944a38002128a173c00105cd0bde00082f68f330004ac5454d800215323bfc001284103f600080fc8e2f00044f6447d800211f2389c00129a51c4600091688b1700042c5470d800247522a4c0010a911c1e00091c88cf3000433c46ff80021c5a1bfc37f18e91b66342868317cd1aae39881c91d2519c61d183e28cdf0004ab446678cca19b436a465f9b3e0f746bd45e9a86a17a231ac3c7039d17fe0158031088a29ca2f6c00106461e6c5a545e78e6e0c9c3158750827f179c3c64119823204fa2f5d4dd033d17a6a238b648bcf1cd439e8b7e8b071cd43a845618002595a292c385052113c62ff81cc899f1a7caf144998d3e51ba1fcd4b50971010e1ab804287ef0fe41fb4483aeba4702212c58325250fcea8f86dc87bf1c9479343c1885212620e3c065038d01d62d7807485e70d5cc28404186ae010215cc35329ad09ee384897c84f31abc967424180924522107c3292771074e2cc90fe838f071c8ff41118072453205ec4cf1501026e018997480eb0ae4558401b8e4e49d2008c685150d003e01d8a3680131cfc430400180123b4c02b8055008e019400883b50cbe17b4000800f08961494a0183c0801f003c00485e7000201d40308067003600441da866f0e1a09042cc84591ece36ec08d99af1f66026ca7896111b6a462c2e185f31709026e4d68008801f002413c800f002f148ccd7400180123b4c02b806100aa019c00d80111e063b8c10780010916136422585251379000676980531c4201446f4805500ae522c02385250001003e769805729160154023801b002200f47318edf1e0607fc1d1860b11ae1ec2004c01b00220ed400497b5017a29e2004c1d30012006c70b809b001e36ec08880110cbe1bfc00b845904f6372c3c294b92b51005e04d81d30012006c70b81110cbe1bfc179878502fe005c5b142f3803636ec7638523002239bcad4848b09562054b148ee083a7044400d809b001e36ec0048ec70a46107c08d8e170cbe1bfcacd817109161e145728ddd03a609ee2f385e90b3e16646c682f31b11074e37f801b0cbe1e140089629258a4e9475595ad1d75002604d800f003636ec0e994f1002210242eb827b001237120e9c01b013636ec08d817115ca1bfc00d865f0f0a175ca498eae801f026c088801b002236ec0e9841f1d8e0f7c08d84251b9a3c4478586d32b5a150473f948b2b8a0fcc00744258036197c37f959b02e21e1475f8ae52662170c78543df8222074c70686cd15b1074e088809b1c72006c6dd813b0022179c2f48e0d33d2108c90682132c7607dc1ef85d71dda397c6e295ad009a074a1efc1712c05074e759800e8137006c0888dbb07be179c2f6809b0906109408d817103a636e2241c01b0da63c1a212c01b022236ec1ef8f03084a576cacf4425803600441da99db1db5026e008801b022236ec1ef8f0308120ed42f3865f0bda17ac37f8eeb0226046c019807f1dfe56b476f83a30fa637240b88db10f0a3adc572809b1bca074c24799db1da90f7e00d85e70bd23834211963b2b3d0bce3138d8284f33854769805700aa014c00d85e91e06398c76f8ea72ded09062f385e914c229743138a56841f014402b809b003600441da92ed1da63bbc6f484511db2291a0afd7ad077504463868f67003716c400d807500ce044428380630ade16bc0af87070e26083c3cb92ba841f006c088806300ce16bc283856f0f4a057e2918ed300ae522c029806100a2019c0af84d90916388c6f58ee507be38220afc0671de50446088815f0da6006cb97815f14aa01d20afc01b1c2a3b4c02b805500a617a477d8e231b5645ac7724111803656ac03a87070e26597495d40759da6015c02987070e22179c2f499ab335e27645548a9f1542189c785401b803601d46d6820e80eb16c40af8075022205d477885e71cb1057e10786cd02bd083e00d80750a0e3bd20afc1110cbe01d40ba85ed0bce65c457281690cce1c4cb7a86db05da568c2838dbe822305cc03ac5b100ea057c088867115ca083c12099e30da6120c35542418222057c278420f8ce2678c729415f8036057c3bc8f0c82bf006c08899e30e26057c17886710cce17a42f6836d048209e410795810f49)) (q (ReplayFast.packedGroup 6 0xef62ee908c80ef01dc83e908d00d20c7c225908b01a63fcc1de8f65032a47ca1decfcd03ee0ef4acc94990fde122c8dc87cb137a59b483c8f9d1e510ef67e680ed009e07dc2939085137a41e471a850b0fc23e6c3ea87c307aa520a069c069063e4f2c846407780ee3ca4225907d03ee034c8408471137a41e2069d07d009e0ffc30795011fe61f5406996611ca63d92069ce53220101de225907d08f241e40fb89bc80d341640699081043e26241f98217201e00ec039807b00ee29b4817804d03ee1ef4403921d02da3fcc034851125f501a6807924f2c2e05dc0b9806881a7416410f898907e6085c807803b00e601ec03b8a6d205e01340fb8e1320f2493c732959b089611dc06988c129660e849c883bc9183423c83e9329074618c446083bc9ccb41644c4848b042e087c1f9900f007601cc03d807714da40bc02681f7261e4bc4a398ff327ce3d92709cf9d0d4e384a1f9d08f081a1024201908120f241f47ce83a907e5262682c821f211e3ca44c4908d032606347e68ff31cc61034207840908064204842907920fa14f47194e6383ee5a22726cfcd0fae3e6a4c4cf29042e403c039807b00ee29b481781a303ee41d47268f6513123f3472fc191211926260fb807300f601dc536821f042e403c81781a31e5241d47268f65211e2624842961b0fe63976a438e599fe6394e0c5908c9313047410f908f00e601ec03b8a6d205e085c0fb9359201e00ec026850b20f210248eb87bd0fe6201ca4396ed1fe6059c4c44e4da05e0204b1987d91026544a720c1751f3519c644586270ce138e6132902f060247ca177c20b05dd38de24594829c6b142ca668f9a9c6712949d04e2983fe0bec8174e2388160ffc202908520fa41e4259853d274138861869034819f12ac0674e1782da422a70ac2fd27a9384e74280df08e61064527ca4f0d125342706c21d0432403c10f9059028202c47068f651fe6021c7cd82cb0b32528a706c21d1c1a3ca422c90790a164852706c21d043e4dda4bcc9791e9934de2e9912e9a47176485a4c45879212024aec37312ba348c1d2873d1a7a1e34484917d252240845f1495d988a24248be895d13da34da4aecc45121245f469580411a7a257469bcc95333e2f8a622c37325024914939869f1a6e346493d8c4491bb3e847e988dd28ad382606e95509c0f54c478b4241810200dc1204d27854e636a692c4a5296534869e48c369a3f1d64afd436586ca261268ac6851bce5c341274cd18d4a5602646c4db0e2d31061af9715260e261260fc40f0f852f76b7d85a923252d860ba82f08dc70d5c1168e6b0dc61b9c3ce95d28eeb0584b1e469186d663e2339c373149915ce34c85e108621d7c342822725aa59ccaa088f70ae61dd2243c63725ba5654b4d43c589ca1cb48df83cf0d224af4ac78117272e108c03e853d015a0f143398487087a26b2570c12f14bf1e6c71294b70236382a4aec7610f350faebd9805707d517fe1b498f8874b49dc2ff98fd12ba00441d28c950d161cf42b2943d1216242444288af22fa47b45dc8351044e0cd437b86e70a5e14b49378753023a0f4c312831f30d618944ae8bb900221cf46498ae10c1632443da91ff183e5654a728b3a92bb0e94008873d0e5216c44ae8a4d8572158c404495d8e7a2f8c9d9999e90130aa41a9981110621c7c1918ecf0df117fe1d280110e7a1e3448588af31fa202463c43a580220dd41d298d306d617fa404d15d19ad17fe1b98c79169a1e1c9da8cd722ba23948aa99b1255e57d4667458fa43e565410a9824874b0da49419371164d00465b085ff1a4e163c00898fd1a4900464048d230e6a5d4c66880411a3e0e141d280110b2e576468a48098ed25ad440445ff8bfe2d844ae8a4d101125762c7873106d6554a2c7c95d0b1e349c52f85ff96c21a9469185ff2855297e4048b61149b237c2ff8d228b1f32344ae8d250e460d842c78cd105520dcc9a387351a45292e2cd88a68b1f25746928c8d17ba461447b91550b1e2d845258bdd230a23dc8aa943b18820dd4a298d22949729340a7944124ca310454a83751dae347a2c7c787149a165c2cd8d1f09ce056c54a858f24ca4f0a4aecc8d12ba55fc693495d92ba49dc668495d9a460dcca678bdc901333446208d251012348433e872106ae257469386a51c0e2d82404cc4119a2348c52f8809342e3232404cd251a461c6c2f78cd106ae0dc411682c517ba28143428e6111fe23dc48198172cda20848d387b90f9a093c915839f1012080c15781c48bff1e8c2ff8cd108f6347c692871b2fa6053c6468bdd06c20c8c502868511fa20c4457859b26a6171c68a86f32a6a310437686f721221d444c282d10e061894adc8d208bff292c692871b06ae382462086b30aaa600c68a8d1f0bfe10c42cd8c8d1be63f8c15483230dda138447e8831115e5db4169915b0ea2159c10287c29c13349438d86a51c0f155468a874506e21d8cc018d1f086237cc2cd84db13862ac464645ff8aaa1c5c68a84db086237ca1d2d7b719a205442c88d152c9a16fcc7e8d271a4a1a742358bdc8023155469385bd149a0544a5085ff0b2213d41d285ab1882349434f837700222f726fec4e50dfd37e6351863731f537ce2cd8357268a15e26f8c4e7156137ae391918506ca51426f4c7dd3241379e342876e9bcb1cf490984dd2475) (ReplayFast.packedGroup 6 0x17bc7c083fd2dba3dea12ac4892976148200bc0531e9e005c12a828d296e3d2a183c3fd08023dec2858f84851b046c12a801700aa014c7ae81fd00ae3df44f9874b09ca157428585071ef63e241fe828d24da3c52146c171051909560118065058a0954163c1cd1ead0a361cc8f7484ab005c0298f4f05960b1c7a58f7502e2059c0ba8f151ea23e24a96959929621fbc2cc969c802f014c7a780571efa149c00b8f84849717bc302424183fa24fa10cc2cd09110526353959a82230d7c1b08b1e81a700f402785f3040a5bfa067c04d26e501fe0bf851302f1001603f9085000a3fcc84696371f9a4d040028ff300fe4214742816727aa46cc28684fb05ed012618489f0800b01fc8428005019e422c8dc8ec7019e422c846807f210a0014285907900923d9404385230a8214f47e6907d01da0484a5883a307fa1fbc2cc9368819f01fc842850700090126002807f210a141c8ed807f210a0124742841f019e4232002d08d1f3603a4a6187e10faa1fb43fc80d321161f9c3e7803900fe42140889081048205240028083010e3ca47b280d700a2388c0bb8e0f27aa46cc0fb813d1c5201f4211908e829301240a4857104323d942e584b320fa0bd4a438fcd0b5a0bf4710424180fe4214291854107a9086603f9085009258c405a907d09165b42088d08b00fe42140248e851d02130c20f85db019e22944508f65244e45f404380b52c12051c0a4848b257e0dc451096ad0dee636c1258f2881a701fc84280491d0a46e420f908d019e3d9404380b50292122c2b885cb0a820ef203fc28d060e04442ec908100fe384c0bc407f851a3fcc12a83071f3603a41208219009241e4203888b0a460bf40698fcd00fe021c2938f65088641f2146c28d0baa385a146c241060e04440c085d9210242342c283071f360a341c783d5a2e63f321c7c1111c290a360248523051a172c7e684a50a4e41f2183c307071e3fca183d219023605cc7948255022246cc17e8fcd01da0c1c1988f1729021ff2183d06b009216c499842198222090410c8ff3060e4f5210cc2191f360e3e0b49218860f0bf47e680ed04323e6c088906b0baa1594845812102e61fbc79487cb0ff6381a10cc21904ab04449ea421984820bf410c4241a36604460888175243104467cd8351009204442ea908b02de16c42d285af1fe62e745c48b6501d217a47a988ff1116483cc854111822208667e6856522e504460888f29211a17642ea85672102422c0b78ff30106530c06982190aa2013c83e421982223ca401b908d00923a143f391d703ee0c9c82c8917026a1cc4197411182ee4862069d08d009203a4a6187e10faa1fe40a485710b96122c25594831ec901a6a889482809301247b28e5900923d94120908101b60444794803701a61f2c034908504323f3402580ed2cda112c253907d080253543f991d7211a065425593d5310e423cb29805b03fe3e6c80789b7205d090603485d9210904460248f6528e601a484285d9210211d490c40d38fde08647e680491cba3d92034c2191f9a01247b2908d03163fcc076811100d246e484580d302e6034c3e580491eca01a4840908d0316142c4d840d38fc601247b2908d0316034c7f9406980923d940348e19027a47cc0248f65032a423210cc0491cbe3d92024c0491fe608640c6908c843301247f982191f9a061c846421980923fcc10c93d48093012408d838e80930f541208fcd028202c40cc804900ef0e24a4386eb0fde122c03b4049828202c412081990b8a3f3407680870a4656643f787fb028e0f5412a98df0b8616e41c780692cea41648d9839920b21d2c1168fcd0a465664a4c84310d421fcc1b78e8109ca01241538307066a55bc41f88730f3a0fcc285853d0a0e41e483e908b08ae26f21f9d08506961764c4e4049a0b2012474283190fa61bfc4db90790a1a3c84b059084848309041eac255028202c483a8e39032d0e3e12a80871f3603a41c78fcd01a61f843fc908d028e064ccc0438f9f36521c1c787ee877b521c7e64255ac121f643f894871f9a1f9412a836f23e64f540698e8513b205d490b4255ac121f643f894871f9a41d4120c193211901de3fd85c90ae23b9a034c3d51f9a01a418f80771fe646cc10cc167268101de034831f00ee0ef47e6407780d201dc225831f04321f2c3f1966d1e52530c9bb8f9a843303b4088c7ef023d01de03b908c81a7530c7cd407780ee01cc03d82190222422c06984d92371086610c8f2900ee07dc253819121023f34711968882230864794806900ee0c7c0888e630bba3f32088cf6500b246cc0ba8f9b0222122c25294af09924202088c1f700e601ec26c90810222103483c908f082218e48e9421980d20c7c460908d00ee01ec069959b23b5034e25291da80ef01ec03981f700d241f403b80d31fe611e4794898904823d9402783f3211e08648078477006e0c7c8eb91b30fce095472043f380d20c7c0fb8403236647cc0ba818f1c99090601b824107e64202120c3ff04810fce02784d90916520c3ec87c114760fca4c4c4791e5200dc0698ff300ee41f40fb807300f6422c4c48f65243a420426c848b295e520c3ec94df1c1a423a4c4c069072a42340ca907488f311e41ea8fcc918305dc8d9447980d20c7c8d98171268111de20083f387fa4214281907880ef01dc1eac069063e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x173c92185cc90131bec3818731062d1fe602b80550d4651fa3d9c56520491ebe34e846a8f3f2b9c4e78e4915a91df60ad98be8eef10c437386f71be5155ea7393d90a32155c389c72d08211c2e7b1848f20fd18e66188c33268630b22fdccd719e2343c7a98cfa8be734f46bd93511b1917b60d98de28bd34d443ae842d044647a20c4d473031205e22eec025005600bc018823d0779164e2b293510b32225492b8885113e3404a48458b9a4258922bac64d0abf239c8ae455da83e370431285630ea915362a691908aa7189c9bf854d863e275a15bc731056e1bfa290c59b2c590bb65b082ec896b1a942a744b38882599223bce3d192d0d26506835713c90c3e2fd86fe801300241878cc90eee1e52187c009061e332cbfd8b46861f0d246138769061e3214004835706e62d1c1c2836d21990d261878c85200e2f12187c0090eee28241878c270f66332c3cf944911ea451c2c58815029e0d441b48743196e332465693331ea63252187c30f103a332a187c8e100132f140048c85061e32dc1a48c9508ee332c3d18cc906c63d4c656944b168d11de5a384b508ed0d261a484b3199612d60048c8506d249aa259c34906a20024642830f196e28243d18cc90d0a166c25a88ff11ee208492b8b4728960e0c0a78cad1bc221acc888c270cb2328414c82512fae171c05095d0869312cc66584b511ee495c5a3830f196e1e8c664859b00123214a258383195a053cc88834919421c2cbf344b5861e32dc3d18cc90b3622da259c7872ab61e9223bc00925063212004c30f196e12d493884771992556c1a8800909650ce62ba8338801312d423b8cc90ec20c3c65b8b470e522f141b982270a4224248be83390aea15343408cbd31ea56fc5188cc31942002465684e51225153626794a9305a309c34e8cc3066e3282290c373061e32dc3c792af0f1a49cc93f44fb907e2434a4444b588ee33241878cb70eee12d464a87a319960dcc76b8e8b121222648be934d23da1bdc5e283512a5512d623b8cc931e211dc66487a308ee33245e282270b660c3c65b8a03140e332ccbb83731dae243448492cd104245f49e683350286051437b86e7055e15e495f864b084e10cc65087af2eba1a9c266880d0142094c1288201052e278c0e244b38f46332a23bc357168e33e423b8555194111de23b8c2719f21a941878cb709665fbc65644b38862166c26e99111be6226c373900c88ef33e41878cb72f9a32b47a984dd192a4a2465091fb2a690c3e5a3830f1f461e92187c777141216ac4748c850f46332c1b98b47308a054465685910e7a32843c6869d121a24248aa917d2db6325423b830f0f0911de38c88f726961ca4664430f86a25ec4c418bc480930c3c02444438e96000441b844317121d843cd84431682110c5c687610f3625f4394844300021cd45a9847706e6158c2d88808894f0d44c69447788ee2d4a23cccfb064631fa23bcb89168220dc15c8b8c8687556cc7c83d0835f1d2c1a140fd8e3e0d7c9e0409787a65aca000c5b112fa110c27287290ec265fc2e78e910d165a843be80fd0e0e14f41b58097071a000448982bf096245040d784cd1b662a1c110817b0a16006c947847908ee25c204bc97d32fe110c2e78e9106a21d8439480fd0e0e14f41b5868b0efa5a842728913057e47c454688650442129c11e8093012e632c366941f02f6142c00d847908ee2cdc5908b4b10722e52253c68b0ec2129c258c0930089129e15387290d1613943b08913057e47c48a08865058e4a3c11083b508f211dc5cf8b21169617b44588b9488f32ce45ac819f161e2d5419198f288ef0dccc0a9019122250f49228b96835f008496540fd8e521a2c3be844332fe173c2728761035e014c2a98551122e158407e8913151a173c23b98cb096a5b8c4df44778da626fc2ea9052835f3a44221997f0b9e1ca49ec81712eba044c34594db09ca450c9cb87610e96244c37f861908ae0ef416383c7008a06bc91c83132c2a521204bc0970961115e27295d6888713942d18593088a1d84223872923124ac4c5285b7135a5c8c01043438c3226b20d7c343035e0e34022803287e70be42ad43d58e6a19ca1dec7610d1621921c7c73514990c1e273871685eb656c3b7409f8156027a163c72d00660f1ccb9428d8a9a157a10cc6fb2845005e10c8f75002e3dbc02b8f7d00aa3d740298f4f00b20b1c7a582e302e2059c78a8f51060e521c01b828d0fe63d5c0fc91d6858f014cb298f4e849745140854219804601941258219058d0a360328023039908660298f4f00ae3df402a8f5d00c6019401d81f9051a3dec1de838f1e9608643f3919905ea3e021c7c173071d0ef61468f7b00aa3d740298f4f1e2a09247188f4b0a220e3e28583099f1217547c2428d80aa3d740fc803b00a63d3c02b8f7d00b20ff41468f15049246343de8e3108b21f2c7a58f892bd605a47a8428d80aa3d740fc806300c20194033922100ae3df422589bc84970b140298f4f02363d2c24487e710ae1f8c01c80171ede015c7be80551eba008c02c966f1f1e0a347ab82db06121ef40fd8005071e3dec1258023231d0e3e2fe97068613015c7be806300ca37b41fe84011ef63e142fe94cb0e250a3616280531e9e046c7a584890fce202c01c80571efa01547ae806300ca01640fc81a328d2071417a91d71e2a) (q (ReplayFast.packedGroup 6 0x782130c02107c907860108051002e0dbc0328067114a49cc4868909117a09d433987af03c22b7c3fc864312022bca11fc7f915e5078694892cd00420dbc0328067047e07843fc864283c34a4434e875b00a2005c02b8055223618841c08ad50bbe4c2433e8ecd03c24434820849122c609844ea837905450786028801700ae0154023848f091a40f48b1826103c108fe38d88bd0eb60084028801700ae015403280670c12190c4808867122a443424695b500ae015401180651c5e073c140977d047e255248ac48f0c164102433c86728d92406313994110cf123c89447af804209d433987af15fd19ce1b7927312124a4448588af0d3a19cc57f891515b61c8433e873b327a28d41bd89608ce70dbc02b80550e6a19cc38d89050c4a1b743108297148628141ab89a326fe28b41bd89528ce7015c02a8adf23224dfc312862115e509d61b79273121622bc48688bd004219cc57f827500ae014400b890115fe5514579868906de0bfc4b880530eaa16242b18867155d09d6010954515e61a2402a8053063e0c8c50682b32d3209d4cc58aae8ce70084aa2836f24e62424948893f0ce62bb249fc69d127e25841bd8a3508d6269a3d7c36f24e62424948831f134e1ebc8c28a35322600224bcc2a5000924fe344836f24e6242c457890d117a0084028801700c2019438d8979127e095c13a82a50c4a001412e999092f31a7448289718c4a09d249fc02126c60dbc39d86892a8a17bc028801700a609d4312858928da66442478fe5186e24fc8119681220625c4428860492e31fb440794eb024124feb0b94bd13fd09d6030805700aa019436e92792af609d41524901a162123c85448a586de2a2c547943d12124a44452481d80a2005c02b8053222a3fac8919001091e526225cd3bd15710086010876909721e923cfc2bb2575171617992af149628a225cc4b90f261e5c3b18bd300c601941978dd1156116fe4b0893b2686252a2a1c4e50c310a8e97f89a283432a4c9ce8a70804312e448080210f4a66b457981a1159625a42e285c7155e2a3c2b284dd1c36131434c83dd2d4629a48a9952915bd06862df89688043008425c403580aa0144354829480431e8c02b85b131a600841a88369006a497c49f96db09ca0a8c0d0930b069506860c6836f09ca20dc01195bf00ca018c19787290b621a2c3b08061003e014ca2f929f0a8605ec2b1853f05d60a9c8e887f903410a8e41b91f0806b1e8c2d8802131a60da41a88065106e008c0e6868b0ec200d400d8f0127fa189435b91f100c2007c057802506de06340bd850b0a021e7c2e185b90c3211243998679044220745008a1513d227944bd82a313ed207661b88e522aa50f440e8a928f3f041c1b789710fa60a9c1c2870b0e3e1e7c51f980113c11e7e39a879e92e30dbc00f80230e660e1411e8679084e25e43cfc71f064630dc47388e522fa20bc8aa8dcb05a60aa451f4035b1a60da41a885b100421ca441b868b0ec2018c02b8055004a0144029806707a225c401a879f0d46188c4a2856f04311e7e012806707a20194031832f00420154029879f1fea086418c4979940228544f489e522ca25ea3cfc36f00ca018c197801f004a014c03385630ade14fc38382eb0b8616e4153844903430e140d0870b0cf21e7c34a871f1ba65c5c4d74971804a019c1e8872900c63944aae49438f2e47c2480c90115fd24fe2d7925f00425b6c2e44901920224563fc8aec92031e8c582868b255e24248be883723da269c0048369333e28d247ac74b0e2a1862460d25f1275229650289868ce71c6c339481d986e239c472917d22aa3db4cd88a3e8e1728544f28499136519ce97c89a28973014402b84b9114a250c0288057097222943398a8f0e165b3453b9737143a23042cd881d028256bc44d889920322404b9f836f284d23067d18a7a914b1c2c4529353335a015c4a5895913ce251c1ee910b098a4d3c49d48a58e16015c02888a533663e0a452c6730e162304028805700a625e421899ad00aa158c2ac8aaf122a2a842cd85e1337a2aa438d85670e6e276c2d7801126aa1314473903f221622941208750918366b402b80511182166c57983dd3366442c2e98f829183015c02899bd335a015c02899b31f06159457685af1266298240ec3892b111de62d78a708e171e94339c05100ae12e402a86730f462c14549881d0d6e1b3c38588c111ea40fc7bf825d13c24c8c1458235135e28fc1aa90d7070a1de401048f5960a018c0288065098a123c53896b9142a0cbc1918f6a9183014402b84b915262c1403180652216131453896b9142a0cbc19190a6903b014402b84b915261a2c02a802300ca188457d881d0c4e2b9c3938601114a442c26298dd14e1229602a80510c163d6c247903e903b015c02891171f16123c8924673903a19ca41bc5b10687008c012806706d6269408d83431c3a527a40ec05700a666dc41b80570b6201443c3802100a6229499b890912f2489cb298fb1023644f44fb8431103a560a452d8fd13e520de02b85b10d3a1e1c0108053114a20dc39987350e7a58ac55448a580ae0144cde87870042607c02b805100a60bac2ac8f8312f2289429385d3221520de02880531e3e20760a081988ce716c4394805100ae12e434598fd0f0a2a2c4f783690e6a19cc50e470b80ae0144385907a902b) (ReplayFast.packedGroup 6 0x4ce44f3874309ca136430c88d30ac6057c82391150bb6228c45088af244e4a449de81a103f22a14545860d0c1644ea0fcd2bf0dca1bb44ac89610c161d3a0d0c06300c201940338abf158a2ae4306871b274d057e3b48964808f057ccd6802100c6019c550856f15521c6c0d0925f14ee1a94023859b1532545c9b092b10a9e54745128a9f028208844f982a90cfa0d6c23240478896015c02a804700ca411c88a913507b60f5c3688939000a441c0fd916c8343057c010806100ce13642aa894682bf00840318523034259240af41afaaaa24ea0d0c5230042018cb248053034217547f341a18b361da4cd68051002e00840308067034214a42958527225e3be40d784d90d4a07e4a8b93612a3a153c110824107ba124424989c714662b52120ca1d14fe27bc33e8c0e83f32afc1ee8a7a835f16ec92f92468343015c2ea911082bf015c0299462804b057c56781a11612166c0fc8f090042130c00f802504ce1cb41518ab509ca09042b181ae84832ad4582871b0b36090431280572aaa176c53888a311420f3c4579227291e1d3c37692be854700840af8acf03422c240fc859b00ae44540298feb0986148c29391332aaa172492f8a7084cf166c0318067160a099c55a856f19dd099e03280670482190c35c89448483015c02a96f1226a2bea0fcc1a11612057c01085af14e20904573872103f109061208a1503422c240af8acf04ce1c6c58242678b5e29c434180850b360084261934b04ce0e0447f8afb0c4a483c58296c10e6e50b46e6424183422c24391824102be2b3c15183818042130c2d795c714e20ed4908934a8547057c56781a116121c8c120826715f6166c010801f004a18943688b050e6e16bc042872d14e21a0c7018dcd156a158c38281ae84cf015c02a86370c4109060af81a100421de40fccb09159e166c57393bd11ee495c47e88af11fe483c2ef891b0986018402b805500a60194033844b085a5b049a884d907722ad49218b0515f6190c39b86270ea238ec4ed8241209506860af8acf034216c401180650e564e3c4d781cd142a2b9c0df90288343166496d8a7082bf057c0d0806300ca018403385bd12d906869b2815f8042018403384d92db6018c030806500ce25b201ac74506fa1e7a010c021034200d40af81f900ae01441518a9306ea27046e38a9110c20dcc50e415f804206840af81f98e8a4b7a0afc3810eb200d40d0802100ae0154028815f1526497cc658a71084e11046e38683159e2784582871b332a005c764903b04ce23fa0afc1a10042057c0fc827582363eaa0fcc15f058a068401090f300ae43bc1ff8051002e015481d80531fb60e0401a80470072122487d87e10fce1f54431966f23ae520c26590fd03f63fec2cf844b0d06001487c91a90d76161413a415f83420084879805721de014400b805520760e0401a8047004601940af954507a23eac01c8451248207e40e6901c88a3014400b90fb08a21f64a418ffb0b3e342487c8585157e40544fb445180a659c47ed43d183420084879805721de0ffc0288017006a0f4422890eb0a161444a8d43d1899621dc43c87d50f96520cb4a8ffb02ca3ce20afc05721de014400b80552076011c01280671f66407401d81f902be43ac1e8844b2481057e02a903b03f2015c87783ff00a63f6c1d1845b1f5611440af84ca88a3114422990f902e63ce222dc3ff0fad0e0601a81a100420f94547805100ae0a8ec658dc708b61a9c36d806100ca0a92130c373147100d60d082a31522371c430802100a2005c02b85c7006a09844b48a392ff60dcc1c042a380ae00840d08051002e171c1518265006a09844ee40358342008401a82a300a2005c02b85c704ca1f6c49388df0ce51f6ebfd82a300a2005c02b85c704ca66e424587da8ff727841b989ba8fb7018c03285c90f5e27841b989bb17a65edc19747af82a2371cb3240358546014400b80570b8e0994b5f80350ce7018c030806500ce25b44938dc7152221841b98936806b5afc1518051002e015c2e38265337216e433986a91b8e2a4401a8861128a08843d78acf147e26bc57d859b06ae1a14c87945c8f5f1ebc1b98a288f5f39a4342804112fd19ce4f089cb008203444dd45c7a1e6123c87741e1844657fa0d0c1e103420e040108261091b5fec4b4438180420f9458442a380a2005c02b8055207a123c82041a183c20e04031806100ca019c4b68057004201440f082a307022a4ccdc801700a6063424685230b722b3c2cd881d0342123c7f28ffd010e566407687ef0fe61f2c3fd87db028e58241ab86f321b205dc91141a1960a1c6c02b910d0bb216bc0d0448d80a2008454980573372172455a8b050e36018c033856f0aca37bc2d481a0870300840328067335a5bac032806111be0a92151c1e10042015c028945924be632c22082a3070217042e385bf128d0e0692f806300c201940338b0514e22b3c9a18ab50b8625b2151d45907ca2c242e3896883c30084028836f00ae0784a2c925f3196109c22083e505462bfca1e8909244e2b2c923886b155e170c4b442a386de497c028805731961104353827500a2015cc65844124be0dbca1e871b07f2189439a890b115e1d441518909252228144c142a3863e2424948920522c20c8c1ab89f7322628a213acac514c24814957878d0e66217a0f0c02107ca))) (q (ReplayFast.packedGroup 6 0x46c95a8a2c802f009415987870f4a06bc120805500a60c6418f815f008e00d400b823e84830b14031805300ce15bc291811b27ae1dfa00bc025002e2584562985504ce2aa200bc35700a2005c02a80532e420e7c12085d51fce0744821424190da19148d4423f85d608fa0d7c15f008e00943c387a5006a008426180630e121d2c3a49649035e1e3448787b704ea099c1308241315509d603180212c920094020949b126e01dc51a426780c60084b2480250f0e1e3417989092522098499a93e500ee23042e84261aa3a2b1203bc051002e014c99a856500ee3f9a0d7c025155228944a38aa100821c6c54c924930b200420afc047004a1e1c3d282c500a63f6ca2b8274808f00943c382b3006a0dbc13092bb0e960dd41b987fb048224dc51a8a25337e1ebc514403580324dec33b966506ce00d4023928312d1011e00c940d06de4dec11a8025008e25d44e583630d0a166c8fc8772808f00649bd848b281a0dbc03280612b420d9c01280530d3e649448691d9008e26541b1829904de3f2484e8ff0808f0094c928909240a4a442cd88b724be260a01ac02500c200649bd80652b420d9c3c392830b9e1e949554019804a1e1c01080230032165c01a815f0686011c26681af0482056c0a782b506ce173c955949f0d9a4af2120ca3905d6166c11fd51d145106be0108019006a165c0af8343008e06bc012814100c2015c02a80650da218841528241148e08fa120c5970042008c03284672806046c70e8519322a0d9c175423f94720bac0cf951d0b8906be00c80350b2e057c1a1868d008d057e01a801902be27940ad89f70b361664506915113d1057e01a80190b2e057c0d7823f05d6497c50c868b0b3228a4aac872902ce5a4211fd27702bd06be0af80350032165c01287870042018c030806500ce136419781af02b6053c1b487830b9e1b4c84b41af804a1a2c1758a1d146a66c448588af22ba289427285f482bf006401a804724be057c0ad814f12c9057e01a8025147228744bf80b70d3a1a148878a34808f491c0ad8a390b3e286201ac141035e00941b980352032244402383e5004a0dcc922802300ca07343c3802102be1b345008aed134647fcb8b95e4835f00642cb8021008e1cac36394da808f00940a08047004a0504179404786e626ac9e690191222491411f404380420184033934f26ca136201ad443279a25ea00cc019029e05440238141004a06bc01a8a2905e62b2a01ac035147217143fc819e806b0dcc0218e8b223a226455785c3006906be0238019031a16c4345802100c60194a6d832f137e1b4c3ca4019808e0504012878700c6018402a806500ce06bc00c894b102a25649578909114e489c4b4857d06d21ca421693bb127506be0a0802502b624dc1b981af20322444a1e8960835f4f344904047804a1e1c02381af06de0dd433941af808e0504012878700ae01540288053035e252c0ad8937048243dc1c6914112b20bcc8228fe91f0e444c922860b12d207444849131210e45f4362944329b624ba120c02100c2019c2d48587098213620d7c0470282018c030806500ce15c400c81af02de0d0487b41af804a3b7437693f531a625a2023c141004a015c029973f02a2053c1b7804705d628a42ac911d1449011eb9f81510282011c2d88025035e0dbc5658357070a272c66a86e10dde4e6a023d73f06de09040234035a3c600d2120d019122200940108241248a2afc0af9132848340644888841113265aa023d73f06de0094010805500a2014c02381af048241147f48f8703a222aa120c0210e564e3c7d981f980ae01540288053208a3fa47c39113204e00ec0d181d12c3a421c3689130835f010c1b78edd070a210c4ee4047a79a265201ac043151d009601a80250042011c57d815f80ae01543668620808f00d4582802500421e9436386cd004601943948837135e073450a8601064663cc5734035806a0094023935302be250a023c15f008e250ccd9404780c2057c3d1802100ae01440338047035e27d426c8943269d06be05b99ad12d2256449b892f12c2252c4a389650e36511c39b82a90a41057e3d18021035e0084261951d008e057c4b48961135224844a389650d0a159497041af8ec6018c3cd964882bf01540298745071256ca05bc349016e0d4c51c40b786c20d22023c7430a850096010806100ce0094023947b016e155401084cd00ae01444fa9339008e165c26183e5128e057c2df81a082bf018c030806500ce057c2ed88a1244e4a440d7935109722b2a0d7ca69277a295a0afcaaf1532555400840b780424ce40319649008e015c02889f50042133434483e5335a155499c848b0b2e1d8c00b84c303f21b443128005048236ac0af8221035e2abc54c80111552555434193551a1a1c6c2b393e511ce23fc3a8920f2bfe081c05b8460835f1cfc0d78acb158a294434185651b9906be1338a6914c215940d74267a6a2495c44f85db03420e6c7a942418042011c02b805113ea133434483e503f266b436880050aaa4ce4358876325321c241208ae504ce296c4c18995131a164c4d3426786a224ec4b489471ea6252a120c02300ca5a049f881cc83f31a24ae38f0109fa008c032871703990686557856515fd057e55f8a5d15e62a849a18aec808f011ccbf848c808f66b401084c300c2015c02a8067008e) (q (ReplayFast.packedGroup 6 0x157460e915d11ce489c94886b118764d4461686930b661d84472887d29220f4c8aa8c3d266e4abc5ea8c2f033e1a5426687b1330e625c11e46b186c218e62cd876a8abb0c946188c3309ba30e439c98fd18761c6c31c859b0a861b7c3128c3d257a30d433e95710d89125e484929125f22e92192c497187a0c94abf8c3a892f0c9461d852318721a2c2ae8c2f0d621ae42b184e50e52453cba28517092e30d4c7e8171183a2e942ee9697064663cca9d9790892f30e41928c3b0aba30bc35884e50e6a60a40cf92af121a242c9668831115e125a35ccc39064a30ec2ae8c2f0d621a2c39a86b9186a60a40cf92af121622bc8ad94db18391ae6358832518761a2c61c87290f0a0d4439a87610e9613943cd86ff183a0a9c8ad832311ce20bc4c28ba48d630c942d88c3a8abb0c9461d85b1187266c448588af10622434966832518761cd427284978e521a2c8a78351187263f460e8ba50e3e456c1918c370ac618949308517020e0ed416b9175036647fc61a432589ca1aec6198325145e23dc92b88fd115e23fc439859b0d7230f461c871b0d6230e44dc89b526fe067c2ae8c2f08624afc376857d0ea61d442b385d90c4a18bcbef83d3329e125a35dc6b90ce630f2358cc3906461c5c60e432598721ae461e8c350d6223f445786bb185a1c142b385630d0623dc92b88ff241e166c38d89b9136a1394396870b185e639495f83b50dda137cae393f1077e189460e8853064a1d42385c7430ec659ac2e085610ab51c1635c8c3d31c21b16617855516491aee35888fd115e30e438d84e531ea16bc0cf8737274d1ae661c871b0e6a1ae461986df09b61aec61a86c51216481445791fd18591aee35d8c1d18721cd435c8c330a4619f45178e6911fa23dc4579155255e266cbc846c5987266c49578c2f3052067a35dcc390d7230cc2cd871b02361aec61a8ba50d0a4fec73488f7185e4554c1494148d7730e439a85230cfa28bc73488fd11ee22bc8aa92af2f221894159854c8d7330e439a871b0eca13b435c890b121222bc94893e5185a4d3c2d092b1274e30d4984815928c21cc4a8e80750e0d1ae661c99b1185e2b44a0a46b18b3622dc5d246739f462c92336c37316b119061028e0e8c430834aab422b8e962ac2045c08b045a08ac3ff46198dda30da306c15111d518063d188de837b1c7439a837306a60aa41919717036e551c2d4884711ca06f41cf8c370c5a20aa2fac35d044e34522e3c12f286d17160d9976c8b7f0d84c71915c8b530aa41b98353331e274a2d3d26f28d64aba2c9c6e70dc20d54a9c45598cda199406d871089330aa41a984988a9f1ffc2be45438b361c6cb34452ba6a24df48ae42b7a95e09ba00bc017056d0f1600b83c4858f005c16343bd802e0ef2294c0170ee913ce00b8b188983005c96544b9802e5b2a1f4c01707d1041600b81048943005cab04493802e1902212c0170849124600b988e8007005c0014091802e0242246c01721a100b600b802c8543005c1504467802e427a232c0171f5d083e00b820e88c3005cb9c445b802e2b8a0d8c0170361114600b92b68887005c91f43d7802e41da1e8c0171e610ee600b894e8703005c524412b802e04aa1a4c01710910d0e00b949c8683005c70242f3802e26b2175c01711d10a8e00b886484eb005c6414267802e2c1a130c01709e5090600b8afc847f005c57b41f9802e2b5a0d7c01715a5068600b8ac082bf005cb5340b7802e2af203ec017156d01de00b92ac80eb005c03a4067802e2a52032c0171519018e00b8a8280c3005c53e4057802e471a019c0170065015600b807c80a7005c4708cd10f2e1e4c3d08ab7281d014669190ae808f3f9c2ec8fe4808756bc2be842d002100963528678804350a42ed401f8b5e4f7a00cd12f334e446200bc047003e005c00c80250f0e010c2d88021004700049e14021804620dc03281cd0b620094010894b125e248495781f9121216648be893b333e556c1b48936808716ac2b880250f0e110c9e18042808f007c3fc8958806b00042e6401f802e20dc00b87f9003e0094c0f819f23e228041c282a906a612644ea401f802e20dc012873b003262341b79245121245f40128017303e0064c46838500a2014c0cc836f0f0e0084031806100aa0194033868b065e007c26c80570b661ca495480470f0a0a9c17583510e165c2c0db8974803f005c028801900a6066434587610042007c01184a10069015e3b080250f0e0084030801f0046019c26c85c90876169c11e8ad8808f015447a92a8806b12a411e8678802f009400b80350ff22bcc39d804723e228341c2837b13ba02dc0db8a38808f25a401ac017004a00640318065065e47c41b7807706ae00d4497804712c100d6012805500a6539402b8009006a26cc39a95de80af009402b89910c9a2424a1e8aa90082479c5624077802e47c41b7802500ca018c197805500a601dca72837b1376279451a869f28a61c8c6e98909252202dc2ea944680ef0094497893712c20de449398431241011e39182a90e6a4d1a01ac59b0b3e27dc95889e8802f005c01287870f4a0acc01a874b0482150a01ac021003200943c387a512d22bfc0af80632c92068455780771ffd005e0128035002e1cd439e8a35155201044f68ac4802f011c01a802500c6005c020859b1a1228d48d48a190cfa) (ReplayFast.packedGroup 6 0x48e09d80b71cda108c0038e110246084c0e88e56824717942f080df1b7a048c72b825d1bd20772091c0df1b7a001c70884d30c2a5ba420a80310a46437412b919b0245036e42c8851102e1f540c183fb00ba101c202840907fa3ac47568ebd1d52070c73681df1bee078c06d80df1bb236f4c90966104ae09742458e572dd200c486e41df8fda077a0f1c5e50bc204ec10987fa83bf001caf98e108387060c2048ebd080a3ab42038eb110b61fac0038e11016e04ec0ef418383c637dc01e885b03863ac40038e110096017c0fb81831cda081c1008e871c7e0b948f04183800e3844025885b007a017c0fb81c31d62078c6fb813b10a21fb442e85e30bc20e0475681831bb203646fd8ea907c23ae424596e5290e389a0c1c1c31d62078c6fb813b10aa1f34428885d007a0be4754818301ba387c6de42f98bc6178424783e083c7216c3f58007299a38420e1c85b0fd6001c70881c303bf53346fb41c390a2070c713816901fd070e3f68007290e38420c1c85b000e38440258dfb03ee017a072c5031d6901261ce8e868017086c0f14007800e3ac40728e57009204d400581ff03f63af473680b701ef1764756400b81ee37dc01c800b1d4a01240728e57009a001c75885e50bc2077c40b8183042e070c73681e31d5a102c3df41e38832038400e41c380920bf41cb8e9e830717942f080e51cae077c408880700163a940248135000e3ac42ef8e3f0386060c205840f1d5a3af405b821f1cda46641228dbc830717942f080e51cae077c07b88171bee00e402687be81ef002c7528049060a0be46d387d28017012417e8e9f026a039472b80071d6217942f185e10bbe101c0058df701ee0c2c0ff81fb1d7a39b41df885910a2205c42e81e304ca376496b84171d520f8c2918eb9032204c2005c0071d62101c02482fd1d3e039472b85e50bc2002c42c885b102e1fac0ef81e303f6095c1328e6d1bb203649c3882a8093039472b80071d6217942f08e8703fa077c40888530092060c75240499d0e039472b81fd0bca17840ef8811100e0c3c6fb83111c7e54540038eb11032230c0248be11d790c462f285df05960712187ce8701ca395c0fe8da706163a94280851510390c2e2f285e101ca395c0ef881110a6001c75881838bc6177c3b640ff8baa3ad2072c30d1d3e0c041ca8e86809317842ef874d0416103c319400b8bc6177c1df40079b4e001c28484f9146e15843fe8e86800f01246fb85e50bc2177c7528837000e0c040058e571086077c40887e310a6042c30280e52a1a3aa2003cea5000e01246fb85e50bc2177c74380ff03061bec38187ff1cae0c540ef88110fc6214ca6186051c4e3aa42a292f283073a940038da7103903fe6d381fd0416080c72b8ebd1c7e0c2c188830e800f04dc07f853b09ee5d0475a800b1d0e001c0fb82071cda0e042eb8eac800f14ec07f9741001613dc27487090e2a1c040248df7007204dc2f185df03060efc429885b0fd6042c00387bc83071794202840907fa3ab475e8ea9016e4674b438e6d0c2a376472b999304ba2aec713400b906e01246fb85e50bc20bf41808e9f1cae210c0ef881110261f8c3ec94c30216389c00581832c663762421c1fb298a39b241bc0491bee17942f185e10bbe0b14a8a83011cae043c3f087e7101e215c0ef805d077d20aea618e26903b15843fe47ff861a1ff61ca8e9e80931ff47438da7072a012474f47fd9b4e27623fdc1df1cad1fe6312969a8fb710c426e8df28faf1a7424d47af86fa01f48c1479fa72e474c90547858d5e07cc8a085c7052a0fb406282748f071ad433c43b1a03e53748a085c7066e0ec4b8847798fce0034768477586e6089c1aa98388ed70d8461b938522c11da6a9186ef13911cae26686a70d1a584c987415d829e0572388c393049d10f652389f9046a51043548379087a054cc308032886b10cc21a87a68aff03ac074857e8e171eb4af7466f86fa128433746c58e52611c01145fba0b61e5c8334325886e285a0a3c8df0f461b1419297cd0b3e1a0c3b48b590e364f9447f88f7241e495cbaf85c10b6e2d3c5a984e508521314c7091a329de55c42be856301060ed437b84e1028e4fc43fe933116721f9419194c327c50c9619285fb306a2d422fdc32519d610b467893e511ee495c47e88af11fe483c5118a1f0b3e1a0c68692c70afa136c26f84e10bf6337426298e1234653bc2b1856701060ed40a393f10ffa31f442a87c1186e18bc1df45fb864a15545a8401789da618c00b43258bf60c945a9934328e23d4a2fdc6b30ed21554385852308960c94a3885fa8e174f9438288f724ae4d44c018cde8e0b1c6cc8c46df89b6630a362c6c50aaa2d6a362c32519fa343c3628cf32f9a2d6a362c44b29fe339c35dc599216d0c967d18325092e2d6a339c8bb11c5125e2d2997e864b0c947d18b58864b3e8ca17832530a62d42192c71b0aca4e745a74125864a30c461c87390aba19cc61e8497183a45744729155266e1e349578c2f06de50e40cf84410b7a0f9c0f58ae900aa0544092819a892f19cc61e855d0eca30e427386bb18761c6c80f819f092e4aba35dc55d0d731cc42d1982a8ce719cc2ae46b18e36558c97c4695a5d21c5c8f0455d98720c946188c330aba30748ae88e7244e4a449a88c2d0d6230ec34987950f4630e461983251862)))) (q (q (ReplayFast.packedGroup 6 0x3efc04293f1296e0eac24f80188a8f054c005839b0009054e29d815281cb0394019453b8e8a14ea2a2c1c9006514ee15a87310ece1ebc37f45398ece1e6a1d9c2b501c21454ad040e581ca500a17fcc19053231d2099d1cd05fa04cc9e94153b1a61e92082c11b236903de20f82b50236470c09e9915042e015439887672c8215bc37f80f70a720bfc33b823b04720ecc082803302a64fda1d9c0e507650bfe15a91c305fe473229ac5092d31145610d8e988a230384aa8450986560cb402a45019f560b3480e44ffa7c24bc2258c4cd265d085610a85c7228208cc11b82bf15b912b644b95828953046c2d7868d079e4af48df86ab0d9a625c03044a389ca27ea011c5a300465932247c0cb018e08f2143c23701320a1c148447f857a619a23ec6af24d111cebe58b5c87e71c541f9447182d2024220dc68d0836108cac6446db3f6680c6a040258ec60092210c3990015105608e84db0a5d102621b8782814f029c12943fd8e9264cc29643f18c4a1c7493743e38e36150cab98625257a38ba1f0c5c31cf10efe39e84dd275a23dc3b986450c964e521ddd4e70a361464389861a87630c7c3aa4349a4de22a49c6433fa2be2002188c36d2926002a187c69d07ba3792185c6232e22187217ccb9106462d0a13fc73105ee545200bc765002d09962d7930a820b0cfc0824215870a1e12109c2b30761083e38e91ba8417213c25841e38872549a01dc03b2c9d077e39b8f3c81731d7c05c41d18ebe22ca0e1c4e72a0d05263b18a5482771bf423641398d2e5912090c7090a6904161a2810481ff1dec13f40cf8eca083a066c68d08fd01fe38192e480bf12b44ab8559094500f691694c2804f0524704400b80163f5c01396531f4900b60f19642804f439c01690df0276142c28390cf21ca175c86c802708120ff4874842121a5009e01690df0276009c28390e50bae436406f841f00aa07dc28590cf007a439c0058fd700961f0402f87d910b601fc225968f0776434c1d0963e80ff00b486f850721ca175c86c841f004e51cc0b2959b1eea38dc7fc402d83be009e01384ff0a2600b4002839d21323b0c17b93d4805b01fc0138507265a437c28890cf080e439c0058fd700960384016852721a6129420986d107e2124426c90e907424264225820b22d900b60168ff900163f5c013850721be14448678407009656643f987f72c16223c2b483272132046c05bc117241101fe79b802d1ff2020c0058fd7004e141c86f8511219e101c0258ec30a4656643f787f30fee1f2cb05888f014a15a4193829d213241ac09c879b241100b60b48027a1ca540c873813b0a16433c87285d721b23cdc22c817f2dce3dd4b4a87cd10aa5a3c92d90d28017439c03f802721be4cb42ea90e501fe00b4cd182fd1ff2433400581912b623712005c1351eea0e5c835800b016e433c874803d042658243ec80cf024100b60e1802d1ff24264013932d21be175487280ff00fe5c9c7d281792b6201641ce906b0da243a41058e0e805b009c86f85d521ca4cb403f8ec3030e16142d685cb0b9a46cc18684a9019a1b2c016402780fe04dcb1b81d11c8a0644b0f9619004e085484c81792bda237c2e6839d278e5d34835421583a2064472296371d86085448b41d1ac6e3fe47ba916f21a607447d2803901d2099417e90cd072e41ac27990d907fe58c43ec87e5021a0b14b3e830121d2033c81c426583a258dc09b8ec3134243340c996190ac20856282817c8427099409041dd873a00120e8c07f1d865bbc86689d9134101fe29185410aa2434c0e8807f21be1004027932d03ba46ca0f1c7cd10aa5a3a0eed0991f4a00e486f86d121d2613c105888c80ff3b0c09789170e6201fc09a81d11f4a150486f855121a61004027932d0baa037c872834908ea05b48748ff901d2077400282090f85077609a80df069243a47d2948d0c82406a03fc13503a23e942a090df0aa2434c200804f0a4601fc0c381931ff243340748397265a41ac00580b7219e43a41258e0f0c5e222a03fcf370a823b0c48b932d00fe04d40e88fa50072150486f855121a6100417e96e7219a0c047ba9039010258cc1cb87d920d6033c05b90e883a3150486f8ec303a204bc48b851303b9077e0b981dd8baa43920e8c54121be152c76185d521ca268428985612199070e0c9958481ff101c207840101fe433c87490d321ce11c42088d250da261c20c1c0ed2b95052610a948d200a1aa423e4123adaa569a090c301207103fe200840721a60ea486740f78a8e1dfa072c0310c69036e2f085df0806048c45f863080bb13942ab40498ac61462003c0071c2203946fb80e700923ac406d81210fde001c70880e52f7e37da024c0e500ba052407b8dd901fe0124752936729f9052602e80f71bb212ac75c40f78bc617940038e1101ca37dc07380f7009603fc6de80810f521fbcaf940ff80923a9402e84191b4e11cc06f80fe8247178c2f0840307c103fe0a48a4e81cb01240728ea481b7148c02e80491d4a001c06d8e1081ef012475280391bee03962858eb10a2203fa06dc5271d7238cc754405d9d5a175c0248ea501ee0394758404980923ac42ef85e301b61db2024c0491bee001cb298e108093036c2f185df00923af420483be8093036c2f185df077e017420283fd1d5a3aa409d80b71cda048c6ec8f3b0091) (q (ReplayFast.packedGroup 6 0x1464275811702e229b40d8428f86460b1474a81c31ae6317c0df838508fe13c480941c38eba1c7c39c84dd21b5048e394876109ca1bfc27286930f2a634c1a887290b660c8c0f2871f0ec2244c15f8063144e0ed41e182f3029a625c0558ad9046e033c5da97e12d85033ebf188b118d9025e17585ab03ca054468598d52db6139cb31866b088a025c0678bcd19ba33a4c21915d024a23948aa97132829033e39483d50552634c1a8851b1a99025e0f281510b56598c22284470cd6109c27396db0e52342cc6a80cf012e0e3c091801117ce45749e4970a82470aa4c69835106460d1428d97e317f9025e335842731a60d4439483230e3e0b142b48097098a1cd434e83b30f2254fc48282970162158ca9986252a4a145cc21841909b2048c0928073051d033e0f28151181616acb318445088e19ac33b842731a6139cb6d8d0b31aa0c8c1b7855d0ad2131404b873533620dd4486890b024a21cc45787d722b602c42b180cf03861b4c97e83f2812f15a4c69835117b633d434385650e72457428d809b11da239437b86f50de221c4852887d0a5a238c04b4569874a336a2aec36f06e60dc41a28c4900224574b8988ed2bf234ea1a2c2a90ebe634c1a8872906461d8428d8c5f17fa09d4b898687044e1bfc6bc87332ef263cc41688e51ae60d14bb6451b8e520c8c38f876122ba239c41782d3020e147c0bd851b1e5615661498a4e89ff146c0c0851909d213fa2abc3c3144d110e2eb8ff687e742ac85643c78e521d843479275078e0a1c01941e5aafe00d204dcbdb06be0c8c41888af0136456c3aa83b50dde18944c295e881372f6c1628845115e45d48ad8d070e661cdc6fc819e806b00d404d9277161d026e04d855906e6155a01ac09b0e6a1564191876106be610c2ae87290b62634c1b4812503ca110c8ae915b186e2d442b185d50c4a13943a593d90dfe059c01a83f32175110e47688e5104245545ea92af0ca6067c98f97c116a9079604d9843064615642ae98d306d204942d887290e6a008c273815902aa059c28d851f0ac60ed48ad88ed11ca4b348aa917533622d545a7868f03ca110a2aec37325b1026e2ae85691736026c2ff8b5c8ad30b142ae87270e92121a04dc55d164225bc2ac85690366026c8ff45698e6e089c154835f0e3e5db497a8833105a20d43438821234e23c4126833b0bce456c2b3860e81370c8c39b85e11642089c154835f0e3e0b14312875103a2239c26d917d105e0cec16882d3028206cc083868f0b621e54011809b230e4f7401a86cf2cfa415a2acc3230e3e0e5c1cd855916420a6459b855d0bfe2d74154970b107a5f0441888af17360b4439b83448abb2c845ca8a1124ee2d722acc73507360e5c191871f287a242c41888af22b630dc2b38625041215648ff81b305a25db416b82ad0f8617fc49a45598e6a0e5ca1e890b115e456c2b1915d121a4b3439485b131a60e3c1b48b55161e2d449cc91748aaf0c8c39a84a70765152e29d927719f633dc2a5957f19fd152e191873517a2610cc7995231bbe15722a3c71f2a9a507229dc53b1422151a2a4d77318cd151e29d8d81170a0c8cbf18c610a8e5c2c41e88af22ba358cbe694cf1b09151e19197e318c20dcc3008d848a770a04601957f180e264c4c781bc8a3b0dcc1ba855c8a2b1aa46df449f961a0a6459144939b2e31b410a8d7288e3649c5f7446986e62ce2226cb0d07aa2c3a04fc14d018a027a21fc3731bad106e3278b22851b0acc109901f228207cc146827a881308546db43f986be393a1d9d1570f190eae7af83911ec10d3639f8dc2868f046c9f880850a310d160d99909186d0d0e154871f11b50b661ab871b0ebe19248d796228597051c09240178e865c6c00b42b58ec61e6a12dc25b1eb10a268278391072e413213fc01d063909f603e940e8483023414482851501083639882d90dfd082e0b38470839f0284b4541a7898a1a648d540018b860002099c2210ec204cc5f18bd717de1a4c2049138826708843b082270446335c61c8ce50d26102208cc89126a1041606383e881ef3dac7a482cb1ea903560d3820d15ea61c40e7409d8d6a082a047c6b70d8619e203dc019048201ec0388079013a4b9c0998509023101ee00c824111c20ad404e86dd00f61cc404780f70d46113436d80910d1a046cc8a8fad01a903de00c8241013a1b743988643083a03dc08240d5810a1472047c241056a006404e92e7069a473436e8e470d12124c36d930d10c20354071808f0236470cc8a81c90bfa01848da865c80f701ec039827d0af5090608d824084fb01541a196fc84830274a4b82b500324b9c8e686dd0e621d9c8e1857b027a0154b2082f6813b046c04e4105a72e024204ec8e1056a645404e834d046a38240bc409d856a645400c8731013a4734b94974f0cce54bc2fe82412cee024407bc08527e1027615a9915238600643988767068a09f417e809d01ee09fc2a4834727b21614abe96a10f6212ec1fc83ab087e58d408243ab8ece1cc415a8549241509fe00c8bc101ef0ad407b91c2813b0ad48e1809d01ef04f4c8a801902ae03dc0c08e092e9a106c15040f78ece13dc13f409d868a0ad400c8bc1068e4ea200cc2b50ece03dc29c853b02a65ad42a386cb01c214541d98799239a0d3423891c3063e0bf404e82c5012236b42c384691ef2) (ReplayFast.packedGroup 6 0x35f402b8cb0888734fc02b8c98883b326c02b8d48837706ec64043f399ae0e3e4ae8d3e85bf09d41f69140806b125cc69836b0832008cc69836b006a0bac16f9273121245f41c78b0d16721dd49e68b3b02822f721c7c057163a5c2c5ac403596e600d459e42df85be0fcc1c783b287e70dbc2d588ac85bf0da435c82de871f0fcc01189ed0ba10b7e1b782eb05be5c641c742df86de5c6416f44199696015c5cf43f3aaf2139c1b783f308320da41ea4419a27e5384335858c87e75d7c1b482df06d60e3a09fc6770cd6111c222986104ea56ec27a86fe804716aca178d0b0d16536c09f802287ab50e4239426182d6098209fcd0b05d604fc1d9c2df071f11a45a542df80ae0b7a09fc38f0b56634c1a8814123160bac02b813f17f230645eb873d27664db209fc0571a162e7c02b81410b56462c68582eb16b24f3480c8911027d0e3e35c80090e52342c2d582eb071e11345e4438f8d7200240a08d0b05d62d2ca1e890922fa4f3459c43458f4a1d0cc1e431396e639e45cb42df8cda2e7a14fc5b7002d0796383969083ab0d5c8be929124561b9c3b841b7ad562cc20d8c1512cc903ae07e87c6812f1d1c6fc4057aafe1c7c02b87350646025c154835306e606dcaa386f9105a211c47282d3073e30dc075820902161f9c41494cf053d025e02b873503ca1d8404b9277094e1ca42d881b1121660bc95799b1024a067c19b8bcc83630c8c38f8831115e456c2b1953327b2033c08382a705a5025e02b98430e6a0794c0f8125012e06eca91409783ca015cc0f9843024a0c8c38f8097120a1a5c34e819f066e537431b8ce0812f079404b8057303e610c092835f0e6a1894a6e819f255e242c457915b0ac6457439485b1036233ac3a5812f03a906c60f2981f00ae1cd419194dd033e4abc48588af22ba456c2b18909244e20c438f82df0362649c67641b183ca607c191871f0e5216c416f8ced0e9606c216fc7290ec247fc95e81b305a21bdc153934d019e15a2147c12f042a0756c93879e8377189431385ea82470ed49128b5681fb06fc422883129b1026e2f086971339015e04d98d306a2025c2ff80fd02460c8c0f2871f058a45740dd91ff257a571c0d99595076a015c66d82d119fe2f6c67a86870b3220ccba8920f033e63940f08ce9324e049202bc09b23fe06ccc6987270646079438f87611332015c5da8bfd070a04bc067862105bd06ee34787950b621c9c31286370d9a1d443aa87330e6e158c19e8d790b8606c6097879e80af089c3af809b31a60d442d8809703ca0b148ff92bd2b8e06ccaca83cd2eda20b48d3970b06760dbc0a0981b00ae04bc6b58c5f002235e42c7842d0d0e5de46a64057ab2a188418981cd2b9e015ca82817a81fb026c2ff809b11ce20bc09180fd2eda06cc8ff83230e3e0d4c169810722fa5894347809703ca0b143b081b1180e319c11387952e4a0e1419d86cf0d6e050414383c700c259620d8c09b11ce20bc09180fd036206ec1e781e5024620bc0d8809b2eda06cc8ff841d0b2e4e3c36686b70d9e0c8c38f835305a6041c8be82c50ec20754b858227067605040bd8a4f28e6573c1b78197033a41442218541052507562cc8be68377026c473882f024603f4bb681b323fe0c8c38f835305a6041c8be96250362079416281d523fe1a3c5da87952e4a0e1436786b70376052c1e341d5ae16089c1b7833b028206ee20e868f0ec216c43ca83cf0d9e1adc4df817b2b9e293a07ec8e7105e06c41da922711da483c04d8323012e1c7c67f8a3d17b60d7c07e82d103760f3c66d842d0d0e166422e857f09921f0a0d8c09b0e4e0c8c0f2871f058a5f6493a81b303625db487182d083870dbc9ed81248363053c741412385520a9c04d8727012e1d8493b8cff019e33d48ae852b11ca336c43e98f5146252440cf83dd19d1033e3a58dfc81370c8c04b87610a961ca493b80cf02461bdc15382a903621bfc66d84e519ea4d342b2809b1129048e0e185df019e49dc04b854b0646079438f81d519b62f6c4c08c4131e6048a10cc215033d07560e185df019e025c2a581e50e3e075410c8be70cfe26045fe84e5042a4fa45da8bf31e86589210cca110385075604b854b0e5216c406798d306a2070c0ea8a11182907562ef83230e3e1cdc313937f31e6074447688e717ce1374966882f0cfe2ff49c682d3076a041c7b841c3b1a60d4406792770b621ca404b854b0646079438f82811a0e34d40e197e30b3231b40ea91051b2e260439b8d73025e649c22b8d570ac6074a0eacc6d0c12450419b849307a6355c39c87b2819f16cc04b854b0646634c93b8351019e1ccc0d881c317b60a043a4874b0bbe30545fe862709ba159405c41c3812e152c0ea87490e9644140e18d7283ab1ccc1918985116220d41da88f1123a08620d8c2a90e922f6c68398f3033d033e93b8729012e152c1918761019e0a9c37782a90dfe2f6c68384e531e6548c67a819f0c4a457435199570c35033e93b80970a960c8c0f280cf17b6341c2ef8c4131e6070c091c125033e085467a40cf812e152c3ae871f0246033c5fe828122ba1ce426e9892819f048cc698351012e152c19181e503620ed41e188b1019e35cc35481c3220a07cc19b830a83631a4c19197e30246634c39485b3012e0b142a581e522f2172414795cd2b9e4a8c0ea85171fea))) (q (ReplayFast.packedGroup 6 0x363c2a5882719f610fc04b8d8680b70ecc01183730a3a4abc10c844280430084077957f03761c942ef868b00ae016c26e875d0b6247b41b48c191a221a041548227107201b463a862529ba51546d083df119621fc1da8d3f280a45e46af41bb80ae06ecabf8d3f00b655fc02b82c509ba148c01185b31b361c9cbbb83cb31ea36841fa8a31257a17246af862508621a641ee81e72226174c8a941bb80ae06ecabf8c18837755fc02b82c503761d246fc8d9a8377016c9a886871136406444b868b00ae0b1429181bb0e4e368449981e11abe31d49b88d112e162e7c1b780cb0b1e0f948ff86070d9a1b3c8f593be8377015c6cd4139a4ee11a2099c43909d2155a077c0ef31fa0022077c0ef0042159439c805b09ba148c01187290b6204cc9a88895113622144579019292214bc08e813931a60d441b498471792283c6448b4b044e0bbc19a922b06760dbc13c8c2a827316c4394836b134a046c0be8aab052613fa099c5b10e5263f4c238c9881df5ae400480ef0042016c26e8565026616ccb5c92bd31ea28c43128cc72062115a099c5b3307d03beb5c802101de55fc66040efad7200242ef96b90896008402d84dd0eba1ce42b2871d1ed22f245078a132ab649dc1a88c8901de23b447388e5259a489c46c887d05620abc29683d302665e0cb4783a310a21e9c21a81450b0104ce312986b339d03be11386810e3a15942ef820f24de331c312874930365a94a6e81d707a630aca48829906e2221c41091d90f3a0944a57826881db159439c888711da599c296405b81da008c2a583e500461e8c02d40ed8d1e03b43ca87a30046363a076c68f0f2a1e8c02b802300b763f465d402180b603bc01080ed0266008c2ff8cfa8267148c2ff8139074a04cc00441398bfe63d495e8a31033e18942c4845c82674d4444c890f094d03b601080ef00b603b400485230e7a0dcc3c68909244e13749a683a5257a1894c7a917d0662667c7b681330b123042076c0ef0e7a0dcc3c6890922fa0084004999f0046300a010c05b01de148c09c83a50b66209c0dd890922fa1c9c9dd835100ae008c0108bbf18fe089cc7a92bd06e60cd465a86250dce169a010c05b01de148c09c83a50b66209c0dd890b115e2214484917d244e1c9c9dd8351004203b4c7a8a31033e07d422e40ed8e7a159426e8531254a524402b876106e609342c0814501da047c3f782ab066a0884113822f0f6225dc5dd83d90f510aae2b2873d0dce54a43a7424d8cb20ce2010c4dd0aca1cf415584930042524495283ff099621ec3f894872b5d06ee393868f0f0e008ca1e92af037504e6393868f0f0e008c93b813909ba4d34216859911324e54745869703770dcc1d9851d0812067a09cd2770aca015c393873d00462efc63f83f90d0e1dd41b9822709f632743c688210d4e242c484890f110a22bc8be87b7066a1bdc373852d0e9e0f4c31297b323fe465c65a81b309864594129844f0bb503be348805bb1fa04e4004873d24ee03bc02d85650e7a03bc0118c7f177e32cc1b9822707f21e344858909110a22bc8be926f041e0cd43128cb50dee0ff2077c6e70e3a0a046408373044e1e3406dd17f24b9016e09c92770012008c02d887d1112239474580db24dd016e26e85650e7a008ca48852f0a620f4c077878d121a242c41088af24de016c3a940ef86e6147406d85a72bb9036e1b981bb0a39016e19384030eb643541ca839d0f1a242c02d87f3023e521c077889301b6236a02dd1d700b600dc126897682731cf43ad802302720d4c154837330221e34484917d333e0a0446684dd0a7504e609c80230a9613749a68899121e49dc25341398a460e942d9847f24ee015c16285231a062f5c253890d259a20844399175283a5c541da8625187245e4a6e813908ba067c73a84310556212c18744a780ae0b1439e9337305e24645ac845d2bea30e224bc0e92606042a249c883110a489c485886b0ca2484a23fc0230a9511ce0a581132cb10a1e359828685d70e5cb9d42898d0e078213cc1411811017e02f8db484eb0a240f7c399072a0e7482d40358c4a5eca011c27505d600d4011847331aa63f40f7841d0eea2fe402b8bbc83df00d40a89665088a109cc7e98d508e609d417583730d1655641a894a700461cf43c6890922fa07bc13c8057333e2fba13ccbbb0d0e459491a8c9f2e2630820f7c5a3006a0544239844b2cca19ac23f811308ca0bac13a83730d1655641a884fb10e663f434e877511c64c64aaf80b107a607bccc38bc283df168c01a815108e6112cb32866b08fe044c232868b118e0bac13a8057093230445d8827903de1b3c30f42ef8dce0ac49378753023e0bbc3f9447388e609d401a96db074911cec6a803485d70bac35c847304ea1e1c01a80230b5663540a885690886117499b869d08521314486953710e6067caaf86a307a611fc089998708c911fe27387290b5600d40a898d50ec2498428f8f2b0ab205ea239d6db0069117663d805719c9110e63e805719e109d601184970b46115c01a815128260dac2d184e721c21114223842731aa0bac39484970ec2110c13a844d0dfe1d24234875f08e6015c5e4845d198d11ce3af8c191b421176343822708b911a664480571a21110e01a815128260dacb6d84970885117647185e10d324a9a22bc68b29b6357c02b8ca4889b) (q (ReplayFast.packedGroup 6 0x46bd447180022e72234c0011a1d11760008cf288af0004643444f80023632226c001171511260008cfc888700046b4443f8002362221ec001174110e60008b5a884b00045cc441d8002367a20cc00118e510260008da487ff00046ad43fd8002314a1fcc00118ed0fd60008d7687d300046bf43e58002344a1efc0011b450f660008d60879b00046a043cb8002306a1e3c0011aa10ef60008d9086db00041b643b3800233321d2c00116910e8e0008cae86d7000465c436980022f1a1a7c00119890cf60008d1a86730004623431380022d9a188c0011a590c3e0008c9685ff000466c42c3800234e215fc00114c50aae0008be4854700045d9428f8002301213cc00117f509a60008bf084cb000458f424d80022f62124c0011825091e0008d82848b00045c94243800231aa10cc0011aa907860008d32838f000465f41bb800235c20d3c0011a0905760008d9482730dcc092406780ce0b04212834f088a111c16180328267176486241239b923fb2082c0012ead03f608d85a502f903be2d0934f078a4e7a075c6bf0d92213a06dc7310236018428f409780020c42032c15d0879016e02d80651e4a090c78e40658492091c805405ba02e416c1228f3280af1d2c186855a804744cc69b912680431a34353930f017a1caa000d57f004200040118bf900ae63f45de4023b1fa019402d83730002025c004849917622c74011927308e1008e000805b0046019404b8009163a12645d885b106e63a2c8af890922fa3db4329822109ca1ca43b080cf0e96244c1479927057e15ac2b68bef0d161aa415086790a4a018c0589319071d025e1b9876100ae1cd4a1e890b0e5216c427298d3019e1d2c457891306a20a9c15f94a5161a2e8c1478385042a158c2b5856d1786083c35482a1078e0a02032c00124ee2f5c02b98fd176d008e00080231806015cc7e8bbe80b70004c7e8bc900ae3062000d8fd0001006e1b8839e8003008402d957f01b6113427285b10e521d8400083e5019e244c15f801b194a0ef4032809701de32640758625283e673a077c68b09ca16c4394876102661334c4b82f281d7008c65d83310b3210642e19927091e12f461586cd0da60a6484440978ec21ca406782a7057e1394489868b004632ec1aa809714620b1c6638c99013a1a1c615922b03c220fa00dc7610e52139448980231976089c3af801b076a03ac66080972b7e331c07e8c9881d7006c0118cbb0862122c3b087290012033c15382bf09ca244c34598d30b620d542ef85ef0d0200a461580eb2e8a0d2c08b817123a610440f5848d08c103ae35480cf057e139448985630ad615b428580c70542331c8a081f301324eda00dc023197610c43b087290012033c15382bf09ca244c34585b106aa4e5c00d85630ad615b466085df0d0200a461586a90542031c663914103e6026456e40c78d02083cb3988e480533d0c915400181b6113427285b10e520d54113875f00ae0aa40778001076a4e5c7b880c71abe00a40918da0805317841f2868b00ae634c2d8872900461d8424584310d3203ac6cd801b26b6563c580803100521b34132844880030f942d880db089a015c07782a931a613943948355044e1d7c00081051abe10c409c8da10bc21a640758d9b01fa34fc8df92bd0d9a099207ec6870b3203f2075c6810e4a03aa09cc05702471d1c6fc8d9b107201b4bd08c74820b036c22680c789ca1ca420c8331324e17742e1876105e604bc0a680c7033100061f2868b00ae634c2d887290ec24e5cba281070226045c0b3824d1b36025c1e783cd1b4234fc343859901fa115c3538001067a1b3436984d323fe420c02a959505fe02640e340fd8bc2069a06dd8fd0271026e113835506e6252476b86f701b5016ec7e85b10e521e1c010927731a60d4407e844309ca041402b80ef01361a7402d890d1212243c9078873244e1edc09183f300ae13943948761019e244c15395bf29c6340a02dc78700b649ca04dc05724ee03f42218ce5013624349579925033e49ec092409b81fa4b3402b878724ee33942d880ef0886139434598d306a21ca43b080cf12260afc15382a3044206ec04b8a31033e026c1f941bb9a0606eca719414820b008493b80fd088609a422e8105043109a601080fd24ee008c63f8009088613941f2868b0b621ca43ad876108621a74cd8890d1212243c9078873244e1edc0678913057e048c63c813300c656fc1798c810156177c3408a790442458a091c6870b324d34c7293192346137c0408122820b1ca43b085c309ca033c3a58913057e04bc08283e9029a066207ec68b0f0e16c439480230ec2089c1b980fd01de015c65380cf2992605207ec373044e1e1cc69835124ee16c4394826900ae667c154843f0932509441e90190b3224441f9878f0f1a49cc32886ed0dc223e40a0827909ca03f415586c506250aae1558c51042a3562155c4e514624fa46c9427996fe35d462d8337083909a6c69835106e613ec41092cd294e089c34585b10e521d84004943d12162424457917d24ba605437b86e71292033c1d28269083a28c426686a7086e5d7465480a1232909a639a83e50b621e1c3ad8023091610c434e85c922c61a0465492bd0c4a1b343a78563067909360df872513a1086693b8b3883cf5654a9e92dc8377339467897d11d2d03be0118d670012) (ReplayFast.packedGroup 6 0x4af46008bbf0c4a0f74191947481fb159439c8745110a22bc8ae8753177e0c7c38b8415239501d603a80fd00a601d407e83510aba01ea07ec36106c603f458641a98b3e174a07ec07506a24a0a03ac66d06ae0d8c2fe873106a2046c07e85970b362f443b284e70b3e0bfc346934f00ea5b6c8df81e5322a527c0d48dac81fb19b41ab836317b603f430a8679179e66fca3846798cda0d5c1b18bdb0bfa16c433c856317ae1c6c39a90d48cf3139400f8bcb240a48bc9578bcd316e067a07ec5fd06a216c40a880fc8cdb0d8c1ab866d161d19ce3b187310e8a04040be466da8e21a94bf7867306ae19b417f97f506c618542f68bce8ce70d5c2aa8e5a8cdb17f41ab866d0ce651c47d186790aaa337a33cd3e511fe483c2cf86830e621c14c728ceb076a046c98a46738cda0d5c352836317ae1c6ccca88f724ae23fc907859d085a0d5c34185fd10d65fbc2aa8cdd31ca1b7c95f466d8d4a0d5c2b1866d085a1674a38871b332a23dc92b855531c221acbf78cdc8cdb3e8c3528cfb2fde15547d18cdf0e0a33aa333cbb517520a8c9148bac88eb05e423a817c8aa31cb49ae84fd0dfd02d604080f9016a0d7c9f541039f0a17647c0402f8aa25a7c01781028c9b5904539855c8b4f1c7431385a68c670d5c34f867910da23dc370877088ff0acc3b18731307a460448b831c88d7461447f88fd11ee208441891a70c665c2a142c5c12cd61d8c0a382ff099a1ec4142931086b71934484835b2912480c8bd4321a30a00220dac47f17f206d46be866719e211ac23f866719e206d46be8bf9200e316c34e86971a9235d419b8b7e836b2dfc0da8fa31acd06d65bf866719e211fc1ab8aa71546166c2aa8d490eee19b4008868331c250d4a9a856311fe23f426d86e509c2137c90788311c5a6394c858145076a22349f88009064206d2336c47f0b36199c678835716fe15546a4866d18b610c43ac8bf90d0a089ca2e953511fe136cbbe8d7529ba63d438b86251ade01b4004466d88fe1bcc5fc466796fe19b46b3847f0d1619cc333468b8d16316c23f866d1ace166c2aa8bf90de63522345c23524ca2dfa336c66d08f62dfa336c15b0cda23dc8aa8d7d324a510462d4679845a0ddc34f878a8cdb11fc339866d001119ce23f836717f20d8c30f46678012199c47b866da30a2fe2333cd7d0b36495c8aa884d1a924abc6ba8337324a316a0dacaa715460b44169870b036a2fe2332cf6d045e1c2a243c72d090d197e36982748ae7489c948863880eb4ac40ac807486bb0d742b945e9a5ce495433345338b4a019a0edc36700f5047e34385e881e3159429685330dca1bdc0788753023e0e541cc87f531b60cd440b822f03b5197633987ba8cb31994331866129ba36c4a87464393da1c5c2e84621a5f20d8c14c92f680ff01fc4eb42ff8c42336c17f8cd70e6a1c6c3218b4d0cb255d43428bca8cb3188466d869d0d3e1a5c66795f50249194e39a88fd12164ebcb11464385fe0d8c5e54621969a18847d18cd28c430bfc8fa80110aaa333c66b85ed8b36137495f8895110a150ca4881f52cbd0ec62ae83b08a931cc48d8972b2d350ec660385ed052e0a6463386a91b1e188436b85490d12361431383b08c430ef46038d8f140a23f4457871b0bda0a64633862507623614be08d8b0e6e0e743a843b18c4232ec1de864319fe0d5c6038d8f140a23f445788ff259a1c6c34282b3236e17dc1da81b302360d1c1788563076117b62f68d8b0c4232ec1598d8f0c8633fc3108cbb0e620ef438d8a050e6e17d447e81b3115e194c18f937f0ea21fe46c24653877a1c6c3218cff0bea06cc3108de3197517b63108cbb0566190c67f83bd1b1e281400289030f72194c38d85ed0be9194e30483bd0c8633fc1ab862119760c7c196839f06e2319c2a4863b0541190e3108cbb06ce4a0c5c64621980e0ef41b082c50c4219061b6861e8c67089c34283610e22282a310c62111fa20c447f88210c82319cb8a86331b091906b5583671976301c31088ff10425aac1b38cbb180e188447e88310c82362c31983bd1b0a5aec6c74641846a49943274633980e0ef46c78a0511fa22bc3198b8d01a235ac39c8c370c6b1894b6a4633980e0ef46c78a0511fa22bc191868506c21c8c16281b32b2a0b4416b82a70dde041c8ad85630c6657f4633943b06f2539c18a4633858a085c8028f2e8c63157436a4623837e0d84113970b2022282a310d1850779187e2ae800a8c3b046c04b4423884604f402a461b81d24c0cbc9461586ae54621a2c6bf0d921ba2000c001068911de00084768be700042f9411180020442307c0010cbd181e00092b28c0b00046ee46018002481a2ffc001266117f600094928bdf00049b7446d800211b22f2c001267d178e000909a8bbb00045b8435980020d622e9c0012589171e0008b628b670004b2e45b1800226a22d6c001341116ae00089228b470004d0a45a1800264c22c7c00131ed163600098ee8b130004bad458780024c822c0c001263515fe00089668ad300044b1455d80021e922acc0011591155e0008d9c8a970004533453b80023192298c00118dd14960008c288a3700045c045178002317227fc001155913ee0008ce689eb00046a544f180022dd2265c001194513260008b34897b00046cc44a78002305a249c0011a79123e0008d5c88ff))))) (q (q (q (ReplayFast.packedGroup 6 0x60f4baf879b00ae158417e84c9074a1c6419196c320665c044cc810700a209740d986c700be03da0fcc1f908e203c421c80170ec61d14baf879b15624a6426485890a36136c116873904fa1b9c38e82450776220c2979653023612a47db85c709ee3eea1ddd17d05b34974132427d88e207e43b1879b0a361ce400b844d0e8a2ac426d975f09924a643ae827d11da239c472922710fa4d44296831307a612a49fc8245008210c4c9b826484fb046c3cd851b0e720acc558926f0ea6189418f91b104fa1a2495e95c70aa2171c27c912a84fb09148e2820f25ba10920fcc27d08e203c421c83a50e3e07e4122975f06461324b128999107a06cc45795a52d3507e623883a50e3e03c421c8017089a5d7c0fc84c884fb11c40788439002e113437d87190e621cb4c1e83a5048a07e41c384c883f3177c191822d2c4a266441f883d115e457410787550a3610942f88e790f3a0102078ccd10e8a005c226876301e2146c2e5837d08e2073c1d2827d0f41073e13281110a56457418988ed0b5e13343d8928510425d7411081cf048903c66688745002e11343ae85c109ca11c402087a108620e94191945b048a0b6408898f3084a193c26486a112e5005e1ab8017269e16dc9cf82450a36139c21c847104ca16c438b83a506460aa48ae954b1309001e1b68006802f005c078851b00bb16dc2d2951d00ba62fc2ff81671fb103c6078942f008103c62388017062610e435284e70b4a547407883a50bfe1094191871f0552457447688e7259a20bc16981072d220eec28c872d0c4a0ed4bc08244802f50bc00b84e706260104262876308e20a4c34a98ed0e8a2ac41d285ff06460db484940178b4a158c21c86a50b6e559400b929b239e11c40fc836f074a19dc0a094770d5a06cc39b971d084903c639f83dd0cba670447181ff10e221bc44288af22fa03c423842d9879e0992020c43305b201043b384f10a722db42cd80750ee223fc410945b0f362dbc2ee8b3d0c9e174229cc4330a722cf427282d9008213c49e78b5f0b3e4d2447f945b303220845b785d196525c5458945398a720102219c0410ba21d1421985cb19a110ce5b984f100ea2dac02084e70f4210ca2e8c4f100ea2dac16c804116ee55dc5b685d106ea606459442d989e21c6c5b9404180822ddc3b184f100ea2d3c3198b6b16e61d1416c8b292ebe172c273864308672cf48ae85bf11ce2dbc948939f22c22d7a16ccb6b0e7213c438d8941127a0dc433c8b3d1562136c27382d916da172c15782b10b364d0c5778df316be0514219811b0b5e1c2c7dd467986e215d2319c4f1169e18cc0208b7706e22ca403a836f30662db42ce88350ae6239c3b1879b167a1c8c5b9976d036619e46f986ed186e1894a6e96d50bb919e65a7804116ee1d8c319879b167a0aa42788371165201d41b7983316da167441a872316e60c8c16981070b3640643b888f724ae4fcc0a0842d16be19b61b685af02f918ce0208b77169e1d8c31984f10e460aa433c866d16d919e627885b7269e62fc5af81410b3e4e6a336c4f105521c8c2cd8e01162501065a784f100ea0dcc0208b6d0ba21d941ad86338f362cf22e8c78709e22dac2e8873d269e1e345af89090d0639da30cc0750ae60104484941487ab1e1c1ea861516a618cc596461580ea15cc72a445b9656193c5be42c78e5a0dec93396b508b60b04a738113058d16d62d288b48b3b226c481863889db189430c43c58b825faa1b0c79b012d09de58e871b09da2c441e78b15078a2c841b0876300ea1a9434683e30b36150c58987710c4a10dc26688fd2866221413b92c9292113b61e78b15078a2c841b084b580ea3d4a1e7c4b51c5e1a0c58883c516421d8c272872d079e13b448994f4896b0f1459084b505022c7438d807506c2166c3b988fd115e1d0c48f875909da1cb42438b0d09462c6c19182a70e6e179ca0b93e30ea21d4c2708c1e896b0f1459084b51626170458e84ed1cf22c34b5d8b1a89db0f1415a8b20896b01d41e28b2106c254d437b86ed09b6166c3b988f724ae10c42be8763123e08ac5868b1d082b01d43b988fd115e0c8c61b915b27c6103c3178e0e878b12d43368b11078a105458b922f0b3a2c4c2da861516361cec436945b161d0f1627683c5162519b61e28b13146213b230ad829096916d634b9829163513b625a8e2f09da1a7c34b8b0b24f62c6a276c07509d90f163c38075078a48a458b44b5882a2c5c58a80750b360efa20ac787078b2c8403a8415162212d4c4485b5078a2c4c58d869d31ea38bc276d10f16390f1634b873b13da2c3439192af2aea2424717929127da165c1e2934e896b10545888b2100ea12d458d92af12124a44984939f050112d65908b1500ea2c7432988af22ba4e4c5864415964201d4341889d11ee455430f8b1d0e6a60bc5858363162a27b4c0c836c86c71cd438d80750d06227447b915511fa22bc94a856511f50d8607e81e509ce0d8458a8357161e01d438b8b0d05520d8c9e38141163a12d48ae822130ba239a1b1c361162a1d141b1836f2c4e2c4c588870516390d8e1ab8b0f0e2e2c341b08b150aea2c721b0c357161e13b42db985313da4d5c5858b0d16220dc4c11435782b616941be806683cb3e8c07ec075162e15541c48beb0d4a5fecbf78c0317ea1c6c3828bdf01fa23f4ada98f50952) (q (ReplayFast.packedGroup 6 0x61c87d407980f205b479c8fab00f60b140e080e709121f843f387d50f9e06bc7bb8081016a6484b4a80a504ae1314b98851121e501e67d581c1073242841a890f90302037403c81a1097d01e687c807b03820e64850821b058a01e405b8fdb030e034a05bd4b70bae43cc20f841321ea149c877407b83820e6485080b700f506be0c590fa80f717f4028c05107324282028c351038201ecac880750436073402883692e62037497894790d1a06bc43041c186a24f520d5c5af2f85068e03a944682c717a406c92e682c31d141c192de82a7323c69485bf1a5504f638d8735027a2eacabb8bad0b7a2ea41db8acd174e4e7c717413d8b8616e433341118b3651748ee886a820b3f6cb298faa82031a9c26884b71781034e5758381278902ce943844f0b32124a02dc16100cd012e0688096806f181c092837507c900be0828448803b11dc1a982fe801b005c21e400184ea0004182800d072e0e4400e81352c9641a4180902d03fe3c8c01b95cd065e085c99281a300965874839905f032200ba025c397072240b41d5825b0102544c3ee80b2800300740068391072e3c8c7e480370722002c1cb82750096418cb3e92a323c200048348217042214f4992902d323a417a025c39100160e5c2ec85d520c2419402d8ff10d9a41a4207804a80b70e5c1c881692ca63e5a025c04b006e0e5c1c8805b2c36475c80481ff2b2a40b202dc7f3290d00760068391001615743528397003a0bac83385d90f2641843638153023600341c883970baa41943988e7102f23e5c2c28101030e595200ec00d0722002c2ae83971ce209d409e801d009a418483485d7081a41cc832925b0f26140c82f905d01a6402427b82e6801b04441cd800b001a09d40e090c72cfa04f4951864d2b9a15748658a6d02c600043a1853d03561a94bf690372186016c13b860b04910706088839b0016003413a95cd2b9e15743a286a50356016c0e085d5219107062ec90c5038209dc2aa947a8383129c13285652fde09e20d5d595042e06ac13f4111a0b6003402bc05701534a0c2fe405780ea04441d2404d843e1934211400d801a416c13a804d20da001403a855d0d4a175c2ec801720e241bcbf684f70d290136006905b000a054c00e86bd0d8e01d439882c5009a157489f8793023654741388f9902f205247b9962128ae3f2a026c6bd0aba5fb402b401d8d7a1b1c13a813d2982046c138855d0c9a15bcc7685c100010036162827507363ccc005801d1fa60034054805b202e013416e8fa104aa1de424440a987f60b9416d82331d46431420684050816432c86090c72d023eb43a48756801b012c1cd800b1e663a8c39882c5001a0b9416d81c11f42082414e81fb0912432c81b87e706061f3c37f80a90d9a112c8d083ad2c690036799805b202e0804006401d8736002c1628275003a016c80b825d1456079a12ec2b3009b0fecc8a804d218a08ce12e8508809b101420590c10a16431a00ec2750736002c11982e505b6013400e81c0846707ec0f3401d842e0fec00e823304bb1b3432690cb081e431a119cea3218a1034202840b219643048638fad060a1d5a0e0c39b0381013602681e7860240da0e0c2c505ca48cc7d0400d806e0b1496187bf1f9e00344068fa103820b9480b40f781ee363c204859b0aba01d400583671832002445b88ff1042477c93280d118ea08e40da97151ea6366cadf8d3e81ef10242ae807500160d9c60c8009230a03dc47f41cf8d0a01d42fa95fd0dce50c440d40f78812056c2d2951700ce598c69f84270882167c6af8b9f1e0a347c1bf407f80ea5f04a6e8b950c4a46448db913b063e5d241da8563056601fcb93976881e31a1413b409d84ca610c1d240518a02002a00bc763002e113402880570a36172c3a2847101e203dc34687b1013a08cc0e7806115620e9207bc0f1070e014402b851b08e215943a280170b96113435283130b8e4d44295889524ae0e94442889f0e2e11fca4885db03da0f4c261806109d6032426040f180ae146c23885650e7203c421c8017089a15a42648589045a03dc1899351112a226c44288af2032524495282ef05b103de078805108e2005c02b85cb0a36113435287630d1a4ccc26685af039e4ae4bae83a5079202b454d811b0a1246c202bc4710ec6015c38f805f8f360e9202bc05701ee03c421c87630f360e942ff81e700be5db20f3c7630f360e9412b80510b8201043a180f10872005c41a88f104ba09f421297c103cd09f641a88f1106621cc90783230bc21cdc9bf8699186e091431292bd2b8e0c4c2e383b531064c642628dff08bd017e3b1879b074a0c8c0788439055203dc12b80510b82010400b844d0eba06cc12e88ed11ce239445e882f05a609f421285e10e6e1a6440184e102161f8440789ff0c221894313805e84fb03c421c82a92f8209144c2826484bb1d8c3cd83a506461d0c96f805104ba189436786c3186e0a1c39b842505be232212ed4dd2daa10949bf824483f30e7c10081f881ef005c22680510b82010421880f108721d8c2bf84c90b1208b4350879b074a0c8cb618f6d2e02266441e884120320a6c457889901ee159c0fcc5d51c1e15f207bc1b30646456c3aa865b0c4a17c402fd6d50489015e02880f10ec61e5c1b0405181e210e4352876308e207e42b185650a361d0c94b84e50ab6) (ReplayFast.packedGroup 6 0x4342f084250bbe091403284e5045618dc6d4401f80ca139448688bd0a46005c006801f084a23541e9808f0992076410183a5056608ac08d855d1e1e3c4c9eb85cf0af6049c2a0808900ee0d1a101c00d121622bc5d7847083b3242c457806508e200344f6810d975e0e92047c00d121a22f400f842511aa21d40a0887312160714032852308e21cd43ad857f0ad2095c1bb81d9011e01041ed810d0ae24ac44f68313074a10a42628343093603d404398b8821b003448688bd11aa01041ed806509ca242c45781c50e9611c400b857f0ad211340a281430f5a1f9c086871f0b9e559a086c06509ca005c1d2810d0456046c2ae8e0a811f019427281410662148c00684710e6a1d6c00b857f0ad2122c8c4844d028a050c04783a50456157477e408f915e1c7c1a1874f09be1004c13401f921622bc48691d9038a019400684710e6a080c1bb801f0916490c0eb91ef04e6520c3ec806507de003423887350afe15a4c14808f048a159c8c882070f81007e101822d001a0ddc0a0890d038a0194020801f25620c4c21498bb0f02091433d8266803f080c1168041001a0ddc03284e5121622bc48681c508e21cd422684310f3a19ec13382450e3a62ec8c8874f0626158c00f83230749099e43991d9312a18dc1e993812601080e03284c924f601048a083d30282242c457890d10e6071400684710e6a5f04122871d23221d3c18f826704064ac4aaf8312840703d437b8041121a21cc48881c50afe15a42268431028a137c24a849d081658243ec87ab0f8208bc10181fd0f89099e23897c1048a1c74032927b008245041e994dd082e07cc4868873121607143a5800d0e6a1d6c46d8343054e0e9418c877f13da049c33a844d054210c4133849c838b0194006869f0d3a1a5c264804124f61092032c00d08e2146c032869f0d2e132421297c129ba0914312871d038a242c457926e811f1d2400684710e6a5a9431286370e9e1c741224065801a146c0478041266e2424913890b115e2214238856500ca113426e92bf1bca07d42e383d3084a1d24c7a96a507e20912032c0650282005c2da408f8a36023c189800d08e21cd403281410f12242491384b326a21132047c00d08e21cd43c4890b110a01940a092b1089a146c23880170b9a52441e993f880cb0714032800d087224248be808e83cf0aa41ac833a813b0034047c373279a092a032c01703ce146c0e2808f001a109434b8909244e005c22688d12b06165c21684310626010403285cd1cf5023e0e28909244e146c04e824b0c9e13240068767203e1d2423887350f6a075c9c9807d03b6113496e9583084e023a04ec00d0c9e132404e84708403610c13241c5801a11c439a81c508724abc3c484250d3e193c26441c5801a64b423840a7899a10dc2bc864b086a1f24402966d014e09440d98201038a0a5c17689e280cb1a34192806484cf02c423e41e59256025a0e6c71b0e46002209eca050641016e02d82850aaa11eca2597d303ca1c6c0e68745027a165c133822124c9099e0f281a311ee495c47e88af11fe0c8c8ae8c551756312c95f8685280a1bdc62c8a1b090e315a0f2cbb1001206d46318c510d0a4cea09ed7d3289611ec2aa82850e3604f419181cd9746308c6128c210d0a55ca09ed7d3289611ec2aa8285027a2e8c6118565039904f61428075289611ec2aa813d039a07945d585730abd073650286b111ee1bb439c925718aa312c2cd92be827b0a1438d8075289611ec2aa814f0ac6159462a8bab1896166c2ce8685058e55c441a8c570dee0d9202dc28500ea187c02d855d027a0d9c93280d10bd2573c149839517d904f602d855d06f6499406885e905265b7a02dc37b050a01d414397b7029e016c5d880090e4604f4631806707a2099c2cb8c51014a073209ec2852aee03440da405b850a01d4143855d0e36016c09e8dd5175a55dc0688baa80b70a1438d873500ea1a1497c8acd11fa23dc457915500b60a7414699bf317a4abc1cb800501a21b440708c593016606a14ec14f0a650a36bdb8c2522ba034462a405b850a165c2cd859f00b63134acb8c42850f5edc14280f7176a30ac50288fd115e45740688c5e850b5ad420c82850a7611ec1fc852501a2145c8ae828711ca0dbc8aa83d105190a1620c8525029e034428b829d07f215541c182c122ba14ac47688e506724b3443e949107a616348518284853b149420c80d10a2e1e1c2ae915d0a56239419c91550b5e24ac146d33707f90a1e39c878d121622bc8ae42858a4a0a8cadf941d048509fe9ff8aea8137166404d427d856614d213ac0750ca509c6a08828484bb1cc4146425b80ea17ba12ac0751c55092e13b8264840b01d4b1141e389d2078a01dc205007500e601c870a84671c0c6e74149ac4e052210fc59b0c29086e2728523025e08ac7128f0922e6141c705421780ea187a108c74b233d07fe93d838c83f71694b3184e70e62046ca8e98ad0a3d079e0ad85b4839b1a748b841af856e3982028c05100150686275969281731c7c26e875d0e72236405c88830c4a4eaca4840e789ba1ce418e8315023a0c7c29788ef1d1d037644a85d50af1034e0b693b0816f13749ba40b5aa9e0d2a052c7350e7a06d203dc10b0fc2217412584070ce101e6b6c819c80a301ec02880790b6101ee08d807a80f301ec08d80791fb6))) (q (ReplayFast.packedGroup 6 0x1e6c23f913f2ffa139c27585cb00ee01140a48ce30d920ca203bc48b0e2e139c3b1879b001a281447e88af023601d40448b2b1462023c6274065819e0cc41b6811b0e621a943b1800d044e01d403280f5140a23dc8d388cf066a050415384a30e8a1c5c23f913f2ffa172c022809d00ed01160f68061046e011406487b1068a0a4207ac00d00ea2e24010859b28ba00fc079c25d1665033e198836d02361d8c006807506de01943cd838700ee02745c48b330b3600fca2e409d8236003403a8a05007e02245958b2d14620f8c0204077801a03ec473807500ee4c2401f8b33011e2caa01fc22700ea0a640e781b3007d023e0068075261223fc410872105661a149378e8f0aa6189418f91b103664714afe9761166101de00680fb11ce2284342807512a22cbc5c28b91129a2dec371859b0e361ce42b28f5328f90196198836d00ca0a7ca17811b0e62139c28f93a1001a07ec0a088cf32a640644818a0500422e443a086372d49019608d800d00ea165c2d285af28ba23f447b88af24ae019403b4089801a2cac5938f53165901963b187170f36136c1ce8065001901de47b925711fa22bc47f88210ec60034113868500ea093c0d987170f3646c426d831f00cb01949a68b6500920042032c00d17122de4024c71b1d1d00fe48187b911ee469c19a839f054e31a2010c00d04962e5c00a8009002e2d643608b9f00ea0084328869b0d322ccc020975f0b8216ec0da811117110086006824b172e0054004801716b21b045cf8021007e01245c483070011012600686c1173e1a9411385e10d0a01d42cd945d11fe4764a028a5900822d9498980b1227e5d7c1b7826f166500fe006824b002e2d643608b9f0d4a1d8c11385e10d0a01d43ac85b30f2600fc5c4859b0ae6517445c88ff118a501452c847f084e01045b281d72cd613343d881b505061cfc30984ba807f00343608307173d0086006824b172e0054004801716b21b045cf8021060e2e22010c24b172e178400a8009002e2d6400686c1173e3e4c113868500ea166ca2e88ff280a296446f804116ca17040104017801a01d402983670c3d005600a8b97007e1a940328b5928560124006824b230a23dc92b88ff00ea16cc03b80412cd6005a03bcb5912be256c439800d00be2e241dc85b7279e06d44718b6480bf1a142cd953500be5012032c03f0d4a0124006824b230a23dc3428227002e17042db804130122e22024c00d0496461447b91a72b022d64bc7970a807f0034125918511ee455401f4017836a1cfc2f0800d0496461447b9155002e00fe9578b9e802f0034125918511ee469c47e883111fe208439186850ec6005c5ac970b2c4a089c1548623181e0dbc59981e70a422e4426d834102822e243a286890e5a165409f8024802f003412591850662257c4ad88f724ae003439183571712166c29080f32b5d005600a8323001a092c8c288fd115e1c8c7478b7d002e1d9c191800d0496461447e883111fe2084966872300ea516c5c78365037e45d4b8a82a70dde0b5c1da81b71662033c358810706f203fc024401786460034125918511ee469c47e88af106223fc41087230d0a01d40cf970b2c4a667c311836f16622e6c5c786a91d1e2df4b35956500822e1ca9a86ed1336007a00ac24b058a005404b800d230a23f44578737186e189419186b12d7623dc8d388310e4601d42ae85650d4a005c00f800d0e462d54b8582a906de59acab2804106ba2e1200fd6d50e5a06cc25182a705a1005e0068b5116f604342354015801a092c8c288fd115e1cdc61b862506461ac42b196bb11fe2084162868500ea00542b28b7b0d125b540d995952bfa0aec5958235007e0de46d6855d04fd005600a8041001a092c8c296bb11ee455403a99b1003e01942db801680cb0104198945b24ae00343428951129a2e14c04859b2a6a017e2188229044a138426f854e803f0104006824b230a23dc8aa99b12d76007c668855c803f550c00b4015801a092c8c296bb11ee455400a85c1255e005ea2d8b94802b0c8c006824b0e6e1ac42b196bb001a092c34280752fd61574575800d2876516c5ca9869165d003600684710e6a01940e2801524020dbc00f982f0992193c212944d04ca0e9419198f3002d007e00684710e6a071400a920106e610e200ac065002a10e43b3805f003e1324006820108e1007e03b801f074901de00a980f0871007e13280150872193c212890d259a0194238985b002f516c1224015802a24248be809c802b023c0448041001a1d6c2388735121601dc00f8625002e0d0c07a82a9028224344398909038a01943a585230afe15a42b892b106264c64aaf808707a60e9cb5284e3084a0054313860b045e09140d2810d83665b52047c00d0eb611c439a890b00ee007c3128017068611342bb82a908e21c7c162833112221ee44849227121620c42bf800d0bfe0dcc15c83232eda0b4c20781f8811311c4485801f0c4a005c4188065283e109431382450b8a5b5200bc06509ca148c00b83a513da0acc11586610cd2046c2ae8f0f0dae4f5c36a85cf2436049c26880e100a901de00f862500ca1394198890d038a00342ef86570bc219541228425283e537402084c90c0201dc1d2822b0cc2099a03bc00d0c8e195400f86250bc21094a6e84c9099e0cc41ac401f921622bc0068471003e) (q (ReplayFast.packedGroup 6 0x92c09e88ff1042006400f8045002a193c3a48041166e5c5402e4041801a005c09e88f722aa23f44579843175e1894020941f01110106cd8804080bb121c5ca4045802e0034125813d11ee455400f8b4b0e6a60bc59180190c9e4abc5a2401f801a005c125813d11fa22bc342801900ea1a9400f8041008a1c148ae8e4b16762d0457893ce808b007c1258019002e017459f837d002e24a44968041001a0064352813d11ee495c47f804500ea55945a0805f0b362d14379841a80bb007c020800d04961a1400c87450d4a005c09e88ff104201d400a832300fa193c02e9565090e01fca9a859b0dee1bcc50d8b2e80ff2cb4b8a8b8480bb00643a2983d06ae172a00fc00d049600643a28017027a23f447f8821003e017400a860900fa59ac22d9715090e2dea03ec37d0031017600c8017078a2cfa00fc0190e8a22bc4428017001a073439c915d1d1e159418f92c106fa0474b1392a51681006600b8045001a2ce45ac832300322d4439c824b0aca1ac200cc04500322d7400f805d30a62d4a02ec00d04961a1400b8045167200545ac801916ba007c0a382ff00fe09c40208743064601d4a9a86f7090e286c5aa401f808a2d6400b8b39001a007c312805d00fa2d442df854316aa4e7c5a9407d808a00645ae801716722d64191800d09ca01fcc0281a316a623f447b88af24ae1d5461b85630dda1cdc95f819f1b82010202ec01f0c4a011400c8b5d002e2ce45ac800d00ea0bfc341876b1bea1bb439c87370ac62d440cf84e51b820104a9a805d16a5007e022812500322d7400b8b3916b20c8c00681cd00ea01f447f88fd120621cc41888af0f7245745a8801f16aa177cb5d819f31365f7c35083d3011e0bfc4e683c104b2098c1cf408f808a00645ae800d16b2005c59c807500fa23f441881cd064622bc8ae8b51003e2d54b5d989b0cfa23dc92b893500fe60145a992bf08621bb437b84150af901fe00685970b365aa45a9407d808a2d6400680752612511c5aa92bd0b5501de1918831115e0b44377915a8033005c006878700ea190200bc00d008a005c5ac871b00ee2d742ae82b300322d441b1957705fe09d45a980ef115e046c9c98b550aa6067a00cc0170032011400689ed0f362d4c2cd8f0880ef005c0228b59056a01dc006820511ee495c47e88af110a1c6c022801712622d4439c8e8f24de1594193871709b6139c5a9859b292256bc20181830a5d01de078800c8033003403a801900ee0ad42cb8045001a01d45ae85a516a648a430c83d524f6010203bc5a5008a003403a801916a22d4c7a985af05fd00661b3800b06ce006430f87450f4201f427b91cd0f2e13ba022c24b011e011400680770e362e7a03bc08f00ee011400692f911fa22bc04a807f13da4e4c5c18b9b173e49bc7478627063e1694259811b172a46c4969815902aa151203fc095001a4be447e88af00ea0114047807705660ec408d807f17362e7c30f855d0e6e154c5ca8a310a922da40d982e11ea617d404c8b8307263a743cd40998d4e00342cd92f911ee469c92b88ff10424b34162896b12de089c03a9965119e1bdc15882af028a4d340538b6880ff023c03b800d008a046c04a92f911ee469c47e88af173e157404c9965007e1bbc59b927b00fd02661b797cb03e6097440a8f0e812b003497c88f7234e23f445788ff10e6023c03b82b3008a089c3428075008202541d895350dc61ddcc0486ed166e0cd45cd836f2e5a2e7a04ac04109ce27b49c9864317062e6c9a788e316d1023e006807506e603ec484808f25f223dc8d39928811f1b843c64077808a0cc4032c55d012d01163a2800d00ee04f447b91a711fa20c447f8821008a041c03280150552188c24382f91bd501960228745001a01d4032800b00ee04f447f82270d0a023c04e809909ca025204ec00d00ea01940058077039a1d8c3428b23093e0dc417a86210bf60a9c18f86d313e204cc84a408f8e8a003403a800b027a23dc8d38763044e0dbc3cb8387066a127c15389f109de1b4c8334045801a019403b813d11ee469c0e68227008a0dbc1c38f6d119e2c8c0a08e61014205e2022c745001a01d4032800b00ee04f447b91a711fa22bc41888ff104207343528763044e1a14c1e8045011e025404c80150c465374be08625172249bc5bd4099801a01d4005813d11fa22bc47f8821039a1a943428009167e49bc7478625063e53745a2862716861cb432f9196812b1d14c1e86a50ec659ac2db8041012a00545a29405168102560f986592282537446483ed0d9e1c0c04c82f2811f0034032983d00ee04f447b91a711fa22bc44288ff044e1a14047966b0b6e010404a8b23124a00540378487165d025600680752c4a66745a0408f801a073403a808906e2589446e82f500122cfc08e86f70dde4fba022c00d027a23dc8d388fd115e01d400584e709ca13ac13d85cb008a02241b8829911ba416cba7813081132c8c599915d165501160f6804500c203ac04a4077801a01d40328763044e1a1403b871b140a23fc47e8821115e0acc3cd940b322e0c7c0d98e8f2bfa17d41298b2b052e02841c3800080ef003403a806500421d0435287630d0a0cc4159879b272606d45c48f531c962d94020868d0b5e45e43e9867280cb1d8c198836d019e01941b8807701e6008203bc36d0e621a943b187450e2e) (ReplayFast.packedGroup 6 0xb5a07dc00906a611a2077c22f046200e2072c51709320e8a03fd2bd0021000e03f8002819f04b428e405b80b60492064d1f51895024e2628010806b0f941e58227236216b4bd1401587d2102439c80930ac6005400885570e3a00349c483bd26a2137444a8885115e14b4937820f0069024e00a83e90022024c20484b32a3a169410583b30a325a44a73871f076a1cb42ab84110cfe163c1a4409387d2017e00883bd26a2225444284dd0812159439c852f0aba14aca2b83b302363ee200ac00d00220f6426283e90126158c033815105265994c7684452ca200541ef83dd00be443200ac4e725d210243b2855d002a1d2455880c92161024e1f480930aca1022049c01107b213141f483e500ce0544a8e84e70b4a62fcb3283b30cc619ac22282a9012659fca90810702261194cc3840907be1c7cce0888111c618942ab88711e0220c40d985a305a9024e02f911e806b0f7c1e9803480cf00441de846d023100768fa800c8023003400e8067079a024c8fa801081270034033801d079a007c188875d01260bfc3a285552fa6005c249833d061e0aac11186a10aca1ce4218915b06be0a6447287d110fa07840fa84870585024e033801d079a1554033801d079a007c188833d0926159404982c30173386c2eb834c8127019c00e83cd0a46024c0f080998d1218dcbef93a126b9024e00e8067079a1d042498565003e0c4419e843109ba1d7435287630bbe1c7403e80ed061e084c19c9937055501f615480b880cf019c00e809319322f9c8c288fd115e0034033801d00fa0bfcb5a80d1193200448ae8d3e8127019c03e82ff06ce085a03ec00d00ce007469f871b00ea01f41b88093002215d464c8be70132379a049c01d00ce024c69d83e11a3a01f406798a91a5d033e0338075003a0dc469f871b0db24a32049c07d06e2019c00e8d3f0e3601d4304869b0c1a34bc23681a303aa23dc41291a724562f9c3bb81ae80fb019c00e8c4900ce007469f838500fa00440498d2f02a2033c2cb859103f6598c68e91e51932109c33b866b1a764574afc88ec819f019c00e8d3f0022068c47e88af22ba07ec64c409380ce007469f807d0022159438d8a6b14de01d42cd87db1a3a15cc19b88a111ce34ec0ef85da80fb019c00e8d3f0e360854c938d3b0c1a347439b8d2f0eee0d745f34067801a1554352809300ce01d4067807d0d0a2f8a067c0750ae6239c450859b0e36068c39c856511ee176c92b9911019d024e077800d003e34ac38d809311ce4a4497c8bde812747d400886a52fe21d141c4872d0d12007c3b1926f22ba3a3c3128c8f063e5b54ae387170222046cb70870d0396039427e8187012605ea077c00d003e03bc6dd8d291a560814390838923ea23f40088885115e054c39c85651d1e1c5c18f84db2fca5b82077c00d0aaa166c0778d311a2e068c21891f511ee004492b886a81df00342aa86a501de004492c97cd01f60bfa077c075261223dc92b88fd110a19f4721859b00fa56bc39c8565020a03ba07dc075261223dc8d388fd115e221433e8e430b3600342aa80fb1a3230fcc0b83711386636c8fa97dd054e1bbc008811b0a9a1594082c62d0c5e060c95240fb8e42003435287db00cf5fbc008401d801a00741bd8067003a477c02d80fb305d019e082801d029e50344849291039a00740828075027a1dc42cb8066827b041403a8de70c0a1dc2096c37500b503ee39e80d10021007617f8373020a0bfc1ad80fb025a324c00e82551921007609682ff027a00443a5810506b60024a1e890925221cb400e80090e6a04140e68045268e174c15388d6825b0acc398810505fe0d6c09e80110f0e05543cd811b071e1574a1e8ecb1c1605644849291296e389409682fd2c3e502c9ec83510b2e511a07dc10505fe0d6c09e80110f0e055c07d89ed0f36046c2ae8ecb02b207fc2e74159825e4f5a07dc10505fe0d6c00480fb2879055e3c3813d0022041417f835b1cf20554645801d020a0d6c914883b17ee323a0aac79b0aba3c3a07dc90901f62ee209ec10505fe0d6c39e878d121203ec5dc87870a46041417f873d0f1a242407d890b115e046c1c7871b1d1e55dc18f951506a220ec09e8bde827f477c04b4105801a0414187813f05fe477c15583393086124a09fc78706620fcc082830f05fe0aa41b9801d0a960afc39a871f064606f4aa385a903c2239439681b31e5a5a6a082c1050a461e1c2ae82c515c20032082c13f0622124c0a482ff06e650f4484917d121622bc74588890e6a1e1c2ae82c500221594952811d05560034a2b996502361b9c0828fb90ea60e149748293063e3e7c4bc413f827e0bfc0a4d6b5001904fe15589ed09260dcca1e890922fa4f3409ec14103f504ce0ab823b2e1d04c603a83b306be0f2a088c73103925a6a07fc68d090903d678c91731e3503ce0b1819c81e33f541998fc081df1594ab540eb84360a4a067ca41148a3bda064c3230765029e39c913b270a081204ec32318f9026608d803e812b15941d1408f8b5e565a044c4db269901fe08984b880fb392c7a98d1880bf007c2ae405d8e3e1c740e34045839a1dc2020c63d0c760152010d74d02f5007e7d1800c8033157487d4017a3be016a00ad39323c1003600a80210032005c004800d049604f447f88210c9e1d245999715090e2e4200ac00d002e)))) (q (q (ReplayFast.packedGroup 6 0x20c492b91a7009e0c8c154976d2c4a0b4c9f980c9138a315c0748145257e06e426f8038809f326c6118a53195100960148741000e073403a80250ae60692012c00d0aaa0264014805d0aca1d0400380750662007c64e8c2519661c141c481eb06e208b4350867d002228cc053868d084e189401292dd035a013a02ec5650e72001c03a801f0b7e456c473922722fa4a44b12863918c100a60068555013206d400680090aaa001c03a801f00522b0c6c0804da61201bc07e40298012001c0e680750b361f6c0228a891aa601bc5f74007800e003e2aa800c800f1d7c198801f003a003400381b5089e123c0a9800f0c1e107449980110d1a16bc1fb81d508320dc4116802901f600ae1b690c28053007c22786990bc210c438b80b9024212f43e38681094d003e352801d000e054cbfe800d2fe21d142478763001e10641b880290e62046c38b81af09d613a40e2830b065a0c040f8807f012600ca014c01d000e003c20c801f089e123c218875f0012589441f8841113217ccc7a84bd326e129a007c00d0ec6084ca6e97c1094e0024312806d0979001e006800f00521ce42b2804d00ba007c003853b039e0044c7a807d0485001e007800d06621d8c109802b0bfa001a03ec00f03d6054c00680290e721594026805d0e82007c3b185df0e3a00ac12e87170566071429d84eb09d20cb40e780e7002207c434685af091a625c019402b801e1a9400e81532ffa0134014800d066201f4b8994dd228207cc01583a9075e0db436786cd0516000405f80af0b5e033203ec5650e821a9400f853b00fa149202ec76307fa084ca6e97c1099609a4312854704310136014800f0e820074352801f06e201341e384dd02a607ac06387310e2e06bc27584e904320714185871d065a07c40d28061244e4d44008868d0b5e12340558460809b08b41b882570052159400f800f0e8200743af83310d420134b5292dd07a64e84ae3815303d607c40278011039e557c19f8246809f1d04b5293a10d4a1a342d78157015602b406d85fd06da08f415290c72982185a026c00f00521ce4312858b0c6e0dc42b2801f003a1d7c026836b038e017421884dd01da64dc1b4404d8d4a054cbfe86cd0d9e18dc08d8717038a13a4026971121e243b47d4906f098e013c14d92328053003c3a0800d003a1a943b184f52fe2054cbfe802907461cc408d825d0e2e06bc28b84e9038a0dc4185832d03e20c04030807f01275f7c36786cd008236bc05d80e280ff4e84b3f96510a323e9c2d780928053007427a801f088610c427f800f06460d4c38f82a900520dc411686a12c4a2664b61883d108240648d381b3115e2264423807f22b61d5432d86250be25b540dd407f8ace07e2014c5a10c4a18dc0dd89c904f1003e006801d003e00a42b38565088613fc27a83f50bc21a6406e83a300fe13840ae851703aa00440078897310609e20aec71f06465c044cc971f2d85003e00f801d0052159422183f509ea03741d1807f09be138419186990e6e21a40a0814502ba06ec31398af26fe162c476800f2df1057600e80290aca007c22183f509ea03741d1807f09b60aa438f835306461a6439b815d106222bc1688c37036618d20aec01d0e8a1d8c39686ff09ea054c00686a5107a21c4b1293190a2e02c41a08233032d01fe39b85e10ebe07441a186250c4e22540dd934d00fd037600e80290aca13d41fa86990bc2007c221800d0ebe1c5c26d80dd0a2e0754008934d04f250fc44b40dd8e2e136c34c85e10d4a054cbfe801f0aca110c218875f045a05740dd81c5063e4dfc45780dc838b046c926415d803e110c254801104f2494c9a64029803a1a9400f81c5005213d41e383ff07fa13740a997fd06e21a6c063815d041e08642548011023e09a20aec2b30d4a5ff43a28739003e0f1c47388e5244e21f49a892a500220474254831d0432075c9c540c78e720cc4265825b018e4572014c01d038a007c0148443087e14ec0a98881048e02e41b5968522b902e635297fd0e2e12a4090801110e2238a014c01d038a00a40e981cf00221d7c352874502a65ff425480b90566046c39c84310a62057438e80e715ea46c418f8753049264dc47641d389ba1ce40448531069e0dc48ae8353018f1c7c15497f88113073c00884dd0e7222040fa903110fa189447292bd22b6071a014c01d038a1a941fa851702a65ff439b8089002200a438b83a32d0a456a014c3710e6e178421884db018e0e8c1a9871f0552192401440c7895206ec0638278838b00340e281d909ea0fd40ea873700220226262859903a6176c19188a10746489c044871683b3076439c81c5001a0e2c30181d5002202dc295811d09961c5c030814d018a065a0eac60303a907660e2800d0c06073c00881d58d1a16bc1fb809f07ae018423941cf898a1aea0e2c00d07161a9400f8443078e10fc39c888107ba091c3448341004a109cafc888711da14b48ad84db0e2e0daa0dec59f0b32110a0dbc6830b3e37320d7c6370e1e4e84b5241a58aca1ce444188e729221d3c1e986252d49058e0eb88ed11ca476443e826d0a5e02c4c32405786a2015a09ec50b090204f20acc4d51889055e9d0848309aa12020aac5650e721c6cadb875282a70e24006413d9e7e0042096c3cb05320fe208cc6872bf904468848f4708a6449a082c2cf0dce) (q (ReplayFast.packedGroup 6 0x5ff4018811b00a61c5c15984a9249a11a422484fb08ba136c27584e9034e0cac19685650e3a1234b5180e7312e2b1c0cf40318d4a0e24bf685550002001c00f80310b0e11a422484fb08ba115c218856522ba022447688e5033e21f404c9491034e0f4c8a08125326e0932018c6a507125fb42aa8001003e005c0a7866f24c6015c38c872d0442000c01884cb06d6071c04a83a306d210c43ae808909ba64dc076834e8063053c337872d0e32005c00f86a507125fb40008031004b091c012828e80630c8c0a79263044219bc396871907120b0425092670576005c35297ed00221554000802904f2137439c85651d1e239443e94910a5e0f4c08e81e307ae044c233402986461a943a297ed0532009410c81bb0d42137439c85651d1e058c073402586465c540df8c4125d6207c03b82ad0c5a18bc4188565020a13fc3e14003889e002424784a7097a1d7421886a1120d0006008800d02a61d140128029039a01141b685550b5e1a94bf6913f008205340a5818700ba00c415e8603280e0c7495195cf28f206b4001813b000101763a285af0d1a0f5c03193a1237a120c069816525461142020c025039a00a402280070082027c02e8124808300940e68029008a0db404b87930cda16bc99386a52fda001c0bf80a11cc2049430180408007045c08985af062e202415e80032b0e0f5a020c5af0d1a044c08b83d700c623cc8de804100aa07a496e405d86da07342d78e61014205fa022c5af2896005c1c18161029e398416080a102b2120c12f83d7022605ea014c0250aaa01d400f80290706053c07e82c10b3615ccadf804511ce38bc47f88f724ae00acc888bbb22ba2fba015c01f01fa053c00b944b00ea2fa4ca4999c8053001c00f8bd1004a155403a80070b36011447e88f7115e495c8fa802900562f3a026c08b333900ae8ae991118f500a60da991119c900962aa8007003e1d8c029802501fa2f5c5e685ed0f362f3a012c05300ea001c352801f0d0a009467d871b040a23f448188af0f7200ac18f80288057007c0038cfb009a3a3c67540258d0a014c2aa8075000e166c45b88fd120622bc3dc802b009a007438d8e8f004a3372026c0070d4a5f340e197ec80570c7c352802982a600acbfe402580ea3234a9a401d836a392c6724007801a007408d800700ea1a94012859b02a65ff438b84db005200442d784a9249a38bc195832d3386123447b92570af2109c06680ff079202b42844029a86a477496340258aaa0094026838b000e0074014811b0e6201d4352801f0ec6237c301825d0e2e01840ea814d046e031400891f7052a167ca1a86d30d9e03f447f82271042465c9268301032d0136003801d00521cc400f804d036a318c6a7874502a601743908d81035e02e46c3405d86e2046c03a801f00ba1dba026c007003a00a408d8075003e1c6c3b7804d06e2017601f80fc809b001c03a871b003a00a43b788fd115e1a9400f8c55189a3a3c38281532ffa0c7c008802b89520712014c01f00d9009615a801d803a001c03a81cd004a00a401582a9009a0174037859b0fb61374022800d13be155439f8d5880df007c6318371283201b634280fc80bb001c00f83230e7215948ae86b111ce4a440d1859b01f90136003801f001a15540268d430192166ca22404d836a0c8c003801f009a3154bf180fc809b06d40038075086237cc2b9859d0dda239c41a9019186e5db4b12862503663164b6a96bb18ad00ae0148007003e00342aa802b1846329c64d86e30d0a2ef2015c007001200342aa8029004a01d400f87390aca00ac61089eb193a327c2cd857309ba150c57788830a5e18a431581828057001c004800d0aaa007c02780110d1a00942d783f70052073403a83310fb632d461283dd06e2054c0154029800e00a4004800d0aaa095c01281cd003e075400881a90d064d2c47f920f10e6013c655804d1935013e25a8705193900a60128007039a007c014800f001a075400884b5269623fc47e8873115e45746c388e31a9d00a6154800700ea007c0da8323001a1554014867d2d764c246b28d4711fe23f40ea859b2a6a483c41888af00221bb4c728b03186d00a600381b5001a155412b801f03aa0044341859f269623fc47e88f7241e21cc41888af24ae5db40d980291aca350c026c5e10d324c648d198831bfd00a600380750552167c0da83230d064f8c00685552b8234349a68143186e137c31296d51ada2a746a280ef2809009600381cd00ea0cc43a0800d0aaa02640148025009a166c2b98fe311ce069447b9257009e01746a294dd09da4afa02ec04d000e01d43a080250052166c7f188f724ae167480c83310ae6239c0e681a5009e20d44118623009a001c03a800d0e820094be780290b363f8c47b92570b3a4064198857311ce07340d2804f05524fcc0a28141106a0c8c16980e92ca6041c3f496bd07161554b8994dd03e60e841b6898b0d9e0a2c3328191035603c2027c00d0e825af41c58555013232a464d92bf29ba1bb41b686250d9e07bc8c8404d804a00a400685550132001c00f804d194e32cc2b294dd0cfa1894053404d801a155404c800700ea0c8c0aa800d0aaa026403a801f152e01346b14025801a155404c8007003e00940278c55194e358c1b897fe809f0094014800d0aaa026400381cd00ea166c7f188fd11ee) (ReplayFast.packedGroup 6 0x157400487311e1e05dc042861f073242fc1c882f70031004e00080090aba0094014801f1e8e00040b680090aba3fb47df900301d216bc00996ad2d5e3e7406f9887083e4464884913700f644ba009c001002215740b690031782449c8b784c50a06446488482c90026530a014c001001200342ae93c515d6107c7f6812f2cb5009600080090aba009401481651e8d00a6012800d029e0004004855d012e0b14a5b8fbe804b000408e8009001a15740cd8199004a187c014802b02ee03d2015c001001200340cc819b0aba4f140bd94ad2baa178c12082c527ad00a60b88f46804b0004004800d0aba0d440128189003e4f14a7e8aea804b00041a880090aba1a34012817902fa11d423795d522ce1452012c3510049007e0b98f468013000400f85a50b9200ac004402186a20e4402840098002007c2d285c90a4600242ae91731c161e6c016401f80020024006855d003e00842e480290a7e14dc2b5856d22ee382c7de85d71f6a00b43988f711f3a05ec0c0818d041a48c2016c001001a15740254029800200842e48523003e00242ae917323590086000801f001a15742dc815109ce5b6c0d88447088a010401093dd292e631c723401f803e00040b8861f004b003408d80a8803f00042ae800d003e05fc01d8025005200b4013402986120654014403b954a4bf401999cd24c900ce1718096805b0004015c00d0aba046c0254025803e002408e800d0162065c1bd8024804f3b1c09e40258002157430e401f800200342ae814f0c390026000800d0aba002400f8187004e3e440b281691e363fac0408024803f0004004800d0aba007c7c8802b02e205cc7f585d70baa3f947f38f9d01be3b1cac3853731da27f408998990066046ca85809680570004004855d003e3e447e18f1b010600947f581750c3e141c023802b1ee6046c1cd8421000a48247e8402b89aa135c1cd8421000a12447e840258baa3f9cac3850b1fc23f7422c802c803f0004006855d0322064c01e801f007604bc2e48025005342e42ea944e804b05fc0bd8aa525fa627cb31401f800215740068191032600f400f802502e246b2012c001025e024200fc0010aba00340c9817302ee00947d54009800200342ae8009004e007c000855d001a06440c9803d1f0a17540158f88803f00042ae800d0012009c0838f4f003e16e4022802902f5011604680d72baa08fc057401f8002157400680091e9e06547ed8027008a007c0124045800217242ae800d00123d3c0ca8fdb020e009c0bc8397072a00147e88001001215747a780d92c1a00340ca9479328a477c35480c50bca4942013c18703163d3a004c001001a1574004818d030e3f6c1cb8005004e3fac0b78024804f00042ae85d70baa3f947f384f3072a3f42012c3910c3d002600080b1020e00342ae80090c3e00940138177007a44846f74041888e10ec010989e807b00040cb93d1026e1724b3b96492af606c2013c001020e05ec00680b1032e1694013403b801a00ae01585b9005100ae000800d004f04bc2e440258002002430f8107001a15740c98fc301d2007c0bd8f1b004a011c7ca8029004e104c26c803d021603843f380050f9e0a64af54029800216942e44027800216e404280b4804b00040c985a50b923a34291853f0a6e3f8401380251fc9009e3ef85031fb900962b18597010e38941b784c30bb622848be8505007a125c69386fe803f00047e180e902ee3fac2eb85d51fca3f9c7ce80df31da107c7ee844b2a123f84746853d095d00260008107001a15741a8817902fa00240c98fc3010e0e647e8839b000a007cbc9861b0fc21f9c1aa87d51016582412b8e091f8a0becaf88fc6803f389416282cd004e3f12004c0b1001a065c000855d07220e6485081c1000204d40069209025e0c1400485c8803b0004032400f9782140c08840098eca37c2003c0cf0019000e8f5994a8003007c00680072896005c2aa83832f6e053c02b80090cde0aec93187190e5a088400180010746110c01482788003007c0068007029e00041c197b7001219bc3968555002e015c93182210006003c1b581cf0995003e00f800d000e053c000944b07065edc004866f0e5a155400b805724c6088400187190a560092004c00d000e0e0cbdb801f00ae0004225859f2bee23dc92b88ff1042053c00b944b001e06d4004866f26a21cb460197151b01003e006800707065edc00f80570002112c2cf95f711fe1a0c2aa80172896003c191804f0056329c3798c9a801f003400383832f6e015c000844b0b3e57dc47b925711fa22bc47f8821039a1a0c2aa801728963a3c0158299044657f412880a3003a343400785670ea500760068007029e0e0cbdb80172896007c65397150cde1cb46b1400f9d1e167c686934d05121bcc3a884e109be326c53a803a800f003435297ef000e000400f801d08d2112422e81cf001e13ea00ec01d003e001c0008031059601d4341943511fe23f490788af008a12d42318a23036a1c6c0078cdd008254d2022ccfb009233aa00ec007001a000400f804508f215548fa804d00ea1a0c25a809d0039013623484570a561172022c31f0002001c0a3800d0e62046c3a2855523ea054c0e29181056606bc39740419c5a138426f804c8063167c2cc84488003003400080110b5e1a3400386a5003e15541c497ed0e8a))) (q (q (ReplayFast.packedGroup 6 0x76000801d0e361dbc47e88af0c4a160c47b9155072a50f200ec00d000261a400b910f0d2e00742f580010e361dbc47b91553259007600098690e361dbc47b9155287a005c09c40018076000400e802f0012008400685c30062007c7458899004617cc2d781e4804700ec0178009004200342e180310002007400f8e8b1132175424585630aca159c01e80370022010cb6f8997094a12ac26f90ef00d23dda010c00d001200bc2b1803b0042008c01884e50059008e0119133099a0262010c009005e158c00e803b0b5e01fc008802d0062010401080388083000400f85f88063110c2b2844e805f003400e804b006200bc010801d007343ec01bc001070a0dec072845c806300ec00e802f0012170c010800108863a2c44c83a3007a00444cb85990dda3b5c48588af22b617ca017c01d0076000400f803b0a4600240178011086e1334000873d003a1e344858885115e00c426e852d07a601ec0474031a54218941b58c37089d00be01d80010e7a007401085f906d61e3448588af22ba113a010c03b0002007400fc13f000d007601d800103b600340048045014a00bc1b7803701960cdc0018011003e00c400e856500824d4405b899f1136226408e86972032243c040819f004264a200ec001003a09e2001c6a70d1a4c3c95084cd0962000c05e821d022a2992017c03b00020114052878d121245f4913890b115e24344108009001a076c08d803d002217cc02393510ab21124024809f005e0a3c21f805f22ca659429d842f08560ac4157838500723eaa02fc69f0232164c0d985488093046c1598001048e1c742d3926f1d1e10fc312831f1fbe606a023c0010886117404d8278808b00340978523058a297a020c00106de0dccbdb8448807700249c4800c806b33ec601900718c500c6253844f08d2581c20e401d88861174b0383f4802b087c30c800723be0032000c06f002a000404b401580120074022800d271201bc01e8015098601242b28066802b0074006806f007a1a9c00080310daa1a2400a4031803a0034037803d000200d402380310082551400a4031801a4e24018801d008a01bc01e8011023e00ea01ac00d271200c400e804500de00f40089351112e208408d8001070a032c94e803b052e1a1c01a967900bd00f69c485af086e13348bc959725420f0c19b967b00f5007600e82c50f36046c291800d025e01bc9eb401d80020072016c5c30421000600480010076516c03680490ece1e6c0168323011a1da43128627283e0102000c085007600c403c806100da025401e8431029200b4046800d23be499400b80010442376a04ac04900c201b438e808500761a04018804505761d9c04a802d02360d9cc07949f04d6011c11c950b0366471411187b1028200442169583112e4b34aff85f700821894c0d409580c201b401d800d0092499c0a7801725d618943138041012a0faa030c049001202140518047006228c4008842d0e5a00ec02287670142046cc89836704d604cc0e48061203e0bdc020940d0512050425640a19462028400840a3946200440428031008a603c050c52b005902163be85a502b614a404240918d121a9c268863f0121027e0f597c130e25524aa2409d80de44b204cc5990021000e21b8003265d02560948113034101f603a807c812701d40444001800204b201ac001006902460008630802b000400a405f8002017a033c00100cd02360008130806f000401b408b800203da044c0010c3d021e00083b0810b00049e1408380025a0a040c001181101fe000808480fb00042d6407b8002303203cc0010b0101de0008af880df00042ae406d8002155a032c00118e1018e0008cf480bb00046bc40598002317a02bc0011961014e0008ab280a300041c6404f800231d2026c0011a2101260008408808f00041fc404580020fa2020c00107bd00f600083d8807700041e5403180020ef2016c001076500ae0008c18805300045fe402780023052012c0011a0d00660008d72802700046cb400f856661fc8d840098026002400c800f000215742d780a102b22bac000855d0142009cb2d923c801f000400c800d001253a4009855d0022003c89981bd0166115499a98c9224d003e000800f001200342ae8025029e499c1bd926500f203ca012c001010a00242ae8f0f001a00940148fbf02ea144c30f82f7301900a600080851e1e594c7f68561031e061417e830d0a0a143c02c9003217e4124897910901d207f420387c2804b00042ae8009001e0214787800d21f6007416282b302362ac40918305217e54541c9816f000a067490d9464801f0004006800929d215748ef838521f6007c899800f012d007e000801108da0dcc018400f8002004400c8013014200242ae800f0526140cc768110801f0004042855d0012046c7df82c504ae004400980a1001a4fc408787e10faa64847c680bf2e12003a00cc00100260024006855d09ca148c78780a1025e08447f691731f7e142c089850d0a0e4424489913308b20044031960e8027000400980090aba3d1c00c802517822bacb56801f2b9a42fa012c0010026148c2ae80091e8e006495190bf003e00a49e296531d8e3efa00fc0010aba05dc210401980021cc416285230012157408d8fbf021e1f9c42b8019278a2bac7ce80df083e63b488491a508965a3c88c40198002) (ReplayFast.packedGroup 5 0x2401e8db9039a02949d1400f811600160008009003a0014009807501120d9c00780870b36007c0d188ff11fa2084457800d002e034401480570d0a30dcb8a95fd0c4a043400c4013800a00740048001001e021c68680110b5e24aa007c00500125d0c0064005812e007400480010e3600842cb802306a205dca2388fd120622bc3dc802f000a01c4269800f063e3a3c0098297054200340758bc10b86016400d80628027134cc66800c801f002400284d300e600bc010802302ee05d415986a705e206cc00798cd018653e402880d52f89003e002807100e600bc01085970002008c1a8944711fe20840bb871b052e0a845ff800f0d0a57f42fa8124801f0024269848b000209dc0758f4101f2040a002c02f0042165c000802306a2511c47e88af02ea00740048509000a015400982b305e21c6c3a4809f001e471409396390c4a49bc4eb8018802700bc284800500aa0084011817505660bc40d9859700020d44a2388f7234e23f445788ff10420074004871b00261a2401287370bce00b434295fd004e04940188063003e16940434031b24e0032016c001003a002413b97852712021c00f821b0051009e15982f103660b1438d85f5052e3e7c035930f260a0dbc0088625279a49bc0db85630ace0424bbf8052804b511c47f88210e36009c0cf86852bfa17d4032806b070a0032009c02f0a120084011817505660bc40d98001058a007438d8025004e067c00980770bea275c10480311f3d00960048001004600bc284802102ea0acc17881b30b2e0d44a2388f724ae23f4457801d0e36154c016802505024c5c2fa40058042008c0ba82b305e2165c0008351288e23dc92b88fd115e007400481f703d6486c0e580051f3e00cc016936a80670b14009807713ae00c63169232805f00842cb800100460d44a2388f724ae23f44578175003a002404883e7020200b42d285af010e00447a9800d0b860172016c2b30aa616942d7808700224d4400685c30031008e049800080430004049802100120b14011848b005a3fac017900102f61baca43803305d200347c487f3217a40a406080cb03ba0c6cc0582a507f6159c13e92e9013900be7f5816728ae3ef2016c009058a008ca0d800d025e061c080965b15d5008e245817102d63ef480097930fc21f543f694871fd6008ca3994831f11008e98792a1099a10dc056815f026e37ba010c01d00121a9c000859b0b3e021c008807d08821a34bae959704c2022200fc0750b36511c47e88af0e3612d493780110c4a4a8200ec00100ea1cd40048001003a191434187890022242c48492a1099a22bc9488625288e44ec2cb85631bdd)) (q (ReplayFast.packedGroup 2 0x6001800d001600140008009001e01d410f859b077e0054003812b0369003e601803519f60cdc3608d86800700340058001000a021c0048097009a166c08d802b116e23dc92b8003009e020c01f4003866e649c0658003036a4d44008400b801a000403a800b06ce003c19891df00b60dd410f869f01a2) (ReplayFast.packedGroup 0 0x378009000212cc00081510019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43281 : (runProg 6 (evenMask 217) (s43281,get4 s43281 0) p43281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h47 h48 h64 h78 h86 h91 h96 h106 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u32 (R u16 Z768 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z777 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z778 16) 32) 48)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s43281 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3479,(R Z7394 u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z982 4),Z4296,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R Z5167 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2608,Z6150,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z176 1),Z3716,(R Z7677 u64 64),(R u1 Z176 1)⟩,⟨Z1165,Z4533,Z1165,Z1165⟩,⟨Z1972,Z5334,Z1972,Z1972⟩,⟨(R u53 Z2760 53),(R Z6489 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3878,Z7804,(R u65 Z430 65)⟩,⟨(R u91 Z1375 91),(R Z4726 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2171 106),Z5572,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2933 121),(R Z6692 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4142 u86 86),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1594,(R Z5027 u15 15),Z1594,Z1594⟩,⟨(R Z2321 u47 47),(R Z5825 u124 124),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3207,(R Z7026 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3531,(R Z7551 u64 64),(R u65 Z25 65)⟩,⟨Z1023,Z4386,Z1023,Z1023⟩,⟨(R u68 Z1863 68),Z5197,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2663,Z6226,Z2663,Z2663⟩⟩,⟨⟨Z228,Z3759,(R Z7704 u64 64),Z228⟩,⟨(R u120 Z1215 120),Z4604,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2005,(R Z5370 u124 124),Z2005,Z2005⟩,⟨(R u53 Z2822 53),Z6534,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4052 u15 15) u86 86),(R Z7837 u47 47),(R (R Z515 u12 12) u15 15)⟩,⟨(R u32 Z1405 32),(R (R Z4920 u15 15) u86 86),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u106 Z2188 106),Z5674,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2951 57),(R Z6805 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z757,(R Z4170 u86 86),Z757,Z757⟩,⟨Z1659,(R Z5056 u15 15),Z1659,Z1659⟩,⟨(R u106 Z2379 106),(R Z5867 u124 124),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3263,Z7128,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3595,(R Z7622 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1082,Z4469,Z1082,Z1082⟩,⟨(R u117 Z1911 117),Z5249,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2705 120),Z6362,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z316,Z3794,Z7733,Z316⟩,⟨(R u121 Z1279 121),(R Z4638 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2029,Z5407,Z2029,Z2029⟩,⟨(R u120 Z2895 120),(R Z6566 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z599,(R Z4079 u15 15),Z599,Z599⟩,⟨Z1476,(R Z4944 u15 15),Z1476,Z1476⟩,⟨Z2222,Z5707,Z2222,Z2222⟩,⟨(R u121 Z3036 121),(R Z6873 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z885,Z4212,Z885,Z885⟩,⟨(R Z1738 u42 42),(R Z5082 u86 86),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2444,Z5998,Z2444,Z2444⟩,⟨Z3353,Z7184,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3645,Z7646,(R u68 Z160 68)⟩,⟨Z1141,(R Z4504 u124 124),Z1141,Z1141⟩,⟨Z1948,Z5286,Z1948,Z1948⟩,⟨(R u117 Z2739 117),Z6430,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3841,(R Z7763 u47 47),(R u68 Z379 68)⟩,⟨Z1325,Z4689,Z1325,Z1325⟩,⟨(R u57 Z2102 57),Z5536,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2914 57),(R Z6642 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z641,(R (R Z4112 u15 15) u124 124),Z641,Z641⟩,⟨(R u32 Z1513 32),(R Z4993 u15 15),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2241,Z5752,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6973,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z942 u27 27),Z4252,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1788,(R Z5132 u86 86),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6078,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,(R Z7277 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3491,Z7502,(R u1 Z11 1)⟩,⟨(R u4 Z989 4),(R Z4304 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z5178 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,(R Z6166 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z188 1),Z3722,Z7683,(R u1 Z188 1)⟩,⟨Z1175,(R Z4543 u124 124),Z1175,Z1175⟩,⟨Z1976,Z5339,Z1976,Z1976⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6494,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z3882,(R (R Z7816 u47 47) u64 64),(R (R Z461 u12 12) u14 14)⟩,⟨(R u91 Z1379 91),Z4732,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2176 106),(R Z5578 u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2937 121),(R Z6700 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z745,(R Z4154 u86 86),Z745,Z745⟩,⟨(R u91 Z1598 91),(R (R Z5033 u15 15) u124 124),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2334,Z5830,Z2334,Z2334⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7033 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3548,(R Z7563 u64 64),(R u65 Z29 65)⟩,⟨(R u53 Z1033 53),Z4392,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1874 53),Z5206,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2674,Z6254,Z2674,Z2674⟩⟩,⟨⟨(R (R Z254 u8 8) u14 14),Z3763,(R Z7717 u64 64),(R (R Z254 u8 8) u14 14)⟩,⟨(R u57 Z1242 57),(R Z4612 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2011,Z5384,Z2011,Z2011⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6541,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4057 u15 15),(R Z7842 u64 64),(R u91 Z531 91)⟩,⟨(R (R Z1418 u12 12) u27 27),(R Z4926 u15 15),(R (R Z1418 u12 12) u27 27),(R (R Z1418 u12 12) u27 27)⟩,⟨Z2204,Z5681,Z2204,Z2204⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6828 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4182 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R Z5062 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u78 Z2383 78),Z5946,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3319,Z7140,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3615,(R (R Z7631 u47 47) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,Z4478,Z1093,Z1093⟩,⟨Z1919,Z5257,Z1919,Z1919⟩,⟨(R u53 Z2723 53),Z6378,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z323,Z3803,Z7737,Z323⟩,⟨Z1300,Z4643,Z1300,Z1300⟩,⟨(R u48 Z2041 48),(R Z5415 u124 124),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u120 Z2900 120),(R Z6597 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4090 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1496,(R Z4950 u15 15),Z1496,Z1496⟩,⟨Z2226,(R Z5722 u124 124),Z2226,Z2226⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6898 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z899,Z4222,Z899,Z899⟩,⟨(R u106 Z1749 106),(R Z5087 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2448 u112 112),Z6014,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3372,Z7228,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3674,Z7650,(R u68 Z164 68)⟩,⟨Z1150,Z4508,Z1150,Z1150⟩,⟨Z1952,(R Z5300 u124 124),Z1952,Z1952⟩,⟨(R u117 Z2743 117),(R Z6448 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3860,(R Z7768 u64 64),(R u1 Z392 1)⟩,⟨Z1331,(R Z4697 u124 124),Z1331,Z1331⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5541,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2919 57),Z6654,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4116 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1536 78),(R Z5001 u15 15),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5794,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3158,Z6988,Z3158,Z3158⟩⟩,⟨⟨Z950,Z4268,Z950,Z950⟩,⟨Z1802,(R Z5139 u86 86),Z1802,Z1802⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6094,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,(R Z7287 u47 47),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3500,Z7517,(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),Z4310,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),(R (R Z5184 u86 86) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2635,Z6193,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z207 65),Z3733,Z7688,(R u65 Z207 65)⟩,⟨Z1179,Z4550,Z1179,Z1179⟩,⟨Z1990,Z5357,Z1990,Z1990⟩,⟨(R u117 Z2785 117),Z6514,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3886,(R Z7826 u64 64),(R u78 Z472 78)⟩,⟨(R u91 Z1387 91),(R (R Z4909 u15 15) u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2180 106),(R Z5585 u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2942 121),(R Z6710 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z749,(R Z4158 u86 86),Z749,Z749⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R Z5044 u15 15) u124 124),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2345,Z5837,Z2345,Z2345⟩,⟨(R Z3237 u47 47),(R Z7052 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,Z7583,(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),Z4404,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),Z5226,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2689 u56 56),Z6274,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z281,Z3780,(R Z7722 u64 64),Z281⟩,⟨(R u57 Z1254 57),Z4618,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2018,Z5389,Z2018,Z2018⟩,⟨(R u117 Z2846 117),Z6549,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z541,(R Z4065 u15 15),(R Z7849 u47 47),Z541⟩,⟨Z1447,(R Z4932 u15 15),Z1447,Z1447⟩,⟨Z2213,(R Z5695 u124 124),Z2213,Z2213⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6838 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z859,Z4190,Z859,Z859⟩,⟨(R u65 Z1700 65),(R (R Z5070 u86 86) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z5962,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3327,(R Z7155 u47 47),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,Z7637,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,Z4484,Z1100,Z1100⟩,⟨Z1935,(R Z5265 u124 124),Z1935,Z1935⟩,⟨(R u53 Z2728 53),Z6394,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z330,Z3809,Z7750,Z330⟩,⟨Z1310,Z4673,Z1310,Z1310⟩,⟨(R u120 Z2062 120),Z5523,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2904 120),Z6610,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4099 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1500,(R Z4970 u15 15),Z1500,Z1500⟩,⟨Z2233,Z5730,Z2233,Z2233⟩,⟨(R Z3074 u64 64),(R Z6931 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z914,Z4233,Z914,Z914⟩,⟨Z1761,(R Z5107 u86 86),Z1761,Z1761⟩,⟨(R Z2452 u112 112),Z6030,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3378,(R Z7247 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3683,Z7656,(R u68 Z168 68)⟩,⟨Z1154,Z4512,Z1154,Z1154⟩,⟨Z1961,Z5306,Z1961,Z1961⟩,⟨(R u117 Z2748 117),Z6456,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3864,Z7782,(R u1 Z402 1)⟩,⟨Z1338,Z4702,Z1338,Z1338⟩,⟨(R u121 Z2125 121),(R Z5556 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2925 57),(R Z6670 u64 64),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4120 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1555 32),(R Z5007 u15 15),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2295,Z5805,Z2295,Z2295⟩,⟨(R Z3181 u64 64),Z6992,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u91 Z958 91),Z4278,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1813,(R Z5146 u86 86),Z1813,Z1813⟩,⟨Z2573,Z6118,Z2573,Z2573⟩,⟨Z3425,Z7333,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,Z7525,(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z4376,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),(R (R Z5191 u86 86) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2659,Z6210,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z214 65),Z3739,(R Z7696 u64 64),(R u65 Z214 65)⟩,⟨(R u32 Z1184 32),Z4592,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2000,Z5362,Z2000,Z2000⟩,⟨(R u53 Z2818 53),Z6526,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u106 Z482 106),Z3954,(R (R Z7831 u47 47) u64 64),(R u106 Z482 106)⟩,⟨(R u91 Z1391 91),(R (R Z4915 u15 15) u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2184 106),(R Z5660 u124 124),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2946,(R Z6747 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z753 u80 80),(R Z4166 u86 86),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5049 u15 15),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u48 Z2350 48),(R Z5860 u124 124),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3258,Z7109,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3589,(R Z7596 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z4416,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),(R Z5232 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2696,Z6350,Z2696,Z2696⟩⟩,⟨⟨(R (R Z306 u8 8) u15 15),Z3786,(R Z7726 u64 64),(R (R Z306 u8 8) u15 15)⟩,⟨(R u121 Z1271 121),Z4628,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2025,Z5395,Z2025,Z2025⟩,⟨(R u120 Z2891 120),(R Z6557 u47 47),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4074 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1471,(R Z4938 u15 15),Z1471,Z1471⟩,⟨Z2217,Z5700,Z2217,Z2217⟩,⟨(R u57 Z3002 57),(R Z6855 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z873,Z4199,Z873,Z873⟩,⟨Z1724,(R Z5076 u86 86),Z1724,Z1724⟩,⟨Z2440,Z5982,Z2440,Z2440⟩,⟨Z3339,(R Z7166 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3639,(R Z7642 u64 64),(R u4 Z146 4)⟩,⟨Z1132,Z4493,Z1132,Z1132⟩,⟨Z1942,Z5280,Z1942,Z1942⟩,⟨(R u53 Z2735 53),Z6410,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3835,(R Z7758 u64 64),(R u68 Z366 68)⟩,⟨Z1315,(R Z4683 u124 124),Z1315,Z1315⟩,⟨(R Z2078 u112 112),Z5530,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u120 Z2908 120),(R Z6626 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4104 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1505,(R (R Z4976 u15 15) u124 124),Z1505,Z1505⟩,⟨Z2237,(R Z5744 u124 124),Z2237,Z2237⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6961,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z930,(R Z4243 u124 124),Z930,Z930⟩,⟨Z1776,(R Z5113 u86 86),Z1776,Z1776⟩,⟨(R u48 (R u16 Z2472 16) 48),Z6061,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,⟨Z3385,Z7259,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3690,(R Z7666 u64 64),(R u68 Z172 68)⟩,⟨Z1160,Z4522,Z1160,Z1160⟩,⟨Z1968,Z5328,Z1968,Z1968⟩,⟨(R u117 Z2752 117),Z6470,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3874,(R Z7793 u64 64),(R u65 Z418 65)⟩,⟨(R u91 Z1370 91),Z4707,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2164 106),Z5561,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2929 57),(R Z6685 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4126 u86 86),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u91 Z1590 91),(R Z5021 u15 15),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2316 u47 47),Z5810,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3200,Z7012,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z973 4),Z4290,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,(R (R Z5162 u86 86) u124 124),Z1817,Z1817⟩,⟨Z2585,Z6130,Z2585,Z2585⟩,⟨Z3441,(R Z7361 u64 64),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3486,(R (R Z7396 u47 47) u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R Z4301 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),(R (R Z5169 u86 86) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2609,Z6154,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z180 1),Z3718,(R Z7679 u47 47),(R u1 Z180 1)⟩,⟨Z1167,Z4534,Z1167,Z1167⟩,⟨Z1973,Z5335,Z1973,Z1973⟩,⟨(R u53 Z2761 53),(R Z6490 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3879,(R Z7807 u64 64),(R u65 Z431 65)⟩,⟨(R u91 Z1376 91),(R Z4727 u124 124),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2173 106),(R Z5574 u124 124),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2934 121),Z6694,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z742,(R Z4144 u86 86),Z742,Z742⟩,⟨Z1595,(R Z5028 u15 15),Z1595,Z1595⟩,⟨Z2322,Z5826,Z2322,Z2322⟩,⟨Z3208,(R Z7028 u47 47),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3534,(R Z7556 u64 64),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),Z4387,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),Z5199,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2665,(R Z6230 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z238,Z3760,Z7710,Z238⟩,⟨(R u120 Z1218 120),(R Z4609 u124 124),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2007,Z5371,Z2007,Z2007⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6536,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u27 27),(R Z4054 u15 15),(R Z7839 u64 64),(R (R (R Z518 u12 12) u15 15) u27 27)⟩,⟨(R u32 Z1407 32),(R Z4921 u15 15),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2189,(R Z5677 u124 124),Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z6819,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4172 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5057 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u106 Z2380 106),Z5868,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u120 Z3292 120),Z7129,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3596,(R Z7626 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1087,Z4470,Z1087,Z1087⟩,⟨(R u117 Z1913 117),Z5250,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2716 u124 124),Z6366,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z317,Z3799,Z7734,Z317⟩,⟨(R u121 Z1280 121),(R Z4639 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,(R Z5409 u124 124),Z2030,Z2030⟩,⟨(R u120 Z2896 120),(R Z6568 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z618,(R Z4080 u15 15),Z618,Z618⟩,⟨Z1484,(R Z4946 u15 15),Z1484,Z1484⟩,⟨Z2223,Z5717,Z2223,Z2223⟩,⟨(R u121 Z3037 121),(R Z6877 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z887,Z4218,Z887,Z887⟩,⟨(R u106 Z1743 106),(R Z5083 u86 86),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2445,Z6002,Z2445,Z2445⟩,⟨Z3355,(R Z7187 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,Z7647,(R u68 Z161 68)⟩,⟨Z1143,Z4505,Z1143,Z1143⟩,⟨Z1949,(R Z5289 u124 124),Z1949,Z1949⟩,⟨(R u117 Z2740 117),Z6434,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z384 u80 80),Z3854,Z7764,(R Z384 u80 80)⟩,⟨Z1326,Z4690,Z1326,Z1326⟩,⟨(R Z2105 u42 42),Z5537,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z2916 57),Z6646,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z651,(R Z4113 u15 15),Z651,Z651⟩,⟨(R u32 Z1515 32),(R Z4994 u15 15),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2242,Z5790,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6979 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z943 u27 27),Z4258,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1789,(R (R Z5135 u86 86) u124 124),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6082,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3413,(R Z7280 u47 47),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,Z7503,(R u1 Z12 1)⟩,⟨(R u4 Z990 4),Z4306,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),(R (R Z5180 u86 86) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,(R Z6168 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z192 1),Z3726,(R Z7684 u64 64),(R u1 Z192 1)⟩,⟨Z1176,(R Z4544 u124 124),Z1176,Z1176⟩,⟨Z1977,Z5352,Z1977,Z1977⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6498,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),Z3883,(R Z7820 u47 47),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨(R u91 Z1381 91),(R (R Z4904 u15 15) u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2177 106),Z5579,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2938 121),(R Z6702 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z746,(R Z4155 u86 86),Z746,Z746⟩,⟨Z1599,(R Z5034 u15 15),Z1599,Z1599⟩,⟨Z2336,Z5831,Z2336,Z2336⟩,⟨(R Z3233 u64 64),(R Z7034 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R Z7566 u64 64),(R u65 Z30 65)⟩,⟨(R u53 Z1036 53),Z4398,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1877 53),Z5207,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2675,Z6262,Z2675,Z2675⟩⟩,⟨⟨(R u78 Z263 78),Z3775,Z7718,(R u78 Z263 78)⟩,⟨(R u57 Z1244 57),Z4614,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2012,Z5385,Z2012,Z2012⟩,⟨(R u117 Z2843 117),Z6542,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z532,(R Z4058 u15 15),(R Z7843 u47 47),Z532⟩,⟨(R u91 Z1422 91),(R Z4928 u15 15),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2209,(R Z5684 u124 124),Z2209,Z2209⟩,⟨(R u121 Z2979 121),Z6831,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4184 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R Z5064 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u78 Z2384 78),Z5947,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3321,(R Z7144 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3616,(R Z7632 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1096,Z4479,Z1096,Z1096⟩,⟨Z1924,Z5259,Z1924,Z1924⟩,⟨(R u53 Z2724 53),Z6382,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z327,Z3805,Z7739,Z327⟩,⟨Z1302,Z4644,Z1302,Z1302⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5416 u124 124),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2901 120),(R Z6600 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4092 u15 15),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1497,(R Z4951 u15 15),Z1497,Z1497⟩,⟨Z2228,Z5723,Z2228,Z2228⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6900 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z905,Z4224,Z905,Z905⟩,⟨Z1750,(R Z5103 u86 86),Z1750,Z1750⟩,⟨(R Z2449 u112 112),(R Z6018 u47 47),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3373,Z7229,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3675,(R Z7651 u64 64),(R u68 Z165 68)⟩,⟨Z1151,Z4509,Z1151,Z1151⟩,⟨Z1954,Z5301,Z1954,Z1954⟩,⟨(R u117 Z2744 117),Z6450,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3861,(R Z7775 u64 64),(R u1 Z396 1)⟩,⟨Z1335,(R Z4698 u124 124),Z1335,Z1335⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5551,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2920 57),Z6658,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4117 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1545 78),(R Z5003 u15 15),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u106 Z2270 106),Z5795,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3175,(R Z6989 u47 47),Z3175,Z3175⟩⟩,⟨⟨(R u91 Z952 91),Z4269,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1803,(R Z5140 u86 86),Z1803,Z1803⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6098 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3420,(R Z7289 u64 64),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3501,(R Z7519 u47 47),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),Z4311,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),(R Z5185 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,Z6194,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z208 65),Z3735,Z7691,(R u65 Z208 65)⟩,⟨Z1180,Z4552,Z1180,Z1180⟩,⟨Z1996,Z5358,Z1996,Z1996⟩,⟨(R u117 Z2787 117),Z6518,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z3903 u86 86),(R Z7827 u47 47),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1388 91),(R (R Z4910 u15 15) u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2181 106),Z5586,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2943 121),(R Z6712 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z750,(R Z4159 u86 86),Z750,Z750⟩,⟨(R u32 Z1611 32),(R Z5045 u15 15),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2346,(R Z5854 u124 124),Z2346,Z2346⟩,⟨Z3243,Z7084,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,(R Z7585 u47 47),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R Z4410 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1888 53),Z5227,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2690,Z6278,Z2690,Z2690⟩⟩,⟨⟨(R (R Z302 u8 8) u15 15),Z3782,Z7723,(R (R Z302 u8 8) u15 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4619,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2021,Z5391,Z2021,Z2021⟩,⟨(R u117 Z2847 117),Z6550,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4066 u15 15),(R (R Z7850 u47 47) u64 64),(R u68 Z574 68)⟩,⟨Z1450,(R (R Z4934 u15 15) u124 124),Z1450,Z1450⟩,⟨(R Z2214 u47 47),Z5696,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2999,Z6839,Z2999,Z2999⟩⟩,⟨⟨Z864,Z4192,Z864,Z864⟩,⟨Z1706,(R Z5071 u86 86),Z1706,Z1706⟩,⟨(R u78 Z2394 78),Z5966,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3331,(R Z7160 u47 47),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,Z7638,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,Z4490,Z1101,Z1101⟩,⟨Z1937,Z5266,Z1937,Z1937⟩,⟨(R u53 Z2729 53),(R Z6398 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z332,Z3823,(R Z7753 u64 64),Z332⟩,⟨Z1311,Z4674,Z1311,Z1311⟩,⟨(R u120 Z2066 120),Z5524,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 Z2905 120),Z6614,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4100 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1501 32),(R Z4971 u15 15),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2234,(R Z5740 u124 124),Z2234,Z2234⟩,⟨(R Z3075 u64 64),Z6948,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z915 u86 86),Z4234,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1765,(R Z5109 u86 86),Z1765,Z1765⟩,⟨(R u48 Z2465 48),Z6034,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3380,Z7248,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3684,(R Z7657 u47 47),(R u68 Z169 68)⟩,⟨Z1155,Z4518,Z1155,Z1155⟩,⟨Z1963,(R Z5310 u124 124),Z1963,Z1963⟩,⟨(R u117 Z2749 117),Z6458,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3866,(R Z7786 u64 64),(R u1 Z404 1)⟩,⟨Z1339,Z4704,Z1339,Z1339⟩,⟨(R u121 Z2126 121),Z5557,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),Z6674,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4122 u86 86),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1557 32),(R (R Z5009 u15 15) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2302,Z5806,Z2302,Z2302⟩,⟨(R Z3182 u64 64),Z6997,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u91 Z961 91),Z4280,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1814,(R Z5147 u86 86),Z1814,Z1814⟩,⟨Z2576,Z6122,Z2576,Z2576⟩,⟨Z3427,(R Z7342 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R Z7530 u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),Z4378,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R Z5192 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2660,Z6214,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z218 65),Z3741,Z7699,(R u65 Z218 65)⟩,⟨(R u32 Z1187 32),Z4598,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2001 u47 47),Z5364,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2819 53),(R Z6530 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z3970,(R Z7832 u64 64),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1392 91),(R (R Z4916 u15 15) u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2185 106),Z5661,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2947 57),(R Z6763 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4167 u86 86),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z5050 u15 15),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u48 Z2351 48),(R Z5861 u124 124),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3259,(R Z7117 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3591,(R Z7604 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z4418,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1905 117),Z5233,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2698 120),Z6354,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z309,Z3787,(R Z7727 u47 47),Z309⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4629,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2026,Z5396,Z2026,Z2026⟩,⟨(R u120 Z2892 120),(R Z6558 u47 47),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4076 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,(R Z4940 u15 15),Z1472,Z1472⟩,⟨Z2219,Z5701,Z2219,Z2219⟩,⟨(R u57 Z3010 57),Z6857,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z875,Z4200,Z875,Z875⟩,⟨(R Z1734 u42 42),(R Z5077 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2441,Z5986,Z2441,Z2441⟩,⟨Z3341,(R Z7167 u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3641,Z7643,(R u4 Z150 4)⟩,⟨Z1134,Z4494,Z1134,Z1134⟩,⟨Z1944,(R Z5282 u124 124),Z1944,Z1944⟩,⟨(R u53 Z2736 53),Z6418,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3837,Z7759,(R u68 Z367 68)⟩,⟨Z1316,(R Z4684 u124 124),Z1316,Z1316⟩,⟨Z2083,Z5531,Z2083,Z2083⟩,⟨(R u120 Z2909 120),Z6630,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4109 u15 15) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1507,(R Z4977 u15 15),Z1507,Z1507⟩,⟨Z2238,Z5745,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6968 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z938 u27 27),Z4246,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1777,(R Z5114 u86 86),Z1777,Z1777⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),Z6062,(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3386,(R Z7264 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3691,(R Z7670 u47 47),(R u68 Z173 68)⟩,⟨Z1161,Z4524,Z1161,Z1161⟩,⟨Z1969,Z5329,Z1969,Z1969⟩,⟨Z2753,Z6474,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R (R Z7795 u47 47) u64 64),(R u65 Z424 65)⟩,⟨(R u91 Z1372 91),Z4708,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2166 106),(R Z5563 u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2930 121),(R Z6686 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4128 u86 86),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u91 Z1591 91),(R Z5023 u15 15),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2318 u47 47),(R Z5814 u124 124),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3203,(R Z7015 u64 64),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z976 4),Z4291,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R Z5163 u86 86),Z1818,Z1818⟩,⟨Z2601,Z6138,Z2601,Z2601⟩,⟨Z3443,(R Z7369 u64 64),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R Z7500 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R Z4302 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),(R Z5170 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2610,(R Z6158 u47 47),Z2610,Z2610⟩⟩,⟨⟨(R u1 Z181 1),Z3719,(R Z7681 u64 64),(R u1 Z181 1)⟩,⟨Z1169,Z4536,Z1169,Z1169⟩,⟨Z1974,(R Z5337 u124 124),Z1974,Z1974⟩,⟨(R u53 Z2762 53),(R Z6492 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,Z3880,(R Z7811 u64 64),Z436⟩,⟨(R u91 Z1377 91),(R Z4728 u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2174 106),Z5575,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2935 121),(R Z6697 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z743,(R Z4146 u86 86),Z743,Z743⟩,⟨(R u91 Z1596 91),(R Z5030 u15 15),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2325,Z5827,Z2325,Z2325⟩,⟨Z3209,(R Z7030 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3538,(R Z7560 u64 64),(R u65 Z27 65)⟩,⟨(R u53 Z1030 53),Z4388,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1865,Z5200,Z1865,Z1865⟩,⟨Z2666,(R Z6232 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R (R Z249 u8 8) u14 14),Z3761,Z7713,(R (R Z249 u8 8) u14 14)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4610 u124 124),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2008,Z5372,Z2008,Z2008⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6537,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4055 u15 15),(R Z7840 u47 47),(R u91 Z525 91)⟩,⟨Z1409,(R Z4923 u15 15),Z1409,Z1409⟩,⟨Z2191,Z5678,Z2191,Z2191⟩,⟨(R u57 Z2955 57),Z6820,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z833,(R (R Z4178 u86 86) u124 124),Z833,Z833⟩,⟨(R u1 Z1672 1),(R Z5059 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z5872 u124 124),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7136 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,(R Z7627 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,Z4471,Z1088,Z1088⟩,⟨(R u117 Z1914 117),(R Z5255 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2721 53),Z6370,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z321,Z3800,Z7735,Z321⟩,⟨Z1288,(R Z4640 u124 124),Z1288,Z1288⟩,⟨(R u48 Z2032 48),Z5410,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u120 Z2898 120),Z6570,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z619,(R Z4086 u15 15),Z619,Z619⟩,⟨Z1487,(R Z4947 u15 15),Z1487,Z1487⟩,⟨Z2224,Z5719,Z2224,Z2224⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6880 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z888,Z4219,Z888,Z888⟩,⟨Z1744,(R (R Z5085 u86 86) u124 124),Z1744,Z1744⟩,⟨Z2446,Z6006,Z2446,Z2446⟩,⟨Z3357,(R Z7214 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3651,Z7648,(R u68 Z162 68)⟩,⟨Z1146,Z4506,Z1146,Z1146⟩,⟨Z1950,Z5290,Z1950,Z1950⟩,⟨(R u117 Z2741 117),Z6442,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z387,Z3858,(R Z7765 u64 64),Z387⟩,⟨Z1328,Z4691,Z1328,Z1328⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5539 u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2917 57),(R Z6650 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4114 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1518,(R (R Z4999 u15 15) u124 124),Z1518,Z1518⟩,⟨(R u48 Z2248 48),Z5791,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u91 Z945 91),Z4260,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1796,(R Z5136 u86 86),Z1796,Z1796⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6086,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3415,(R Z7282 u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3495,Z7504,(R u1 Z13 1)⟩,⟨(R u68 Z999 68),Z4308,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R Z5181 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2633,Z6178,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z202 65),Z3729,(R (R Z7686 u47 47) u64 64),(R u65 Z202 65)⟩,⟨Z1177,Z4546,Z1177,Z1177⟩,⟨Z1981,Z5354,Z1981,Z1981⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6502,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3884,(R Z7822 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1384 91),(R (R Z4905 u15 15) u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2178 106),Z5580,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2939 121),(R (R Z6706 u47 47) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z747,(R Z4156 u86 86),Z747,Z747⟩,⟨(R Z1603 u96 96),(R Z5035 u15 15),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2342,(R Z5835 u124 124),Z2342,Z2342⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7035 u47 47) u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,Z7568,(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),Z4400,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),Z5223,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2680,Z6266,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z269 78),Z3776,Z7719,(R u78 Z269 78)⟩,⟨(R u57 Z1245 57),Z4615,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2013,(R Z5387 u124 124),Z2013,Z2013⟩,⟨(R u117 Z2844 117),Z6545,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4059 u15 15),(R Z7845 u64 64),(R u91 Z535 91)⟩,⟨(R u91 Z1423 91),(R Z4929 u15 15),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2210 u47 47),Z5685,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6833,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4186 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R Z5065 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u106 Z2391 106),Z5954,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3323,Z7147,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3619,Z7633,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1097,Z4480,Z1097,Z1097⟩,⟨Z1931,Z5260,Z1931,Z1931⟩,⟨(R u53 Z2725 53),Z6386,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z328,Z3806,(R Z7740 u64 64),Z328⟩,⟨Z1305,Z4646,Z1305,Z1305⟩,⟨(R u120 Z2059 120),Z5417,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2902 120),Z6602,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4097 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1498,(R Z4967 u15 15),Z1498,Z1498⟩,⟨Z2230,Z5724,Z2230,Z2230⟩,⟨Z3072,(R Z6914 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R Z911 u86 86),Z4230,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u106 Z1752 106),(R Z5104 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2450 u112 112),Z6022,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3375,(R Z7237 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3677,Z7654,(R u68 Z166 68)⟩,⟨Z1152,Z4510,Z1152,Z1152⟩,⟨Z1957,Z5302,Z1957,Z1957⟩,⟨(R u117 Z2745 117),Z6453,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3862,Z7777,(R u1 Z398 1)⟩,⟨Z1336,(R Z4700 u124 124),Z1336,Z1336⟩,⟨(R u121 Z2121 121),Z5553,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),(R Z6662 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4118 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5004 u15 15),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u106 Z2272 106),Z5802,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3179 u64 64),Z6990,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u91 Z954 91),Z4270,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1805,(R Z5142 u86 86),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6100 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,(R (R Z7291 u47 47) u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z7520,(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z4312,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R Z5186 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,Z6202,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3737,Z7692,(R u65 Z212 65)⟩,⟨Z1181,Z4590,Z1181,Z1181⟩,⟨(R Z1998 u47 47),(R Z5360 u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2806,(R Z6521 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z478 78),Z3938,(R Z7829 u64 64),(R u78 Z478 78)⟩,⟨(R u91 Z1389 91),(R (R Z4912 u15 15) u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2182 106),Z5654,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2944 121),(R Z6730 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z751,(R Z4160 u86 86),Z751,Z751⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5046 u15 15),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2347,Z5855,Z2347,Z2347⟩,⟨Z3245,(R Z7094 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z35,Z3570,(R Z7587 u64 64),Z35⟩,⟨(R u117 Z1064 117),(R Z4412 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1891 53),Z5229,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2692 u56 56),Z6286,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R (R Z303 u8 8) u15 15),Z3783,(R Z7724 u47 47),(R (R Z303 u8 8) u15 15)⟩,⟨(R u121 Z1268 121),Z4620,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2023,Z5392,Z2023,Z2023⟩,⟨(R u117 Z2848 117),Z6553,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4067 u15 15),(R Z7851 u64 64),(R u68 Z580 68)⟩,⟨Z1469,(R Z4935 u15 15),Z1469,Z1469⟩,⟨(R Z2215 u47 47),Z5697,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3000 57),Z6844,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z869,Z4197,Z869,Z869⟩,⟨Z1712,(R Z5072 u86 86),Z1712,Z1712⟩,⟨Z2438,Z5974,Z2438,Z2438⟩,⟨Z3335,(R Z7162 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,Z7639,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,Z4491,Z1102,Z1102⟩,⟨Z1939,Z5277,Z1939,Z1939⟩,⟨(R u53 Z2731 53),Z6402,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z333,Z3830,Z7755,Z333⟩,⟨Z1313,Z4676,Z1313,Z1313⟩,⟨(R u120 Z2068 120),Z5527,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2906 120),(R Z6618 u47 47),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4101 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1502 32),(R Z4973 u15 15),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2235,Z5741,Z2235,Z2235⟩,⟨(R Z3077 u64 64),(R Z6956 u47 47),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z916 u86 86),Z4236,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1770,(R Z5110 u86 86),Z1770,Z1770⟩,⟨(R u48 (R u16 Z2467 16) 48),Z6050,(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩,⟨Z3382,Z7253,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3686,(R Z7659 u64 64),(R u68 Z170 68)⟩,⟨Z1157,Z4519,Z1157,Z1157⟩,⟨Z1965,(R Z5311 u124 124),Z1965,Z1965⟩,⟨(R u117 Z2750 117),Z6462,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3868,(R Z7790 u64 64),(R u1 Z405 1)⟩,⟨Z1340,Z4705,Z1340,Z1340⟩,⟨(R u121 Z2128 121),Z5558,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),(R Z6678 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4124 u86 86),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1562 32),(R Z5010 u15 15),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2304,(R Z5808 u124 124),Z2304,Z2304⟩,⟨Z3183,(R Z7000 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z966,Z4282,Z966,Z966⟩,⟨Z1815,(R Z5157 u86 86),Z1815,Z1815⟩,⟨Z2581,Z6126,Z2581,Z2581⟩,⟨Z3428,Z7349,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7538 u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),Z4380,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z5194,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2661,Z6218,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z219 65),Z3756,Z7700,(R u65 Z219 65)⟩,⟨(R u32 Z1193 32),Z4599,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2003 u47 47),Z5365,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2820 53),(R Z6532 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z493,(R (R Z4050 u15 15) u86 86),(R Z7834 u47 47),Z493⟩,⟨(R u91 Z1393 91),(R (R (R Z4918 u15 15) u86 86) u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2186 106),Z5662,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2948 57),Z6797,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z755 u80 80),(R Z4168 u86 86),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R Z5054 u15 15) u124 124),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2356,Z5862,Z2356,Z2356⟩,⟨Z3260,Z7126,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3593,(R Z7617 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1070 u86 86),Z4419,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1907 117),Z5234,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2699 120),Z6358,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z310,Z3789,(R Z7729 u64 64),Z310⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4630,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2027,(R Z5405 u124 124),Z2027,Z2027⟩,⟨(R u120 Z2893 120),Z6561,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4077 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,(R Z4941 u15 15),Z1473,Z1473⟩,⟨Z2220,(R Z5705 u124 124),Z2220,Z2220⟩,⟨(R u57 Z3011 57),Z6859,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z879,Z4206,Z879,Z879⟩,⟨Z1735,(R Z5079 u86 86),Z1735,Z1735⟩,⟨Z2442,Z5989,Z2442,Z2442⟩,⟨Z3351,(R Z7169 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3642,Z7644,(R u4 Z157 4)⟩,⟨Z1135,Z4496,Z1135,Z1135⟩,⟨Z1945,Z5283,Z1945,Z1945⟩,⟨(R u117 Z2737 117),Z6422,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3839,(R Z7760 u47 47),(R u68 Z372 68)⟩,⟨Z1317,Z4686,Z1317,Z1317⟩,⟨(R u57 Z2095 57),Z5533,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2910 120),Z6634,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z637,(R (R Z4110 u15 15) u124 124),Z637,Z637⟩,⟨Z1509,(R Z4978 u15 15),Z1509,Z1509⟩,⟨Z2239,(R Z5750 u124 124),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z940,Z4248,Z940,Z940⟩,⟨Z1782,(R Z5129 u86 86),Z1782,Z1782⟩,⟨Z2507,Z6070,Z2507,Z2507⟩,⟨Z3388,(R Z7271 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3692,(R Z7672 u64 64),(R u68 Z174 68)⟩,⟨Z1163,Z4530,Z1163,Z1163⟩,⟨Z1970,Z5331,Z1970,Z1970⟩,⟨(R u53 Z2758 53),Z6478,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3876,(R Z7796 u64 64),(R u65 Z427 65)⟩,⟨(R u91 Z1373 91),(R Z4722 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2167 106),Z5564,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2931 121),(R Z6688 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4134 u86 86),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u91 Z1592 91),(R Z5024 u15 15),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2319 u47 47),(R Z5815 u124 124),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3205,(R Z7021 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u4 Z978 4),Z4293,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R Z5164 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2602,Z6142,Z2602,Z2602⟩,⟨Z3445,(R Z7387 u64 64),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z7501,(R u1 Z9 1)⟩,⟨(R u4 Z987 4),(R Z4303 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R Z5171 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,Z6162,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z186 1),Z3721,(R Z7682 u47 47),(R u1 Z186 1)⟩,⟨Z1174,(R Z4542 u124 124),Z1174,Z1174⟩,⟨Z1975,Z5338,Z1975,Z1975⟩,⟨(R u53 Z2763 53),Z6493,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,Z3881,(R Z7814 u64 64),Z440⟩,⟨(R u91 Z1378 91),Z4730,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2175 106),Z5576,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2936 121),(R Z6698 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z744,(R Z4148 u86 86),Z744,Z744⟩,⟨(R u91 Z1597 91),(R Z5031 u15 15),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2330,(R Z5829 u124 124),Z2330,Z2330⟩,⟨Z3211,(R Z7031 u47 47),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,(R Z7561 u47 47),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),Z4390,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,(R Z5205 u124 124),Z1871,Z1871⟩,⟨Z2668,Z6253,Z2668,Z2668⟩⟩,⟨⟨(R (R Z250 u8 8) u14 14),Z3762,(R Z7715 u47 47),(R (R Z250 u8 8) u14 14)⟩,⟨Z1235,(R Z4611 u124 124),Z1235,Z1235⟩,⟨Z2010,Z5382,Z2010,Z2010⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6538,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4056 u15 15),(R (R Z7841 u47 47) u64 64),(R u91 Z529 91)⟩,⟨(R u32 Z1412 32),(R Z4925 u15 15),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2198,Z5679,Z2198,Z2198⟩,⟨(R u121 Z2977 121),Z6821,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4180 u86 86) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1674 1),(R Z5061 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2382,Z5914,Z2382,Z2382⟩,⟨Z3317,Z7139,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7629 u64 64),Z88⟩,⟨Z1090,Z4472,Z1090,Z1090⟩,⟨(R u117 Z1917 117),Z5256,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2722 53),Z6374,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z322,Z3801,Z7736,Z322⟩,⟨Z1299,Z4642,Z1299,Z1299⟩,⟨(R u48 Z2035 48),Z5411,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u120 Z2899 120),Z6586,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4088 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1495,(R (R Z4949 u15 15) u124 124),Z1495,Z1495⟩,⟨Z2225,Z5720,Z2225,Z2225⟩,⟨(R u121 Z3039 121),(R (R Z6882 u47 47) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z894,Z4220,Z894,Z894⟩,⟨(R u106 Z1746 106),(R Z5086 u86 86),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2447,Z6010,Z2447,Z2447⟩,⟨Z3359,(R Z7226 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3671,(R Z7649 u47 47),(R u68 Z163 68)⟩,⟨Z1148,Z4507,Z1148,Z1148⟩,⟨Z1951,Z5291,Z1951,Z1951⟩,⟨(R u117 Z2742 117),(R Z6446 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3859,(R (R Z7767 u47 47) u64 64),(R u1 Z389 1)⟩,⟨Z1329,Z4692,Z1329,Z1329⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5540,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2918 57),(R Z6652 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4115 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1532 78),(R Z5000 u15 15),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u48 Z2259 48),(R Z5793 u124 124),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6984,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u91 Z948 91),Z4266,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1797,(R Z5137 u86 86),Z1797,Z1797⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6090 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3417,(R Z7286 u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,(R Z7511 u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z4309,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),(R Z5182 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2634,Z6186,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z206 65),Z3732,(R Z7687 u64 64),(R u65 Z206 65)⟩,⟨Z1178,Z4548,Z1178,Z1178⟩,⟨Z1984,Z5355,Z1984,Z1984⟩,⟨(R u117 Z2784 117),Z6510,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u42 42),Z3885,(R Z7824 u47 47),(R (R (R Z466 u12 12) u14 14) u42 42)⟩,⟨(R u91 Z1386 91),(R (R Z4907 u15 15) u86 86),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2179 106),(R Z5584 u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2940 121),(R (R Z6708 u47 47) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z748,(R Z4157 u86 86),Z748,Z748⟩,⟨(R u32 Z1608 32),(R Z5042 u15 15),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2344,(R Z5836 u124 124),Z2344,Z2344⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7036 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R Z7577 u64 64),(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),Z4402,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1881 53),Z5224,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2681,Z6270,Z2681,Z2681⟩⟩,⟨⟨(R Z277 u86 86),Z3778,(R Z7720 u47 47),(R Z277 u86 86)⟩,⟨(R u57 Z1253 57),Z4616,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2014,Z5388,Z2014,Z2014⟩,⟨(R u117 Z2845 117),Z6546,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4060 u15 15),(R (R Z7847 u47 47) u64 64),(R u91 Z538 91)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z4931 u15 15),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2212 u47 47),Z5686,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2981 121),Z6837,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4188 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R Z5067 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z5958,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3325,Z7148,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3620,Z7634,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,Z4482,Z1098,Z1098⟩,⟨Z1933,Z5262,Z1933,Z1933⟩,⟨(R u53 Z2726 53),(R Z6390 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z329,Z3808,(R Z7747 u64 64),Z329⟩,⟨Z1309,Z4648,Z1309,Z1309⟩,⟨Z2060,Z5521,Z2060,Z2060⟩,⟨(R u120 Z2903 120),Z6606,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4098 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1499,(R Z4968 u15 15),Z1499,Z1499⟩,⟨Z2232,(R Z5729 u124 124),Z2232,Z2232⟩,⟨(R Z3073 u64 64),(R Z6916 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z913 u86 86),Z4232,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u106 Z1755 106),(R Z5106 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2451 u112 112),(R Z6026 u64 64),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3376,Z7244,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3682,Z7655,(R u68 Z167 68)⟩,⟨Z1153,Z4511,Z1153,Z1153⟩,⟨Z1959,Z5305,Z1959,Z1959⟩,⟨(R u117 Z2747 117),Z6454,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3863,(R Z7781 u64 64),(R u1 Z401 1)⟩,⟨Z1337,Z4701,Z1337,Z1337⟩,⟨(R u121 Z2123 121),Z5554,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),Z6666,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4119 u15 15),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1553,(R Z5006 u15 15),Z1553,Z1553⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5804 u124 124),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3180 u64 64),(R Z6991 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z956,Z4272,Z956,Z956⟩,⟨Z1808,(R (R Z5145 u86 86) u124 124),Z1808,Z1808⟩,⟨Z2560,Z6114,Z2560,Z2560⟩,⟨Z3424,(R Z7292 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z7522,(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z4374,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R (R Z5190 u86 86) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2658,Z6206,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z213 65),Z3738,(R Z7694 u47 47),(R u65 Z213 65)⟩,⟨Z1182,Z4591,Z1182,Z1182⟩,⟨(R Z1999 u47 47),Z5361,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u53 Z2817 53),(R Z6522 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3939,(R Z7830 u47 47),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1390 91),(R (R Z4913 u15 15) u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2183 106),Z5657,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2945 121),Z6734,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4165 u86 86),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R Z5048 u15 15) u124 124),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2348,Z5856,Z2348,Z2348⟩,⟨Z3247,Z7108,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3586,Z7588,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),Z4414,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1900 117),Z5230,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2693 120),(R Z6290 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z304 u8 8),Z3784,Z7725,(R Z304 u8 8)⟩,⟨(R u121 Z1270 121),Z4626,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2024,(R Z5394 u124 124),Z2024,Z2024⟩,⟨(R u120 Z2890 120),Z6554,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4068 u15 15),(R (R Z7852 u47 47) u64 64),(R u68 Z581 68)⟩,⟨Z1470,(R Z4936 u15 15),Z1470,Z1470⟩,⟨Z2216,(R Z5699 u124 124),Z2216,Z2216⟩,⟨(R u57 Z3001 57),(R Z6847 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z871,Z4198,Z871,Z871⟩,⟨Z1718,(R Z5074 u86 86),Z1718,Z1718⟩,⟨Z2439,Z5978,Z2439,Z2439⟩,⟨Z3337,(R Z7164 u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,(R Z7640 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z4492,Z1129,Z1129⟩,⟨Z1941,Z5279,Z1941,Z1941⟩,⟨(R u53 Z2732 53),Z6409,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3833,(R Z7756 u47 47),(R u68 Z361 68)⟩,⟨Z1314,(R Z4682 u124 124),Z1314,Z1314⟩,⟨(R u120 Z2072 120),(R Z5529 u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2907 120),Z6622,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4102 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1504 32),(R Z4974 u15 15),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2236,Z5742,Z2236,Z2236⟩,⟨(R Z3078 u64 64),(R Z6958 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z917,(R Z4242 u124 124),Z917,Z917⟩,⟨Z1771,(R (R Z5112 u86 86) u124 124),Z1771,Z1771⟩,⟨(R u48 (R u16 Z2469 16) 48),Z6058,(R u48 (R u16 Z2469 16) 48),(R u48 (R u16 Z2469 16) 48)⟩,⟨Z3384,(R Z7256 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3689,Z7663,(R u68 Z171 68)⟩,⟨Z1158,Z4520,Z1158,Z1158⟩,⟨Z1966,Z5312,Z1966,Z1966⟩,⟨(R u117 Z2751 117),Z6466,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3873,(R Z7791 u47 47),(R u65 Z415 65)⟩,⟨(R u91 Z1368 91),Z4706,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2163 106),Z5560,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2928 57),Z6682,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4125 u86 86),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1568,(R Z5011 u15 15),Z1568,Z1568⟩,⟨Z2313,Z5809,Z2313,Z2313⟩,⟨Z3197,(R Z7008 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z970,Z4284,Z970,Z970⟩,⟨Z1816,(R Z5159 u86 86),Z1816,Z1816⟩,⟨Z2582,Z6129,Z2582,Z2582⟩,⟨Z3430,Z7358,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,Z7540,(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z4385,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),Z5196,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2662,(R Z6222 u47 47),Z2662,Z2662⟩⟩,⟨⟨Z225,Z3758,Z7701,Z225⟩,⟨(R (R Z1205 u8 8) u56 56),Z4600,(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨Z2004,Z5368,Z2004,Z2004⟩,⟨(R u53 Z2821 53),Z6533,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R (R Z514 u12 12) u15 15) u27 27),(R (R Z4051 u15 15) u86 86),(R Z7836 u64 64),(R (R (R Z514 u12 12) u15 15) u27 27)⟩,⟨Z1394,(R (R Z4919 u15 15) u86 86),Z1394,Z1394⟩,⟨(R u106 Z2187 106),Z5672,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2950 57),Z6800,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4169 u86 86),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5055 u15 15) u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u48 Z2362 48),(R Z5866 u124 124),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3261,(R Z7127 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3594,(R Z7620 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1081,Z4420,Z1081,Z1081⟩,⟨(R u117 Z1909 117),Z5247,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2704 120),Z6361,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z315,Z3793,(R (R Z7731 u47 47) u64 64),Z315⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4632,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2028,Z5406,Z2028,Z2028⟩,⟨(R u120 Z2894 120),Z6562,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4078 u15 15),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1475,(R Z4943 u15 15),Z1475,Z1475⟩,⟨Z2221,(R Z5706 u124 124),Z2221,Z2221⟩,⟨(R u57 Z3013 57),(R Z6862 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z882,Z4210,Z882,Z882⟩,⟨(R Z1736 u42 42),(R Z5080 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2443,Z5990,Z2443,Z2443⟩,⟨Z3352,(R (R Z7171 u47 47) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),Z3644,Z7645,(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨Z1137,(R Z4502 u124 124),Z1137,Z1137⟩,⟨Z1946,Z5284,Z1946,Z1946⟩,⟨(R u117 Z2738 117),Z6426,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3840,(R Z7762 u64 64),(R u68 Z373 68)⟩,⟨Z1319,Z4688,Z1319,Z1319⟩,⟨(R u57 Z2100 57),Z5534,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u120 Z2911 120),Z6638,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z639,(R (R Z4111 u15 15) u124 124),Z639,Z639⟩,⟨(R u32 Z1511 32),(R Z4991 u15 15),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2240,(R Z5751 u124 124),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6972,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z941 u27 27),Z4250,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1787,(R Z5130 u86 86),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6074,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3390,(R Z7275 u47 47),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z175,Z3706,(R Z7675 u47 47),Z175⟩,⟨Z1164,Z4532,Z1164,Z1164⟩,⟨Z1971,Z5332,Z1971,Z1971⟩,⟨(R u53 Z2759 53),Z6486,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3877,Z7799,(R u65 Z428 65)⟩,⟨(R u91 Z1374 91),(R Z4724 u124 124),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2169 106),Z5565,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2932 121),(R Z6690 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4136 u86 86),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1593,(R (R Z5026 u15 15) u124 124),Z1593,Z1593⟩,⟨Z2320,Z5816,Z2320,Z2320⟩,⟨Z3206,(R Z7024 u47 47),Z3206,Z3206⟩⟩,⟨⟨(R u4 Z980 4),Z4294,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R Z5166 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2607,Z6146,Z2607,Z2607⟩,⟨Z3446,(R Z7391 u64 64),Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43281 ok43281)
