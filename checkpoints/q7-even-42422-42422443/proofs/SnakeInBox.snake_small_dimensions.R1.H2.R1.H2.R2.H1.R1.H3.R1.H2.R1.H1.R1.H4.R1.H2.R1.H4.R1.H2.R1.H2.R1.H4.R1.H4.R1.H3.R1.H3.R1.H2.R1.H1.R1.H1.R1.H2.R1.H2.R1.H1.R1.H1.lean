import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29929 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359055) (lf 90119) (lf 90119)) (node (lf 1035923583015338118) (lf 837764093925867564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 1153011674090078222) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 1153025969352065062) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033271307) (lf 3473785) (lf 5033271307) (lf 5033271307)) (node (lf 8707709974640019669132) (lf 12482887738) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 91265639432212) (lf 14027432137) (lf 14027432137)) (node (lf 1728691) (lf 122058407870524) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 981880385338818606) (lf 12013723795) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 139654889193596) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610245066907) (lf 855766398747000854) (lf 122610245066907) (lf 122610245066907)) (lf 68727329235005)) (node (node (lf 34636831121423) (lf 17046757502) (lf 34636831121423) (lf 34636831121423)) (node (lf 1135011022429913260) (lf 6789194529629104635916) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 131407277777095) (lf 6936804522011184791584) (lf 131407277777095) (lf 131407277777095)) (lf 3326229))) (node (node (node (lf 1335435) (lf 3211609) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 810743594062610478) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 8560117990604973473806) (lf 14698504331) (lf 14698504331)) (node (lf 17114718439) (lf 1153029268558086192) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 8412679170193105797178) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 122058541875220) (lf 14430134467) (lf 14430134467)) (node (lf 2007221) (lf 122058542121022) (lf 2007221) (lf 2007221))) (node (node (lf 963853893275631750) (lf 1116991671687872519) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104703966975552176150) (lf 138003608682518) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 140202833862871) (lf 140747555405846) (lf 140202833862871) (lf 140202833862871)) (lf 14093884496544902529086)) (node (node (lf 1297089471455625232) (lf 1008923973335646294) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139650796044462) (lf 1153030365653811212) (lf 139650796044462) (lf 139650796044462)) (node (lf 13282128667113555558440) (lf 999903581618815008) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309861))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 98961281433652) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 8560181040999756775438) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248886961) (lf 8560136028093227171896) (lf 17248886961) (lf 17248886961))) (node (node (lf 783705509597364358) (lf 112159246352414) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1450033) (lf 15301640270) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788950) (lf 6936696430122569564182) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783959) (lf 1153049061244076102) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393367) (lf 963872580610506759) (lf 12416393367) (lf 12416393367)) (node (lf 136351858360472) (lf 16846143580) (lf 136351858360472) (lf 136351858360472)) (node (lf 1585320401054597152) (lf 6936804518712649908250) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 141304224751841)) (node (node (lf 55528894341157) (lf 1135043454599921784) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512800755716) (lf 5903633721598635327502) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 893027) (lf 1153012775078117412) (lf 893027) (lf 893027)) (lf 3391797))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 963872580610506806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551566) (lf 855766396733407252) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 811091) (lf 999913478834225208) (lf 811091) (lf 811091))) (node (node (lf 10805715087) (lf 11543830572) (lf 10805715087) (lf 10805715087)) (node (lf 3959840803) (lf 138553095848026) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348809) (lf 7674638250666331865110) (lf 53332287348809) (lf 53332287348809)) (lf 9445854497302812360888)) (node (node (lf 981886983751221386) (lf 14630838362) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 6789077436038792790028) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139018789) (lf 122056126169114) (lf 57731139018789) (lf 57731139018789)) (lf 3227913)) (node (node (lf 8412526040113757855876) (lf 15435874334) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 963880284776317062) (lf 693632413846421518) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958059) (lf 999913477492047908) (lf 1958059) (lf 1958059)) (lf 3195197)))) (node (node (node (node (lf 155659) (lf 3490127) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 11543363628) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 747675609374965774) (lf 15638012101) (lf 15638012101)) (node (lf 16980484269) (lf 122056931475494) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 125356808634426) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206729) (lf 96763197653012) (lf 15101206729) (lf 15101206729)) (node (lf 8121131061) (lf 140752388063292) (lf 8121131061) (lf 8121131061))) (node (node (lf 1243006692703223812) (lf 1116988374160179246) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 103916265447589) (lf 1135026961187029070) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126021967331868826) (lf 7674728322658879438870) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 14020088513050675216444)) (node (node (lf 34636696838159) (lf 1035940073541779532) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705591) (lf 6936804511016068513804) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805189808295) (lf 828750298272432160) (lf 135805189808295) (lf 135805189808295)) (lf 3277083))) (node (node (node (lf 1597603) (lf 3342681) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 102266258800686) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140421) (lf 846754801445732366) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040927441) (lf 122057602564144) (lf 16040927441) (lf 16040927441))) (node (node (lf 112711552835723) (lf 1105925) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221903) (lf 13690847308) (lf 131403519221903) (lf 131403519221903)) (node (lf 16376283332) (lf 14898888724) (lf 16376283332) (lf 16376283332)) (node (lf 8121147479) (lf 140750642446404) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 9060335670) (lf 1253401) (lf 1253401)) (node (lf 66524279136309) (lf 122056931762214) (lf 66524279136309) (lf 66524279136309)) (node (lf 1144037465621479638) (lf 140752387751958) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 140203773386943)) (node (node (lf 2617548835) (lf 1135024762902249558) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 122055186677772) (lf 4765294659) (lf 4765294659)) (node (lf 15638257893) (lf 891800693324169248) (lf 15638257893) (lf 15638257893)) (lf 3375405))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 12080234548) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 1153035863346249742) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153052362330144944) (lf 855785090176237624) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1187857) (lf 123154362794014) (lf 1187857) (lf 1187857)) (node (lf 97318524526737) (lf 17046683726) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609976631447) (lf 720658409657204758) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528305946681) (lf 122059750080592) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 50029859659787) (lf 1135009369739460666) (lf 50029859659787) (lf 50029859659787)) (node (lf 94905178124558541550665754) (lf 5534662810227242549260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345375905) (lf 828746999737548826) (lf 141302345375905) (lf 141302345375905)) (lf 3162371)) (node (node (lf 99517145063587) (lf 12080021534) (lf 99517145063587) (lf 99517145063587)) (node (lf 13758963909) (lf 7010438366023221690382) (lf 13758963909) (lf 13758963909)) (node (lf 909411) (lf 1153018272636338212) (lf 909411) (lf 909411)) (lf 3408183))) (node (node (node (lf 1646727) (lf 3285391) (lf 1646727) (lf 1646727)) (node (lf 103915460059277) (lf 639030) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523155985) (lf 122056125661204) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023669) (lf 140749837107256) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 963864887317676076) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 136354475212896) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438467608) (lf 7010591492808599076886) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1153058410180968632)) (node (node (lf 12684894349) (lf 15301927012) (lf 12684894349) (lf 12684894349)) (node (lf 33539064504365) (lf 999881590043754508) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132933) (lf 1153049058291286042) (lf 130307766132933) (lf 130307766132933)) (lf 3178765)) (node (node (lf 30239724199971) (lf 981896874993221662) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035945575395639430) (lf 6936696425724523053070) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1663147) (lf 1153049058962374692) (lf 1663147) (lf 1663147)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 125355869110316) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 1153018271159943182) (lf 6107537483) (lf 6107537483)) (node (lf 7449927759) (lf 6936804530807277813808) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 3473789) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 139650460008506) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 101160975794196) (lf 6107619411) (lf 6107619411)) (node (lf 16980582645) (lf 936853182003937342) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 12080021511) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319140) (lf 675618016075104270) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332555817037) (lf 891795195766030358) (lf 53332555817037) (lf 53332555817037)) (lf 9445872513900345131196)) (node (node (lf 1318945) (lf 119855827861582) (lf 1318945) (lf 1318945)) (node (lf 34638307647519) (lf 828739303424589836) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076870067985174806694) (lf 1153022670414479392) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522847))) (node (node (node (lf 303109) (lf 3473755) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 119858445107246) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 855762000432054286) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040730801) (lf 140752387964976) (lf 16040730801) (lf 16040730801))) (node (node (lf 1171471) (lf 94567060045854) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 125358016593996) (lf 131403384938639) (lf 131403384938639)) (node (lf 16376283332) (lf 5903651740395191353366) (lf 16376283332) (lf 16376283332)) (node (lf 8523800631) (lf 8560226107782356140102) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893719) (lf 125353386082358) (lf 5972893719) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 122058139525176) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843297) (lf 7010483408616565243930) (lf 1843297) (lf 1843297)) (lf 9445881521099197104318)) (node (node (lf 12013838499) (lf 1035947770123173978) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 720654007852498958) (lf 14161584323) (lf 14161584323)) (node (lf 15638257833) (lf 999913477223612448) (lf 15638257833) (lf 15638257833)) (lf 3457327))) (node (node (node (lf 335879) (lf 3408231) (lf 335879) (lf 335879)) (node (lf 26941055131661) (lf 125356405981236) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 122055320895502) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153051262549885104) (lf 1153025970560024632) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 5435957263) (lf 138546786844679) (lf 5435957263) (lf 5435957263)) (node (lf 11879686313) (lf 126458199326806) (lf 11879686313) (lf 11879686313)) (node (lf 135804653068439) (lf 1153009475603660822) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466033208) (lf 14898921560) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10404368998033136959498) (lf 638981) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105016045559987) (lf 7010402336126691033100) (lf 105016045559987) (lf 105016045559987)) (node (lf 140752589553824) (lf 1153022670011826202) (lf 140752589553824) (lf 140752589553824)) (lf 3293443)) (node (node (lf 99517413531813) (lf 981886979388424222) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 675618015605342222) (lf 1630279) (lf 1630279)) (node (lf 811083) (lf 1153022670682914852) (lf 811083) (lf 811083)) (lf 3277113))) (node (node (node (lf 1384601) (lf 3424627) (lf 1384601) (lf 1384601)) (node (lf 130304812916909) (lf 15301640246) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750395921) (lf 891800691847462932) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007219) (lf 1044957171689521208) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 1035922481355735084) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 136354743648356) (lf 1482805) (lf 1482805)) (node (lf 51133398278171) (lf 8560117995003019984918) (lf 51133398278171) (lf 51133398278171)) (lf 1007675)) (node (node (lf 103364831690892) (lf 16643981319) (lf 103364831690892) (lf 103364831690892)) (node (lf 1423171021246464044) (lf 6789122472035066576908) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9003056068993060733092) (lf 8560027928508030550048) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326221)) (node (node (lf 88859811084653856798556166) (lf 1135026961187029022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 720654011610693646) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 7010591501604692099110) (lf 7315693613) (lf 7315693613)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 139649520484396) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 7674674275065304383502) (lf 13758980291) (lf 13758980291)) (node (lf 7449731119) (lf 7010609521500759752752) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 1116994970222968890) (lf 97318524510375) (lf 97318524510375)) (node (lf 1794259) (lf 855787287454646292) (lf 1794259) (lf 1794259)) (node (lf 2072821) (lf 104459779375166) (lf 2072821) (lf 2072821))) (node (node (lf 84022336846697872777953286) (lf 963869285364187188) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 140752723230734) (lf 31339772698647) (lf 31339772698647)) (node (lf 1567305453124927564) (lf 999913476552523798) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 1720444884832141422)) (node (node (lf 10625756950164884619280) (lf 136348502523982) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551866543) (lf 1153024868095590412) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500755017) (lf 1153024869437767712) (lf 66527500755017) (lf 66527500755017)) (lf 3277089))) (node (node (node (lf 1613957) (lf 3277149) (lf 1613957) (lf 1613957)) (node (lf 3154468875) (lf 138550143057966) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947084) (lf 7674728318260832927758) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248919761) (lf 7674692312553558081592) (lf 17248919761) (lf 17248919761))) (node (node (lf 43433863667727) (lf 102263641554974) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781442908838841073806) (lf 139651667968076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 7674539171474529533974) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 140750776631366) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825475609) (lf 12482723847) (lf 3825475609) (lf 3825475609)) (node (lf 101716906541208) (lf 140754334302278) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287299617) (lf 6789140494130157486106) (lf 53332287299617) (lf 53332287299617)) (lf 17249067257)) (node (node (lf 8338730055520019054755) (lf 1117018060974129252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 78071499751438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712016073) (lf 140748226494496) (lf 16712016073) (lf 16712016073)) (lf 3260721))) (node (node (node (lf 335889) (lf 3228009) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 139650057355316) (lf 33538393350157) (lf 33538393350157)) (node (lf 43435743043599) (lf 1153049057485979662) (lf 43435743043599) (lf 43435743043599)) (node (lf 958515) (lf 891813887463702584) (lf 958515) (lf 958515))) (node (node (lf 3288604689) (lf 810742499986800684) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 123159932829786) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 7674593214670058078230) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283577) (lf 17181687900) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111115) (lf 14362001415) (lf 14698111115) (lf 14698111115)) (node (lf 105015911276699) (lf 999877191997177868) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892579) (lf 891797394520850458) (lf 1892579) (lf 1892579)) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 14362001438) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 5903651735997144842254) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 1153024869706203172) (lf 1958125) (lf 1958125)) (lf 3440955))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 138546787237942) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502292496) (lf 792723697592205332) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056403) (lf 1153029269363392572) (lf 2056403) (lf 2056403))) (node (node (lf 5570207763) (lf 11678048302) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 138553901154406) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388745191309338) (lf 846759199492243478) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2056379)) (node (node (lf 18144022454287) (lf 16912539772) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980091067) (lf 7010501415318493364236) (lf 16980091067) (lf 16980091067)) (node (lf 57731273252903) (lf 6789194540624220913696) (lf 57731273252903) (lf 57731273252903)) (lf 3195157)) (node (node (lf 783718705347707014) (lf 98967589650476) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 1153009475066789902) (lf 7047028805) (lf 7047028805)) (node (lf 1941733) (lf 846767995585265702) (lf 1941733) (lf 1941733)) (lf 3342663))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 8043618180232095678508) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 6789149494732342476814) (lf 14027399367) (lf 14027399367)) (node (lf 15906676941) (lf 1153030367398641702) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812062219) (lf 3539321) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488437388) (lf 117660227125306) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206733) (lf 122056931065876) (lf 15101206733) (lf 15101206733)) (node (lf 9224480056518695862450) (lf 140750105542716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 1008901983103090734) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 9298140910026889052236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610245001371) (lf 999903580947726358) (lf 122610245001371) (lf 122610245001371)) (lf 68726792364093)) (node (node (lf 17044242358287) (lf 112159246368844) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 7010555458514021908492) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 7010591498306157215776) (lf 131407277777063) (lf 131407277777063)) (lf 3162391))) (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 98967723868206) (lf 12416524453) (lf 12416524453)) (node (lf 981896882577490058) (lf 1153022669206519822) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040911023) (lf 1153030368069730352) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121270329483268) (lf 3539327) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131403519221927) (lf 8265123232001670463546) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 140750239547412) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 140750239793214) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 442375) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730988573316399126) (lf 138003608715290) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 140202699612375) (lf 122055857766422) (lf 140202699612375) (lf 140202699612375)) (lf 141304358953183)) (node (node (lf 15100813465) (lf 1026938371845161046) (lf 15100813465) (lf 15100813465)) (node (lf 17047216302) (lf 999913475881435148) (lf 17047216302) (lf 17047216302)) (node (lf 108807751456828358694338600) (lf 8560145022098342395936) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162407))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 1135006070465806388) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323589) (lf 1153030365788028942) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638077617) (lf 1153024871048380472) (lf 15638077617) (lf 15638077617))) (node (node (lf 79174434898054) (lf 9060335646) (lf 79174434898054) (lf 79174434898054)) (node (lf 11215841098488869093392) (lf 15435874382) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511405016791359471638) (lf 7010483406417541988374) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 122059750047824) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458905) (lf 963872583899070522) (lf 12416458905) (lf 12416458905)) (node (lf 1116994424494424216) (lf 17181687907) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 141302345490641) (lf 7010591495007622332442) (lf 141302345490641) (lf 141302345490641)) (lf 17249050849)) (node (node (lf 88253503491431971867082756) (lf 1144052852877934716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758931139) (lf 6124994650483552600078) (lf 13758931139) (lf 13758931139)) (node (lf 1007725) (lf 6789194542823244169252) (lf 1007725) (lf 1007725)) (lf 3424565))) (node (node (node (lf 1187975) (lf 3457387) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 981886979388424246) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920480632667160590) (lf 122055857192980) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 811059) (lf 1153035866164822072) (lf 811059) (lf 811059))) (node (node (lf 11879456911) (lf 918828887084204039) (lf 11879456911) (lf 11879456911)) (node (lf 3959840787) (lf 139652607492186) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769431) (lf 999895884366217238) (lf 66526963769431) (lf 66526963769431)) (lf 1153058410315284664)) (node (node (lf 10805797005) (lf 15033171975) (lf 10805797005) (lf 10805797005)) (node (lf 9224218816401005428890) (lf 7305586270103599759372) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280644) (lf 122056126201882) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260681)) (node (node (lf 1368103) (lf 16643981342) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 999883789201260558) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859787) (lf 1153035864822644772) (lf 1859787) (lf 1859787)) (lf 3309885)))) (node (node (node (node (lf 548875) (lf 3539279) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 117659287601196) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 747675609643401230) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 122056931508262) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 126456320278586) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206673) (lf 140749299908628) (lf 15101206673) (lf 15101206673)) (node (lf 8389566565) (lf 1153049060572987452) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182836929063844724740) (lf 1135002772669693998) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846777897163571364) (lf 1144039658134208590) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1126021967331803290) (lf 999906879482658838) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 14020088513050138345532)) (node (node (lf 10551816850933027127310) (lf 1117004866834595916) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 34638576082975) (lf 7010591487311040937996) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870068535266394310) (lf 828750298540867616) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359007))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 112161863598126) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 999902480899211278) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927409) (lf 140749300236336) (lf 16040927409) (lf 16040927409))) (node (node (lf 11611021453) (lf 9060335621) (lf 11611021453) (lf 11611021453)) (node (lf 96218744414351) (lf 117661435084876) (lf 96218744414351) (lf 96218744414351)) (node (lf 1720516) (lf 14898921492) (lf 1720516) (lf 1720516)) (node (lf 8121147447) (lf 140752388128836) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910037) (lf 117656804573238) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136297) (lf 140754334040102) (lf 66524279136297) (lf 66524279136297)) (node (lf 139653010940122) (lf 1153049058022850582) (lf 139653010940122) (lf 139653010940122)) (lf 9445881521099734106334)) (node (node (lf 2886000675) (lf 1008926172358901850) (lf 2886000675) (lf 2886000675)) (node (lf 5570617411) (lf 140746884349964) (lf 5570617411) (lf 5570617411)) (node (lf 136904835916005) (lf 999907979665391648) (lf 136904835916005) (lf 136904835916005)) (lf 3457325))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 117659824472116) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697860) (lf 122055320862734) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1071986469257216176) (lf 855785090444673080) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1140973581) (lf 125353386082334) (lf 1140973581) (lf 1140973581)) (node (lf 11879702701) (lf 119861129461846) (lf 11879702701) (lf 11879702701)) (node (lf 118211661586583) (lf 720658409925640214) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 140751447752784) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738740763) (lf 13690830853) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550600218) (lf 5903597691702104670220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140752589668560) (lf 828747000005984282) (lf 140752589668560) (lf 140752589668560)) (lf 3195139)) (node (node (lf 99517413499043) (lf 442398) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369576645) (lf 7305586271203111387150) (lf 15369576645) (lf 15369576645)) (node (lf 1007727) (lf 6936804524210208047140) (lf 1007727) (lf 1007727)) (lf 3424567))) (node (node (node (lf 1253521) (lf 3482023) (lf 1253521) (lf 1253521)) (node (lf 97318390243469) (lf 14362001462) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 140747823333396) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056437) (lf 122058139467832) (lf 2056437) (lf 2056437))) (node (node (lf 14026940557) (lf 981879285827190828) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 138553498501216) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601495359512) (lf 7674674279463350894614) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1024123)) (node (node (lf 103364831690892) (lf 15435874309) (lf 103364831690892) (lf 103364831690892)) (node (lf 68723570860085) (lf 6789095450437302304780) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108474179749) (lf 6789140497428692369440) (lf 128108474179749) (lf 128108474179749)) (lf 3195149)) (node (node (lf 56628540137507) (lf 1008918473160097822) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646665) (lf 7010483402019495477262) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 999895885439959078) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 126455380754476) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 6936804512115580141582) (lf 6107553867) (lf 6107553867)) (node (lf 7449927727) (lf 828759094633889840) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 3506557) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 9298077849736501100602) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107586627) (lf 101161244229652) (lf 6107586627) (lf 6107586627)) (node (lf 16712114405) (lf 936853182272372798) (lf 16712114405) (lf 16712114405))) (node (node (lf 30238650343447) (lf 12080701492) (lf 30238650343447) (lf 30238650343447)) (node (lf 1098981675319574692) (lf 855762001170251790) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68725987057755) (lf 999907978994302998) (lf 68725987057755) (lf 68725987057755)) (lf 1153060609606975676)) (node (node (lf 53328528793625) (lf 123154362794062) (lf 53328528793625) (lf 53328528793625)) (node (lf 69823216672815) (lf 999900281741705228) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908841) (lf 7010609512704666730528) (lf 1908841) (lf 1908841)) (lf 3178785))) (node (node (node (lf 565253) (lf 3490139) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 123156980039726) (lf 3959791659) (lf 3959791659)) (node (lf 59929625468997) (lf 855762000700489742) (lf 59929625468997) (lf 59929625468997)) (node (lf 17248919785) (lf 1153049059767681072) (lf 17248919785) (lf 17248919785))) (node (node (lf 25840603766799) (lf 95666571690014) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458745999) (lf 126457528238156) (lf 131404458745999) (lf 131404458745999)) (node (lf 1999044) (lf 6789095455934860443670) (lf 1999044) (lf 1999044)) (node (lf 7986798679) (lf 1153035867104346182) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797333) (lf 126452897726518) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289750265880) (lf 140754334220348) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555800657) (lf 7305631313796454940698) (lf 53332555800657) (lf 53332555800657)) (lf 9408965512754617893054)) (node (node (lf 11476983971) (lf 1135026961925505114) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 828740400520003598) (lf 13624729795) (lf 13624729795)) (node (lf 16712016101) (lf 1153035864554209312) (lf 16712016101) (lf 16712016101)) (lf 3522863))) (node (node (node (lf 598023) (lf 3424615) (lf 598023) (lf 598023)) (node (lf 33538124898341) (lf 126455917625396) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062963875027648652) (lf 140747018567694) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974965) (lf 7674728341350577111096) (lf 974965) (lf 974965))) (node (node (lf 2214731789) (lf 138547525812254) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 136353804124246) (lf 11879686289) (lf 11879686289)) (node (lf 135804116066455) (lf 6789140491931134230550) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643491687329514818043960) (lf 17180622936) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627475) (lf 638983) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559979) (lf 7674485122781442850828) (lf 105016045559979) (lf 105016045559979)) (node (lf 827491) (lf 1153024869035114522) (lf 827491) (lf 827491)) (lf 3326211)) (node (node (lf 125905692598437) (lf 1135009369000722462) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630151028807) (lf 999881590177972238) (lf 56630151028807) (lf 56630151028807)) (node (lf 811051) (lf 7010609514903689986084) (lf 811051) (lf 811051)) (lf 3309881))) (node (node (node (lf 1646745) (lf 3473779) (lf 1646745) (lf 1646745)) (node (lf 130304007577741) (lf 16643981366) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502292552) (lf 936836688792256532) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2056439) (lf 140752388030520) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1116987274648551468) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 138553766936676) (lf 33538930286629) (lf 33538930286629)) (node (lf 50033349713947) (lf 1153022669743390742) (lf 50033349713947) (lf 50033349713947)) (lf 2072827)) (node (node (lf 12617728140) (lf 16644104312) (lf 12617728140) (lf 12617728140)) (node (lf 103916399665325) (lf 7674566187574735667212) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074083391570215076) (lf 6789149504627947126816) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211535)) (node (node (lf 88859811120685952419553286) (lf 1135030259721961502) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028807) (lf 720654011879129102) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 828753597075750950) (lf 8389501005) (lf 8389501005)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 8043699245025388494892) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 828740402667782158) (lf 14698520779) (lf 14698520779)) (node (lf 1958119) (lf 846773493143404592) (lf 1958119) (lf 1958119))) (node (node (lf 42334217707533) (lf 3408255) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015240155307) (lf 1135009369000886330) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728707) (lf 103359999082516) (lf 1728707) (lf 1728707)) (node (lf 16980549813) (lf 122058542088254) (lf 16980549813) (lf 16980549813))) (node (node (lf 84023517438318590189256710) (lf 981883683873701940) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 140754333843470) (lf 34638307581975) (lf 34638307581975)) (node (lf 1567320846287716428) (lf 1153035863883120662) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 14093884496544902529086)) (node (node (lf 1297089471455674392) (lf 138547525812302) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12819316910) (lf 999903580276637708) (lf 12819316910) (lf 12819316910)) (node (lf 66527500754985) (lf 7674701306558673305632) (lf 66527500754985) (lf 66527500754985)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3342685) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 139649654702126) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 1153029266276384782) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248919729) (lf 846777890921480248) (lf 17248919729) (lf 17248919729))) (node (node (lf 81604190059559036492267526) (lf 245765) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715651726) (lf 14362001486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 47834326425623) (lf 999883789738131478) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 122059078991942) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972959257) (lf 12483354682) (lf 5972959257) (lf 5972959257)) (node (lf 136351858458792) (lf 138003609157712) (lf 136351858458792) (lf 136351858458792)) (node (lf 1585320401323098192) (lf 999890387076431898) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 141304358969569)) (node (node (lf 1351717) (lf 1135032459483644004) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 122055320305678) (lf 1613893) (lf 1613893)) (node (lf 16712016041) (lf 122056528855072) (lf 16712016041) (lf 16712016041)) (lf 3309873))) (node (node (node (lf 598033) (lf 3260777) (lf 598033) (lf 598033)) (node (lf 33538124849165) (lf 1135006070466002996) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028197523471) (lf 720658405899026452) (lf 61028197523471) (lf 61028197523471)) (node (lf 974947) (lf 999907981276004408) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 837764097751072812) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 125358956118106) (lf 3959857203) (lf 3959857203)) (node (lf 1108003719927611542) (lf 999890386807996438) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641238713) (lf 140753058463836) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698373275) (lf 14362402902) (lf 14698373275) (lf 14698373275)) (node (lf 105015911211163) (lf 1152999579327774732) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859779) (lf 1153030366593335322) (lf 1859779) (lf 1859779)) (lf 3383707)) (node (node (lf 8412490009117514285188) (lf 14630469662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 6789095451536813932558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 999903581887250468) (lf 1941707) (lf 1941707)) (lf 3473723))) (node (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 1117010363385823286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502259728) (lf 855774093314916372) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056371) (lf 1153030368875036732) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 918829990555516974) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 139653412798566) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584816600607743361050) (lf 999902481436082198) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2072701)) (node (node (lf 34636831121435) (lf 17046683653) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685058221) (lf 999889286625263628) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563847118798918) (lf 7674638256163890004000) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227925)) (node (node (lf 8486285992611741450374) (lf 7527082324569524437036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 6789140487533087719438) (lf 5973352521) (lf 5973352521)) (node (lf 2072813) (lf 999902482509824038) (lf 2072813) (lf 2072813)) (lf 3375437))))) (node (node (node (node (node (lf 286727) (lf 3440975) (lf 286727) (lf 286727)) (node (lf 2751782949) (lf 9371783753541599313964) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 7010510423617259749390) (lf 15638012103) (lf 15638012103)) (node (lf 15906676909) (lf 999913477626265638) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 828759092217905172) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389599349) (lf 122058407903292) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013756563) (lf 1026916381612605486) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447603) (lf 1135024762163740750) (lf 103916265447603) (lf 103916265447603)) (node (lf 120410684874907) (lf 8560145016600784257046) (lf 120410684874907) (lf 120410684874907)) (lf 14020088513050675347548)) (node (node (lf 34636696870935) (lf 981896878013235276) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576148527) (lf 7674638245168773726220) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608413863) (lf 7231952427191074488352) (lf 128108608413863) (lf 128108608413863)) (lf 3211543))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 11677384750) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 7010609502809062080526) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 999913478297354288) (lf 17114718383) (lf 17114718383))) (node (node (lf 11610988683) (lf 9059942405) (lf 11610988683) (lf 11610988683)) (node (lf 105015240155279) (lf 9150566947541339553850) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569923) (lf 122059078811668) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 140752388079678) (lf 8523817079) (lf 8523817079))) (node (node (lf 117657945956486) (lf 1105974) (lf 117657945956486) (lf 117657945956486)) (node (lf 1515577) (lf 138003608764448) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 140747555438614) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304358756543)) (node (node (lf 15100813457) (lf 1035945571099918422) (lf 15100813457) (lf 15100813457)) (node (lf 139650796044462) (lf 1153035863212032012) (lf 139650796044462) (lf 139650796044462)) (node (lf 13282196222757367775272) (lf 1153025968949411872) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3309863))) (node (node (node (lf 1171591) (lf 3514795) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 102266661453876) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 936826793993306126) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248690353) (lf 7305766438277950718008) (lf 17248690353) (lf 17248690353))) (node (node (lf 95667176464518) (lf 117656804573214) (lf 95667176464518) (lf 95667176464518)) (node (lf 1369121227842846736) (lf 16643981390) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12618104419007622332438) (lf 7305631311597431685142) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2039929) (lf 1044949469739286608) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1026922978682372154) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 17181925598) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 7305739400187512029210) (lf 123710025113761) (lf 123710025113761)) (lf 17249018081)) (node (node (lf 88255274378863047984037892) (lf 11543085086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 6789077437138304417806) (lf 125907840311491) (lf 125907840311491)) (node (lf 893003) (lf 6936768495413189017636) (lf 893003) (lf 893003)) (lf 3473717))) (node (node (node (lf 1253511) (lf 3506539) (lf 1253511) (lf 1253511)) (node (lf 103915728511147) (lf 1008908577555300406) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 828746997589819412) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 101161244491832) (lf 679987) (lf 679987))) (node (node (lf 14026940559) (lf 918828891043889196) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 125359358771296) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769417) (lf 1153018271696814102) (lf 66526963769417) (lf 66526963769417)) (lf 1121531563521933496)) (node (node (lf 12684894363) (lf 15033491552) (lf 12684894363) (lf 12684894363)) (node (lf 9224227823600260169882) (lf 7674521151578461880332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280612) (lf 140747823874074) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293449)) (node (node (lf 30239724216359) (lf 16912449566) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 1153006176531857422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 122056797257764) (lf 1859755) (lf 1859755)) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 119858310889516) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 1153012773601722382) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 140748629180454) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743823) (lf 136351925076026) (lf 34637770743823) (lf 34637770743823)) (node (lf 1008921229187940496) (lf 846777889042399252) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389566517) (lf 999907981678657598) (lf 8389566517) (lf 8389566517))) (node (node (lf 1243022085866012676) (lf 1144009971924451374) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9002857885867424759972) (lf 9150621008329054142554) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126020317460381850) (lf 7674737329858134196246) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 114852565098911132447113276)) (node (node (lf 10551816850933027094542) (lf 1144026464598868044) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 69823216705583) (lf 7231952416195958210572) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394278) (lf 999900283083882528) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408159))) (node (node (node (lf 106501) (lf 3391835) (lf 106501) (lf 106501)) (node (lf 8560118009301034123428) (lf 11677581358) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59929625501773) (lf 1153024868229808142) (lf 59929625501773) (lf 59929625501773)) (node (lf 17248936145) (lf 122057602596912) (lf 17248936145) (lf 17248936145))) (node (node (lf 13758734477) (lf 117656804573189) (lf 13758734477) (lf 13758734477)) (node (lf 105015105904783) (lf 119860458373196) (lf 105015105904783) (lf 105015105904783)) (node (lf 1999058) (lf 17180622868) (lf 1999058) (lf 1999058)) (node (lf 8523800679) (lf 936857580050448454) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797335) (lf 119855827861558) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136281) (lf 140754334122032) (lf 66524279136281) (lf 66524279136281)) (node (lf 139653010940118) (lf 6051252716781923729434) (lf 139653010940118) (lf 139653010940118)) (lf 9445881521099734106302)) (node (node (lf 11208532131) (lf 1026940570734198874) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 140752387670028) (lf 13356277955) (lf 13356277955)) (node (lf 16712016103) (lf 1153030366995988512) (lf 16712016103) (lf 16712016103)) (lf 3408175))) (node (node (node (lf 139271) (lf 3457381) (lf 139271) (lf 139271)) (node (lf 6862972516324592599178) (lf 119858847760436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936861435992506508) (lf 1044913185855569934) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153052362329948336) (lf 999903583229427768) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 2214731791) (lf 126452897726494) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 123159664394326) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068487) (lf 999887088273063958) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164312) (lf 140752388227152) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738707987) (lf 13690830855) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178115550791936065562) (lf 6051171644292049518604) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709957996704) (lf 999900282681229338) (lf 123709957996704) (lf 123709957996704)) (lf 3227907)) (node (node (lf 125905692565667) (lf 12482723870) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369609413) (lf 7674521152677973508110) (lf 15369609413) (lf 15369609413)) (node (lf 909387) (lf 7010591500505180471332) (lf 909387) (lf 909387)) (lf 3473719))) (node (node (node (lf 1384593) (lf 3359091) (lf 1384593) (lf 1384593)) (node (lf 130304007577765) (lf 14630469686) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412305) (lf 828750296124751892) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007267) (lf 1044936275599786040) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 1026915279751708679) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 139653010145376) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987383320) (lf 828744800982728726) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 1040507)) (node (node (lf 10738679948) (lf 15436144742) (lf 10738679948) (lf 10738679948)) (node (lf 68723570860077) (lf 693631314334793740) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074085041039229124) (lf 7305649331493499338784) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244301)) (node (node (lf 56628540203047) (lf 1135019264605519902) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 7305631307199385174030) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 1153018272770555942) (lf 8389501029) (lf 8389501029)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 136350985551916) (lf 7046832169) (lf 7046832169)) (node (lf 6107521091) (lf 7010591488410552565774) (lf 6107521091) (lf 6107521091)) (node (lf 8523735119) (lf 999900284157624368) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 963872580610670650) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107586579) (lf 122058139172884) (lf 6107586579) (lf 6107586579)) (node (lf 2040053) (lf 999913479236878398) (lf 2040053) (lf 2040053))) (node (node (lf 30238650327059) (lf 918833289090400308) (lf 30238650327059) (lf 30238650327059)) (node (lf 1098981675520925860) (lf 936826794463068174) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 68725718605901) (lf 1153030366324899862) (lf 68725718605901) (lf 68725718605901)) (lf 1139548161054703804)) (node (node (lf 53328528793617) (lf 125353386082382) (lf 53328528793617) (lf 53328528793617)) (node (lf 69823216672799) (lf 1153022669072302092) (lf 69823216672799) (lf 69823216672799)) (node (lf 66527500755045) (lf 846764697050382368) (lf 66527500755045) (lf 66527500755045)) (lf 3211553))) (node (node (node (lf 1155205) (lf 3539291) (lf 1155205) (lf 1155205)) (node (lf 3154468899) (lf 125356003328046) (lf 3154468899) (lf 3154468899)) (node (lf 51132458639373) (lf 999903580410855438) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906709713) (lf 7010609525898806263864) (lf 15906709713) (lf 15906709713))) (node (node (lf 43432789811215) (lf 98965106622494) (lf 43432789811215) (lf 43432789811215)) (node (lf 7010555477762724118670) (lf 136353133035596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 7010456384819777716246) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 122059078959174) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825410069) (lf 138547525812278) (lf 3825410069) (lf 3825410069)) (node (lf 136901614280873) (lf 138003609010238) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332555800609) (lf 999887088541499418) (lf 53332555800609) (lf 53332555800609)) (lf 17249067261)) (node (node (lf 12013854883) (lf 1035951068658057312) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 855761998686879758) (lf 14161600707) (lf 14161600707)) (node (lf 15638241481) (lf 122056528822304) (lf 15638241481) (lf 15638241481)) (lf 3211569))) (node (node (node (lf 598021) (lf 3457383) (lf 598021) (lf 598021)) (node (lf 33538393350181) (lf 136351522422836) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523139599) (lf 1044957168870948878) (lf 44535523139599) (lf 44535523139599)) (node (lf 958563) (lf 882806688208945208) (lf 958563) (lf 958563))) (node (node (lf 3288473613) (lf 139646903238686) (lf 3288473613) (lf 3288473613)) (node (lf 797232803100295312) (lf 138552827412566) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108007568553951430) (lf 999889287296352278) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956299961) (lf 17181687896) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14698111123) (lf 1105998) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559963) (lf 639588118806249484) (lf 105016045559963) (lf 105016045559963)) (node (lf 843875) (lf 999903581216161818) (lf 843875) (lf 843875)) (lf 3416479)) (node (node (lf 125906229469349) (lf 13690830878) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630151012419) (lf 8559964868217642598414) (lf 56630151012419) (lf 56630151012419)) (node (lf 614443) (lf 846766896073637924) (lf 614443) (lf 614443)) (lf 3359035))) (node (node (node (lf 1646761) (lf 3539315) (lf 1646761) (lf 1646761)) (node (lf 103915460010125) (lf 16912449590) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 87966836064276) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 999903583497863228) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 810743599498428462) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 139653278580836) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388745191374922) (lf 7010609507207108591638) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 2089211)) (node (node (lf 12617777292) (lf 16912449541) (lf 12617777292) (lf 12617777292)) (node (lf 12685107381) (lf 999887087601975308) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 7305658338692754096160) (lf 1892455) (lf 1892455)) (lf 3244303)) (node (node (lf 88859811120685952352403462) (lf 95669054717996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416069) (lf 999887087736193038) (lf 5436416069) (lf 5436416069)) (node (lf 8389500973) (lf 999900283486535718) (lf 8389500973) (lf 8389500973)) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 1135001672419491884) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 828740402936217614) (lf 13758980235) (lf 13758980235)) (node (lf 2089199) (lf 1153024870511509552) (lf 2089199) (lf 2089199))) (node (node (lf 9887652990688889487364) (lf 3441023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524510351) (lf 1144016568389845050) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728659) (lf 103360267517972) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 1044939574134636606) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546404981246148614) (lf 1008905281637974068) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 122055857823766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123710025195735) (lf 122055857733654) (lf 123710025195735) (lf 123710025195735)) (lf 1720444884832141374)) (node (node (lf 1297089471455674384) (lf 139647037456462) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 139650796044462) (lf 1153025967607234572) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500738633) (lf 855771896036704288) (lf 66527500738633) (lf 66527500738633)) (lf 3227941))) (node (node (node (lf 122887) (lf 3318163) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 9150566940944269787182) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 7674737325460087685134) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906513073) (lf 846777891189915704) (lf 15906513073) (lf 15906513073))) (node (node (lf 81605370651179753903570950) (lf 245767) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715618958) (lf 14630469710) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426780905495) (lf 1153006177068728342) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130775) (lf 140750776664134) (lf 16712130775) (lf 16712130775))) (node (node (lf 5973155865) (lf 918836587625283642) (lf 5973155865) (lf 5973155865)) (node (lf 136351858458776) (lf 16846143576) (lf 136351858458776) (lf 136351858458776)) (node (lf 1585320401323098144) (lf 6789194537325686030362) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 17249067233)) (node (node (lf 29140078338083) (lf 1117019160485757030) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953832472922519257092) (lf 140747017977870) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9150634525732254580904) (lf 140748226527264) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326257))) (node (node (node (lf 335897) (lf 3309929) (lf 335897) (lf 335897)) (node (lf 59927477723173) (lf 12482723894) (lf 59927477723173) (lf 59927477723173)) (node (lf 12322920481182758551622) (lf 828744798566531092) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974931) (lf 1153030368606601272) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 11543085061) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 126458467762266) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568553853078) (lf 1153012774138593302) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 140753059430504) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120409073868947) (lf 14630469637) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 828739301008375820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859747) (lf 999913476820959258) (lf 1859747) (lf 1859747)) (lf 3178761)) (node (node (lf 8412526037914533249156) (lf 15033171998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 7010456380421731205134) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941675) (lf 999907979933827108) (lf 1941675) (lf 1941675)) (lf 3506491))) (node (node (node (lf 1812045835) (lf 3424633) (lf 1812045835) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 1117012562409111606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632368042000) (lf 90166127788052) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859795) (lf 999913479102660668) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 95666571952174) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025198314593337380) (lf 138555109113976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696388194831515674) (lf 1153024868766679062) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 68727329366109)) (node (node (lf 18144022421519) (lf 17046741118) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091061) (lf 6789149493632830849036) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563847118798886) (lf 999895885037305888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277077)) (node (node (lf 1035920284480454790) (lf 11543167020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 7674584203072756809742) (lf 7047094345) (lf 7047094345)) (node (lf 1941709) (lf 1153024869840420902) (lf 1941709) (lf 1941709)) (lf 3440973))))) (node (node (node (node (node (lf 548871) (lf 3457359) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 112161729380396) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 7674593210272011567118) (lf 14027399365) (lf 14027399365)) (node (lf 16980484301) (lf 1153035864956862502) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 123157785346106) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 846773490995822612) (lf 14027432081) (lf 14027432081)) (node (lf 8121131109) (lf 140750105575484) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161240211) (lf 1035923580867362862) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995749) (lf 1035947767908483150) (lf 103915996995749) (lf 103915996995749)) (node (lf 1126021967331868874) (lf 1153025968278323222) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 14020088513050675347516)) (node (node (lf 34636696870927) (lf 1026932871938015239) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576148511) (lf 1153018271025725452) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407143297191) (lf 7674674284960909033504) (lf 131407143297191) (lf 131407143297191)) (lf 3162395))) (node (node (node (lf 1597587) (lf 3293529) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 95662746550318) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921869) (lf 7674692289463813898254) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248936169) (lf 1153035865627951152) (lf 17248936169) (lf 17248936169))) (node (node (lf 13758472331) (lf 9060139013) (lf 13758472331) (lf 13758472331)) (node (lf 131404458762415) (lf 9298140900131284402234) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 122059749982228) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 1153035866970128452) (lf 8121147495) (lf 8121147495))) (node (node (lf 117657878806662) (lf 112159246352438) (lf 117657878806662) (lf 117657878806662)) (node (lf 31339772813337) (lf 122056931565606) (lf 31339772813337) (lf 31339772813337)) (node (lf 123160269373654) (lf 1044957169407819798) (lf 123160269373654) (lf 123160269373654)) (lf 140204310257855)) (node (node (lf 123156108083344) (lf 1117010364392734806) (lf 123156108083344) (lf 123156108083344)) (node (lf 1597507) (lf 122055186645004) (lf 1597507) (lf 1597507)) (node (lf 13282196222757233557544) (lf 7674728328156437577760) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3326247))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 112162266251316) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 999913476015652878) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153052362330144976) (lf 7674701319752812838968) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 95667109314694) (lf 119855827861534) (lf 95667109314694) (lf 95667109314694)) (node (lf 1369121227708629008) (lf 16912449614) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122609976631495) (lf 7674566193072293806102) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440164409) (lf 140751447720016) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 50029859659795) (lf 1035930177937129530) (lf 50029859659795) (lf 50029859659795)) (node (lf 94905178124558541550665770) (lf 140754334580840) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 141302345490593) (lf 7674674281662374150170) (lf 141302345490593) (lf 141302345490593)) (lf 1157564759124410592)) (node (node (lf 88255274414891845003001860) (lf 11677319198) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369543875) (lf 6936651389728249266190) (lf 15369543875) (lf 15369543875)) (node (lf 892971) (lf 7010555471708161441828) (lf 892971) (lf 892971)) (lf 3522869))) (node (node (node (lf 1384583) (lf 3539307) (lf 1384583) (lf 1384583)) (node (lf 97318390292621) (lf 13690830902) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 936833390257324052) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395718072385586) (lf 122058139435064) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715085) (lf 94567060324396) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 126458870415456) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 6936804516513626652694) (lf 66526963769369) (lf 66526963769369)) (lf 1153058410315186360)) (node (node (lf 12684845197) (lf 15301640197) (lf 12684845197) (lf 12684845197)) (node (lf 1548349) (lf 675616915825278988) (lf 1548349) (lf 1548349)) (node (lf 107598678076771388835266596) (lf 140752387784730) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326217)) (node (node (lf 56628540153895) (lf 17046683678) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035945575462789254) (lf 6789122473134578204686) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056363) (lf 122056797290532) (lf 2056363) (lf 2056363)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 123156845821996) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 6789194530728616263694) (lf 5302231115) (lf 5302231115)) (node (lf 8523735143) (lf 140752387883046) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 138550948364346) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 855785088431357972) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 1153030369009254462) (lf 7852564533) (lf 7852564533))) (node (node (lf 1243022086067363844) (lf 12080021509) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1098981675520925874) (lf 9372081016405773746266) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956382669815962) (lf 891795195497594902) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153060609606975724)) (node (node (lf 10551816850382935736334) (lf 117656804573262) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 69823216705567) (lf 7674674273965792755724) (lf 69823216705567) (lf 69823216705567)) (node (lf 8781695141208057757862) (lf 8560118000500578123808) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490079))) (node (node (node (lf 172037) (lf 3440987) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 7674701296663068655630) (lf 51132727140365) (lf 51132727140365)) (node (lf 17248936113) (lf 140749300269104) (lf 17248936113) (lf 17248936113))) (node (node (lf 7527046280383705464964) (lf 125353386082309) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 123158993305676) (lf 105015105872015) (lf 105015105872015)) (node (lf 16376283332) (lf 17181687828) (lf 16376283332) (lf 16376283332)) (node (lf 8523800663) (lf 999913479773749318) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410071) (lf 123154362794038) (lf 3825410071) (lf 3825410071)) (node (lf 66524279119913) (lf 855785090914435128) (lf 66524279119913) (lf 66524279119913)) (node (lf 139652943790294) (lf 6789122479731647971354) (lf 139652943790294) (lf 139652943790294)) (lf 9445881521099733975230)) (node (node (lf 11476967587) (lf 1026940570868416602) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 675618010907705358) (lf 13624713411) (lf 13624713411)) (node (lf 15638257865) (lf 936836689597956128) (lf 15638257865) (lf 15638257865)) (lf 3440943))) (node (node (node (lf 204807) (lf 3359079) (lf 204807) (lf 204807)) (node (lf 1417261) (lf 123157382692916) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 140747018534926) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1153052362061512880) (lf 8560145035292481929272) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 3288473615) (lf 136348502523934) (lf 3288473615) (lf 3288473615)) (node (lf 11879702673) (lf 125358687682646) (lf 11879702673) (lf 11879702673)) (node (lf 122609976533143) (lf 8560009908611962896406) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164280) (lf 1153049061915164752) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10404224882845061103626) (lf 13691314252) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 94905178124557991190806554) (lf 6789041407241773760524) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140752589668512) (lf 8560117997202043240474) (lf 140752589668512) (lf 140752589668512)) (lf 3260675)) (node (node (lf 125906229436579) (lf 963872580610506782) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 675618015336906766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 828752497564123172) (lf 909355) (lf 909355)) (lf 3522871))) (node (node (node (lf 1646737) (lf 3391859) (lf 1646737) (lf 1646737)) (node (lf 103915728511117) (lf 15033172022) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395977) (lf 855771894291628052) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 140749837140024) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 1026915282100977708) (lf 14027071633) (lf 14027071633)) (node (lf 837768498751226002) (lf 126459138850916) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1794139) (lf 999900282412793878) (lf 1794139) (lf 1794139)) (lf 1007707)) (node (node (lf 12617777306) (lf 16643981317) (lf 12617777306) (lf 12617777306)) (node (lf 68723570810925) (lf 6493974566855176880140) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041039229092) (lf 999889287967440928) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260685)) (node (node (lf 88858040197222780681601030) (lf 1008926169741606942) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 7674566188674247294990) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 6936804525309719674918) (lf 7315693645) (lf 7315693645)) (lf 3260741)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 138550008840236) (lf 7046897705) (lf 7046897705)) (node (lf 6107521035) (lf 7305739393590442262542) (lf 6107521035) (lf 6107521035)) (node (lf 8523735087) (lf 1153022671488221232) (lf 8523735087) (lf 8523735087))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 981886979388588090) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761491) (lf 140749836845076) (lf 1761491) (lf 1761491)) (node (lf 16980549861) (lf 1153035866567475262) (lf 16980549861) (lf 16980549861))) (node (node (lf 47832447049751) (lf 98965106835508) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930775) (lf 78071970103310) (lf 34638441930775) (lf 34638441930775)) (node (lf 68725987057741) (lf 936831192039817238) (lf 68725987057741) (lf 68725987057741)) (lf 2089087)) (node (node (lf 1297054836638023696) (lf 126452897726542) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216607263) (lf 7010609501709550452748) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273498665) (lf 999902482107170848) (lf 57731273498665) (lf 57731273498665)) (lf 3244321))) (node (node (node (lf 1351813) (lf 3244381) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 136351119769646) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947140) (lf 1153025967741452302) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906709681) (lf 7305757431078695960632) (lf 15906709681) (lf 15906709681))) (node (node (lf 25840603750411) (lf 9060139038) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959783715651750) (lf 138552156323916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254343) (lf 7305604289999667413014) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 1044943972181147718) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893717) (lf 12482723845) (lf 5972893717) (lf 5972893717)) (node (lf 136901614280857) (lf 140750776721478) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332555735073) (lf 1153009475872096282) (lf 53332555735073) (lf 53332555735073)) (lf 141304359002337)) (node (node (lf 12013887651) (lf 1035953267681312868) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 936826793187508238) (lf 14161633475) (lf 14161633475)) (node (lf 15638241449) (lf 1044923081460219936) (lf 15638241449) (lf 15638241449)) (lf 3244337))) (node (node (node (lf 204817) (lf 3506535) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 138550545711156) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 140752387686414) (lf 44535523106831) (lf 44535523106831)) (node (lf 958547) (lf 1153029269094957112) (lf 958547) (lf 958547))) (node (node (lf 5435957261) (lf 139647037456414) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 7010510428015306260502) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775456441) (lf 127558247841884) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627467) (lf 14362001413) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 639588119074684940) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876195) (lf 1153025968546758682) (lf 1876195) (lf 1876195)) (lf 3514795)) (node (node (lf 125906229502117) (lf 639006) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 1153003977508569102) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 999902482375606308) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391803))) (node (node (node (lf 7379454317793767374980) (lf 3252619) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 17046683702) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396576851988690042896) (lf 122056528363540) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 1153025970828460092) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 11677319175) (lf 1812111379) (lf 1812111379)) (node (lf 64325524332597) (lf 136354877866086) (lf 64325524332597) (lf 64325524332597)) (node (lf 12765696388745191374874) (lf 846759199223808022) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 2056411)) (node (node (lf 18144022454295) (lf 16912449543) (lf 18144022454295) (lf 18144022454295)) (node (lf 12685107373) (lf 6789140486433576091660) (lf 12685107373) (lf 12685107373)) (node (lf 61029942616103) (lf 999890387479085088) (lf 61029942616103) (lf 61029942616103)) (lf 3178773)) (node (node (lf 127005338427555) (lf 8043564137036567134252) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 8560009904213916385294) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 1153022670817132582) (lf 7315497005) (lf 7315497005)) (lf 3227975)))) (node (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 1144008871808450604) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 999900281875922958) (lf 14698504387) (lf 14698504387)) (node (lf 1958063) (lf 999903582692556848) (lf 1958063) (lf 1958063))) (node (node (lf 9887797105876965343236) (lf 3473791) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155303) (lf 8043744288718243676218) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698602707) (lf 140750105313300) (lf 14698602707) (lf 14698602707)) (node (lf 16443547829) (lf 140750239760446) (lf 16443547829) (lf 16443547829))) (node (node (lf 83573018345606) (lf 1035926879402246196) (lf 83573018345606) (lf 83573018345606)) (node (lf 93696104730989123407855638) (lf 124809469149206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140202833862875) (lf 1044917583902081046) (lf 140202833862875) (lf 140202833862875)) (lf 1720444884832075838)) (node (node (lf 10625756950164884619280) (lf 981902375571374166) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 17047216314) (lf 1153029266142167052) (lf 17047216314) (lf 17047216314)) (node (lf 66527500738601) (lf 855771896305139744) (lf 66527500738601) (lf 66527500738601)) (lf 3260709))) (node (node (node (lf 188423) (lf 3375457) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 12080037940) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 999907978457432078) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248886993) (lf 999902483717783608) (lf 17248886993) (lf 17248886993))) (node (node (lf 81605370723237347941498886) (lf 1105950) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 15033172046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419557713788998) (lf 6789122477532624715798) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783975) (lf 140752388145222) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780631) (lf 102263641718842) (lf 10805780631) (lf 10805780631)) (node (lf 1116994424494424216) (lf 17180680280) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1585320401323032608) (lf 1153018271965249562) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 17249050873)) (node (node (lf 29140078370853) (lf 1135033558995271782) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940559313576148996) (lf 5682272792713718054926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909421) (lf 140752387833888) (lf 909421) (lf 909421)) (lf 3375413))) (node (node (node (lf 598057) (lf 3359083) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651620) (lf 102259816349750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322785372643846045710) (lf 846759197344448532) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 974899) (lf 936849883737489464) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 11543085063) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 136354072559706) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 6789194535126662774806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410315284712)) (node (node (lf 120409073868939) (lf 14630469639) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150620029082) (lf 122055186087948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 1153035864151556122) (lf 1876069) (lf 1876069)) (lf 3211529)) (node (node (lf 8412526040113556504708) (lf 15301640222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 7305604285601620901902) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958091) (lf 1153030367264423972) (lf 1958091) (lf 1958091)) (lf 3522875))) (node (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488486540) (lf 112162668904506) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556937) (lf 122056796831764) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859763) (lf 1153035866433257532) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 963865986829303854) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 139654620758136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610245066955) (lf 7674701301061115166742) (lf 122610245066955) (lf 122610245066955)) (lf 68727329366077)) (node (node (lf 34636831121431) (lf 17046683655) (lf 34636831121431) (lf 34636831121431)) (node (lf 16980091053) (lf 999890386136907788) (lf 16980091053) (lf 16980091053)) (node (lf 108203214782563297027211302) (lf 1153018272367902752) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3293461)) (node (node (lf 1035923583082487942) (lf 102266124582956) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 738668410388643854) (lf 7047159881) (lf 7047159881)) (node (lf 1941677) (lf 999903582021468198) (lf 1941677) (lf 1941677)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p29929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x251e16588e0923f251c1b5891ea07340e44ff836b13f140e61b6836f14891d8e3b180609e7720843bcc8870ef11dae3b58f3b058d40de1fb84eca06b018404e9033968e1d7a818c82310ee40be3cb81a0a05b03d408d4f619ec21daa815c48b00ed40a6580838d14711f2e43f87caa04f1a3c438c87f10e2199a3e0c88d0f81409643b8822a047208c43b8796a0432a3c1c48a74a03f20345a3c8870ed52ce6076807696572d1c5958579167140760778076a03702ac13f49af87ae26524d6c9af135a01da3b1c763021221a43be4f6780c23d9c41250198cf219ac256501787f604ec29c84ed08fa40564118877101d404e37a86f9073d1e7643b879ca02317d4508500f84660db41a5500d8596401e30f82ba9dd31bcc77444b38696401c27e44ab895619bc2594fe79fce14342f584a7094a090411e802aa0170ed41d684a89deb0ddc77a500985da0bac7ca4fa38dea18947d150078fbe1f9c41a50058de20e247da4fe58d6e3f927b8c6f71ee1400e3798f70a00303b40d3481b90fe206a7ffc4990a0d3ff642288089ff71f9c3ef47cd8f9a215643588549ef3175c7bc87da9eeb1bc41c48f749ff31bc416f8387068d225e44b87d50e371bb438d865f068d3fde78c88889feb124427a4ff38de2052c27c4ff19f1a17aa7f7c88d10813fb64448801913220027bec5551ef93fae356860f0e313fa607180c29fcf178c33e850c9fcb045c1914fe387ae15ea7c7c8431f1d3f8625483c300553f7e20480769fbb106c24c850c9f2f1be477183631dca0bac1768f969fb70de437c85fb1dd11e1e44287869fb31e647ebcf6700c13b8e37c85e90492092c771486190c2223440147d3907a1f4a7eac49109813f4e2fe864690c7218c2eb4fd18c3a1caa7e7c6c10e553f361eb8ebe9f931be47e485089f971be40ad850b0a1217a47e4c68106c91d563aa888a9f131bbc20885f31f111d6e3ad88890e0d3f1e12285ea9f8b0f342254fc38ce23f0634084ac9f7b182c7de4fbf847e0ddc7dec0ad04fd20ae44c882a9f1f1bbc27c84f70b9a3e3a38fc6ed0e3d3eee420853e9f731a643894fb78c2a1c7a398c61d0e613ed6358871c90871bac44b889b0eb61d54444882d1f691d5e3ab88429f6b13e427b85c50cae1c127d9c0b918a13ec607f81269f5f1a642564fa78bea3e9c38c44dd8936127401544d789ba19d426b4fad8c2e1bb435883930e353eae37687050f663ea637686ad0c1e1c6a2bfc5550afd3e9e3d9870a9f4b1cd43964fa387321cb242fc75b10be175a7d0c5d71112226442f4eef8aae19c47778f2d043e15ba419c75710653e7e2f985151f3b1bb47cd87051e1722243ad882b112e3c2a7cdc4130c2a1bb432986570e323c5427a4f99911a20b27cbc421083e00aa7cac41d083200aa78acf1510593e4e04a83b7020e00aa7c8cf7f11393e3e32e87189f1b156c2ae802a9f171abc38c47ff90d61ffa7c4c89b0eaa20b444b875b11121454382865709e93e1e376871a9f0b155c34b86010add3e0e12282ba9f0302b413e47b39ed6225a3acc7590f651ebe2be87af1eff21fc4294291846e0a4219ec33d0bad3df61eb857e9ef7175c4188f7990d6218a7bbc0ad05013dd616f83469ee708dc16f834e8e331bb438c4f718d321c3a7b7c4f5087220ac44c87fa9edb20ac7b5c89911111ec643587b09ed31ec4435889e8243031c062801f00d604823e8c1f90c4607f2199c33300c21f447b3c8690ec5160e1d683e2854701242c182a303f53d9601c808b088202ba18ac037043206b40ee430b861619c418a4f638ef23d8644387949ebf127c2844f5d81a6065a7adc2e506b93d662a385450c993d5e2c2840509993d562ac85870bd53d4e0d681da9ea308942de4f4f8d420c3a7a4c04b1e913d361b68ef89e973d142f586f702c13d261d983e09e8f3b841f384010806112a7a2c6f9047e17aa79cc23b1e71133602484cc9e870e6c312839e9e83140c2f54f3f8476182c79ec41b0bd53cee44387b4899b07f401483e4898f133426386829e73188c15c4f378096101403b4f358ab21bd435f86829e6705941894f3182d20c4a796c2191e593cbe0a181a69e5b01240d681fc9e573ca46a0816317113ca60b4816516d51fce44287f288ff11fc03b47d78fae22343c64f278dd63c9427c8349105619643ad88890e193c9637587d50fba1d6c3ab8889106613dc27c86570b8a1c32791c38b0172062a790c6ed0d620e543904f1f881601da78ec5c10b8e199c1a38f1b90e221fc3ec4f1991321f5278bc6ed05be1ac41a78f030e353c563aa889a9e27119c20784389df7154c34785f11df53c4617283129e1f155c2b64f0d8dee106c2864f0b8dda185420987190cba13d2784c14b069d3c1e2ab83cd0ae53c1634685f506de1c1a77fc6ed1e093be63768eff0eb6222477c87d70eaa226c782c71d0e3e194c2df87069df30d2432c8ef89e07226c780c88d0fad3bfe37687d5112e0d2432f871c9dfb0b6c1a34efb8382159a77cc34b0b8e1c1a77bc6ed105620b43ad87551112226c38285bf0e313bd611f83609de7052c11b84f70cca0d3a19ec88d10c10cee19e807106753bc634285f30e0d3bbe17581fc9ddb1bbc0a5834a9dd7226444b4ee98d321c52773c75711413b96286868106c53b8e28684a5094e00aa770c3b307d13b7e20783d708b9) (ReplayFast.packedGroup 6 0x3ed61d683e49f4f1d243a946e18d1e1b827d2c02d20993dde37b8fe689671bc42594f6f8dde3dba7b9c6eb1f4d3bce1c58ef29e8f01148444f1d859242022e1c5c31e393c5e1c89078852b155414a4f0981b6405a77ec6b31fc53bbe0258f469dcb1be47724edf8de23c2259cc3891e2d22663088ede90131554404488d8cea417a443c6f720d1221637c904e90ff1bc477e487d807e40b243bc555208521d61138b3890e71bc4807486d8dde3fd2435c0491ddd21a60a083388243011c09048678c163dda431c6f51f49216e1c28f7290b31bb47da434b8de20d2a2b1c5530ac515ee2aa857a838b00c40e241c78062071a0e1c03103850ef601983bc877f00cc1df40a1805a028204ec02d0139027e016809e814700b4051411d807e047208dc03f0235046601f8118821700bc08540bb807a02ea05fc03d017d02f601e80bc83e301040f841ef808207ba0fac04103e9043e017810e878300cc1e041f3808207ca086c02f02190426017810887b7010c1ed43d980860f6238ec6ed0e3915f62aa857c90932234424476791321d9a427c899109d205e44c88168f1722643c5474f90d21d3a3f7c8690fdd1e7e434879e8edf21a43b7484590d2216a3dcc8690f71204643488108e9b21dc3a647f790ee21623f6c8770fd91dee43b877a8fcf21dc3fb47cf8fce1f3a3e3c7e70f8d1e463f38790903b211440e478f908a1e3a42ec86b10c5212e43f887c8f8721fc3e1483b90fe212a3f2c7e510751fc63f287f090531f9441448158fca20523fcc7e50ff120f641e885c8fc720f43f147bb907a1eea3d2c83d0f491e8641e87a08e97221c3a547eb910e1faa3f0c8870fc11d2644287488f4722143d1466790ea199a432c8730ccd1d9e43686668baf219c2eb476590ca175a030c76700c11d7e3b280608ebb1d7c03047538eba0182008c75300211d3e3a780108ea31d44008474d8e9a00423a5c74b002142360dd85668fbf1f7c3f388a31f0d422e1c7814b06921994376834b0baa197c2e78f8720ff226c416c88d105a13f27dbc6ed1f6d0d1e3788346869f1bc41a743498de20d221a6c6f106991c1637587048e1b1bac386470b8dd61c2a778c6eb1de113e637784f889fb1bbc27e44f58dde13d227bc6ef09ed13ee37784fa8acb154c2b245678aa6159a83ec04b20fd416e022907ca0971bd482d50498dea412a7f4c0451fd140362ac90489f7f182c7df4ef58df23bd27ffc23b20191cc637a87309fa31bd47e84fcf8dea3f3a151c21b05451f4602487d09f731bcc7dc45838096160a7d8c0471f613d7e30a8f8a9eb71bdc7af4f578df23d6a7a9c2191ea53b8610f8f5683f301240fc41fb809207ea0fec04903f90806024820087cb012c1f243e980960fa21f1c04b07c50f8602583e087cf012c1f3473380963b82397c6f50e5d1cb637a872c8e571bd439547138dea1cca0ffc04903fd076e01b81da8a171bdc28545098dee14221b2c6f906c9143e37b850e8a0f1bdc283450d8dee14322aec6f71ffd156e3798712837315740dc43b98ab60ee2063c045018d16462ac85908247011c0914127808e049a092c0470249031602280c48183011406040c3808a030a057c035015d047e023811e8adf155c2b745718aae15c22c7c5590b1d16362ac858c8b1715642c541d9806e07620f0c03703c1077601b81dc83bf00dc0ef43cf80720f3a1aec6f906b90d7e37c835e86c31be41b043638df20d8a782c6eb1e0915ce2ab85728e2b1bcc38a47118de61c42387c6f30e1d420e0229082961f1bac5874fdd8dee3f72652c037194915b62fc856ca0a317fc828486190c2175a3a4c74900214226060808f210f02442f545e58bca092c124868309471284251802aa10b123428f84229dcf05d40b78087015d2026307857c8e431bb430a84610e423b9c404508381ca41f2840c23b01ca03ac15c8f2d04f941fe1d983e2a0fb0244061507b808a012415c50798c2e02e47908f69052d41de34985b30dbd41d62f881c104bd2c3e37786ed161d41ce02584d6a0e3103c2338460a0df1af4836c6950dc541ae11f837702c609fa374c497095d1b9e37386690dd141a634a84990d05419e57c83d715a931ce6b78c7705f23632638cc731762115c6384ca580ce006c0ee4bbb994e2eec22b8ca4a0cb1a5436f505384660e247ba87df0fce414a3adc6eb0eb5418e2aa86130d6a41927f7c5ed0d1608dc1c6906291173fbc445506583da15f2831c617100f1bac4035061807212aa82fc66f0dc51b862a988470f7e159417e8593064a1b8282ec68b0bda1c1e37587069ed715647b5505b8d72412a82cc6b91f451eae43587aaa0af376464f82f91c8537c60f68df08e131bac3844efd846e3bf27b5c5ad0d764122132c2650bd5225e2d6861b0c91201e3838f6b112d1f5643588068eb71d6c3ea50558de208dc1c28346a0a7228c7d45051806a00dc165823b04f93c6e2f0864c8f5f3c6c33342958c261ad40f687af052940ce8198060a09f0a741528364a09b018481980a2a097187439650498c361632429c499096115b62ab856c900b214c43f88048adb1a4c2d9856c909b21ac4265047939a41161ca8a5ca087183c2bd476190ee1d840305041909621fc447482390ee208c276503f96721b8a81ec81f0f0722143c14b3982862ce2437c88d10de199a81dc5131f39)) (q (ReplayFast.packedGroup 6 0x50410e833e8f4f1fe43d345698ad2110c1e745818b020f8a91ec5dd0bd2113a314c6350c5217aa02ec05f00ba0164818d03109d1488e20485fd244548ee2fc85bca4730ea41de5237808600fc68952358c421c4a919c3bd0fe21dc2006c00d03dd48c620283e6a45f106c2ae522d8cd248ae33a84aca45317642ef844ea44f1fc43c052258bb617a413d4447887e111c2f552238ad20f3a8fcc0df23f104160828682a44303d4084521f8362077290ec76d0139486e8e48108a43303dc0845217899e0f823c2c87d0f0a48563bc81088f371e8c3cd4773968e1dca909d1c9013d48465768ab90a2e2c02907c10b23aa046a906c2e90055482e04280df01851c6e7758f190e35482632d8663240f3e1c902cf03068d480e11f90d106ee0b94175827f0502480611081dca3ff1a8418783130446076a8b4c51322d147f60768f2e9fbf00e47ef46f38df21bcc8fdd03914ae285c1b48a8ea3f3021405751f7942a0db454651f58d52138c25f51f38d42137425751f18b7e3e1a8f7d0410ac511e632f834688e711cc02d8478902720f440951ed8ebe20f42d351eb82820d028f4c6ad1f523e4443b51e78cee1a0426c4fb588023ed28f2c6ad1f52434c425889ca3c706a40e151e184d6076a3ebc38b046e3c8c3eb834aa3bf1ac48c247e78fce1eda8eec5f50e150b7616e81bd0605476e0fe82b8a3b304fc09251d781c203128eac7790f09474e30b8f8697d7060c5f551d18f860bfa8e7c245231d47361cc82451f4619dc1b251cb8d0a1c228e4c76f0ef9471e1228364a3873f5c8e151c58d4a1c728e1c82509d5028680f80a0a38317cc38551bf81fe048a8dec65d0b9a13d28ddc2d9063d46e611f837706b946de4508893236b1c7c38e85bf0ca61c128d9c117063d3bb611b8eeca3631a8434151a9906a20cc7fd88a1235146be0e0868f0ac946b61ca8858a35717541a751a9871e1c7c38e85cf0cbe0d3a8d3c397234546961b5887ea347185c38f51a1871608dc76f519f847609fa8cec23b0575466e0c7829701b60fbc10382c7025a1eea8ccc14b0699465e0e082fca32b1ae436f51938c4a0e64389519183ae0c4a8c6c37505ca44648c6518f86ea3d5a8c6c37522d5462e17285e51ead4626209861908c5461e2088ff28baf02e420782970eb2175a8c2c7050f661c728c1c5e506c546062ac86c30d0545fe34f8f0ea2fb174427a51718d1a17d48b8517b8bea1c1214ac0b9052945e635d8590a2df0b64346916e9e431854790517783ae0c2a861c5f3218545d60eb856ea2e71b0c2c647cd8f9a0c728b8c36f0e1945be2aa86b510e145b623b901509d545ae172835ea2d3210c38e4fe78c323f9a8b3c6a1095d432686490aea2cb092c1b0516382ee0c7a864d0c9098145860a5834f0baa3fca8afc2c122b145763468708a2b708cc1b68ff8a2b302e430c8292a2af170438251558ece22227eccfd9032d454e3b087749fcb0b7c7f2515183da38028a7c0b90c3241c28a6c6852151452e2f4827ea293045c35b8fd4a28f104c05c861908c1451616f8348a28708740ff4ff182be05741ad8ff0a2831a84256513f8d3a10041e7513d895a12ac89dc69d079d44e624b84aca26f3db427c513582860d02899c6a105ce072c1895131815a05d2897c2e5061d43461bb90d0a25b04fc08f511d8c2a3edc233911d20e144ae0eb86050ae544a60ad8f96a24f106c881512582b63c32891c23305b60d32890c60906fe1c5288fc355073d44760c0853ea2370b94341511986c609141d151178d4a1a1477b51158bda1a2c3825113811e031a888c23f1ead443e124910d84961372885c1cb04f544260a18076a20f106c28350a38b56428a882c6bf0c421caa881c60b015a113a77bcef709ea17142e687050f661c62880c7e7101d20fe420883f0eaa3bac87fc7050b7e1c6287eceeb09ea173438c50fb909a158a87cc83d0b4143de3d98706a1eb06c40ec50f382b61432877c2db06d643ba878c3ad07c1423e28b90a908ce423c4494fe185ce3f82877c7071fee0d22876c1a50aa143ae0bb8d06a1d3047c00f80c69b5b36cc6d6845717f1439e10f81f8a1cb224c38250e3877a1fc403050e18d0e158a427c84f10f1437e6dc8dad0972334286ec86f1135436e04680c0a1b31d5443d50d781fe43560a0811ea1131a4484450d38d0e165436750d1847e0d8a867c37506c543361138338a197104c248885110ae3e647fe881d09fa118c0c184c4a193206c41747bb8f761d7a863c20b0ec13a76122835c9b6f430c27c4d1f9b6e347c0bf8e9ca18b023406350a38c06428a162c75f0f760b12861cf6d0e19430610b8209101142fe24c90bd879a12a285dc11d0f061d4a85cc69d1e1d42de1e684970d3a12a27e2c6031f8942d60468fe8a167023406150b18d721caa857c511082221b2856c6251f9d42ae2889078a153145c853c5f30e094296301869d21470f3478750a189c63ae284fcff3213b3db4384489988ce226284dc6012005426634290978be6145484090959eda1c12849c0e5018942463ea8830a11f1d5c29d50898c0e1c3a840c4910a2a41e620884f4a0d32fe40bf8bd6a0bf104c27a504f81fe047a826c41109f1410e3af87bb058d3eae2f985171f5540b628e849f0a0d405e27186cca01f08dc1a74ff581c603127f3c23110b93f8e73986cb1da9) (ReplayFast.packedGroup 6 0x4d2e30d858aa69304ac9105347899e048a9a2c5f90add041e22280ae820b041c0825343885e4cfe03d933e9e0f180c783534180e201b40d3533f8196027a0f7c1a903dd4cf62a281a6a6571c942955233885648cc995428381ca030a13cc2790bba0a0a8f9c19102dd005600f8019002a00948f9533b85e2077299cc2e91e9d4856275921510414cde2b585bca66b4b1c27447d183fa1f442c553338b0a07f2998c40307c14cbe0ec92c503b94cb620283e0823304640cb5319a632042a995c0d70856027a994c0d7085e4c9e03e809e87b30fbc1ec5325845601da991c4990a194c8607381a6a63f038406140bd80f6032c05e531da49a048a98dc10926331de43ca8196a0971ce482553178f2a068246bc4990a11235646b88d500ed0d0e1158342a62b005400c80768027004c00b8076a6270ebc1e753118d7a1aec1f2530f845616f2986c13324310226044808b0bd54c2e07a877b02160bc41775309805e06843ca87970ef21d840018108a60f15ac1e752bb84324aea3b1c02f0ec54c16017813707f61d8a968c5ff25a100d601a80e700ed02861fa80d1085601ec0508476a6070ef43f587f4853b0a7415485eaa60303dc924443f81d610fc04580aea04710142c2907c8fa714d40cc902309d10cc63af87d306614b2607b8f3b826e042479d84e88993132496452ff840a06a40e352fd892e4bee34a84aea5f3123497bc5fd08a13d8e0cc8f63021143c620090f09e3f03c478f52f5854207ec01080c0a5e700cc1fb8fd6a5e321244285047a08e2a4453b838713cd411e8238389071e272a977ca87071229ba976c38f13914bae21580d701454ba617a813502154b7e17d91e281bf037c96f52e7806e00d414052e581a64b8e03e809ca5c30c4c19d52df810a030296ec85d0fb60d3296dc06d00d60d0a96cc07300ea0d0a81ec11b207a13a296bc0cb1fad04663c9878302311efe78c87bea5ab036482152d3892213da968c2d30c994b3e20383cea59b226c7808348833f1d840cf52cb862a0ada95ec0eb091945d62dc86469ecf1e8c3a94ee18596192258cc22b0671248634b87148ff305640aa802a8b471a7c8ba44cd807e13345eb45899ece13a2266c0430082310c60684cd0b0a162496586df189e24842af8ee1008230343fc8c2316322c6c0218c43099a1624965924d0b0a31642ba805300a21b2c2d18845104a4b3495e812292433b840208c0d0ff2308c0218c43099a161462c83151802248462752cb8086310c0208c0d099a161462c8ee10d2a1a743fc8315184630049658c4ea58b181478744cd808230340218c4316362c6496281fd004a06d496792c3099a048a967c0431886010460692c5189e3cb46008ee10d2a1a743fc8c232596316420285bca5971a54490c6cb12414b160208c0d1e5a30046278041181a0874611821f18b23b8436586e71243248417c8bbc9dc3010c6218ee1099e315a770c041181a010c6218ee1258a05042668c23189e16143658c58a58b4b2c3508041181a010c6218b1b16324b12770cee112e14af60278053027e2fe462792bd09d93b8696586a105e2010460680431886000c0278b1b16321b145de810b0f0220a49668ee1258a050437352cd809e014c25a84eb189d4b2e0218c43080201cc35084af092e4b2624e8122a58f1fbc41252c58246009c926858907c94b0e26584d30d05067e3cb819ea583493409344cd80e601c426652bf843a07f295ec041181a010c6218b1b163214c429c8c4918ae100c90b84cf1e920f9c01380290b0a161c091807100d607e424685fd0c920a6441e52bb835a07628fac49123e94ae6175824906b9439e2c890e70b1545962b982251e1d1b66305828082bf057c8b246d58daa1b6434152b78bfa121c073844ea56b038486d483d8c7a18c42f545a58b4a20f43bf52b38836142a958c49109f9495e92b8878a55f186c2d68646a55b156436191b1892e46c2328c6af09221942861d0810a2a430a955d0f70e314a9624892a48ca3144c77b464f8ca2176432752a98bfa120c3234efd8aaa3bf25f4c18917d14a9e09f81228a031a042808ee306c93db67b684faa54b144c951c7051eda417a86cc6a90a26138c38290d90d991d9e16c86b70ecd4a862918712a53f100c1f3529d8282049294dc49f09a94a662808f96a05f1d848175297881e117294ac2f30ac9483611e824124193c1e34e8f06a52714747ad529184420b52947c51d220d4a3606a928b858602745a387b4909f1b34427857aa5133e1c2e78346a50f1b0c2c552858b52186c32352838c3a3f3a432c85d10c94a0628f872aa4ff08940f0527d85b21d9a93dc67509361b7c93cc409079d49de289905f24eb20cc449870aa4e708cc1a35271879a15b2937c593214949b60d681f8a21b1a04925910d06c549ae20d841f079d49a60eb860504f5499e1e684aaa4cb212443d50fba1f62202931c0ef034d49867758f86a4bf0ba4187525d850609fc0e582410055496e24c9140a4b319d437252579dd61c6292ac68d06d61c1a846c3bb2119494e0ad8fdc9db715e476d525182b6493e24f8f0ca2eb18148ba518b8df2462a926c10302021a0a229c0f50215113622985db0899492e175824906c549261f683a90212489c1de52478af207c2922c02100520f3c057869d24870734920c6050add48fe222848c8ff3))) (q (q (ReplayFast.packedGroup 6 0xc1c34154658c3a1c4aa31c5e90a1900de01b8312a543189436092a0a8c3224c853545f8bf61c52a2ec14b235213da2bfc1ed0afd516e4388f9922f948263769208a8b3056c9595261a4c2222279fc6f70c3e3cfaa2bcf1520bd4a263ec9288a413482433388711ff64a2644e9288a413174c904538fa71e21faa2ac61f1f8d4ea630f93a8a8a7136426b84a107c5514637a86251f8d513e36085230e5d513637a86251e7d512e0ad8ee29f9f148c7e754498b52192aa23c37b2881511617283752871510e6198d0102fa367aa20c2cb287f08ec7de4f8d86f60b9411f8f8d10ce072c9c9543da796439aa1dc01f00d602baa1cc3991d3949f6355927ca86f18842c54039807200dc2b954358d821352a19c0e11e8d129e2538f0ca863120c893542f835a09f2a16c483285717f4a14c41b089d509e0ad8245219d50962aa861108262172a11c61f074550869b386828ed31d243b4541f848a0d941b082eb05da0d5c2ef8421083e4f24024802aa4b319bc92c50cf85ca433aa0ec3fd0ec1506e35d858aa83319c433b86e4a82f103c42e541583063142a09c61910b95046024804b0b21503e03a81faa81b407c23a540b86ee44a2a04c37522514a6e360929aa80f056c94954058eda4b929e1c6b30aaa104c1eb93c30ec9500e42a8efca8031554308885ca7ff127c34153fd8c22217a5c7c5d506952e365c7842917194fee8fc816ca7630b9c9d853f98c421afc2c653f78de220bc41a88711ff6174c1a753f587ae432c77e53f38a3e1fe29f8c0a502e14fbe1bd81a322614ec611e93b0a7db482c0b85191804e0582082c10502c11a7e34f91909723397c2158b909e7b17f479e53eb8d8640329f4c0b9183d4f9e038806b05a94f9607480aea7c717dc42e53e1844e0b529efc3af08454f7667d817d18554e566c6939519dd4f6e69c817917f544461b99110a7b301b40358340a7af0e649eac24506c14f4e284850b0d0217a41b14449888211242f551c78732471a9e8c5d90bbe112a9e7c227068136560ba80e91dcd33e66148d9502fa33e288cd11906bd4f362c981bb0add4f2e02583df00553f267e485e90a150d5e34083570a194f2615b8fe9057d4f1e01180c2a78b18441eb90cb0afd4f0e40e84c4a2cb15cc8b281d8a78317fc326510b847a442a9dfc2451ead4ef616f814b09221ebc8a250ad8a4242b29ddc5ed0d1615929dcc5ff090602b4433844f03963e523fcd3b70ff2142428584a7084200aa9dbc4a5083e141a9dac41b015a182c22851378822145489b9114a7674b8418643b580520ed49cb53b1839606e2846c2e521a1121624180ad247a1134846886688ff121423f4ff98e0e3fdc7fc53af8bfe4eb611f827aa5bb1bc496e47cd83da1f342ca9062a757187c11d82cb0bfe0adc18a827aa75308ec2ff85ea8967052c38f871d0b9e173432e84b2a74f1c1c3d991aca74b3c143d991a6a51f127c94752018c161b64900827e9b6f104428a8db6a1ef43dc7c3502b891240aa9d1d2551fee4692939c2db06d249ca9d0c3290d561b3a2ebc6190bad4c2e095930aa61304cc98451838df2460a7f8c6f91fe14cd61fb93348fa704ec3e95215826e48527b1c1331ec5179637c85e49edf10447b74ef38de23bca3efc6b10fbd4b1e1f892c6a69f1a949a752098b9248229ccc2df27314e5e3109396a6ef0ffc9bb536f880e4dba80ec04720394b7e10292dea5eb038c97a539f8266042291cc3f124714df60988452a48f082c92350d38d4e434a99bc73b23294cce1129336a60f08949be4569881615a204bc41d012d4a162049306a42f087c99951e3840a478a2c0c4050b013bf63088efca3c317e494250c18806485a85fc22123c1428e35690c08d271a4c85150898d3a42fa404c6ad101121f6095887c90ef1ab443b48638c3a218a42dc6f110b51d063a09088a73b1d0c15e526d843249b2266c03d099948d635f9234a2571a7c895539b8c0e3ba283ec40320f9160e20085829ea700dc7a947df87121f7c7ba539984660e241a353978d7e439a9cac17d183d4d9e1749366a7273e54804815306c53da67b49158a7230b2c8cf538f9ff6225438453618d724d829c6c5bf0b8e481a9c5c3cf004602ba963c131075212e41df92c709d515c634e8570a713181c38a533788124cda8bfc1d922fe076a9c3c07500de187c16a5385835207129c1c6930add4e0612382b1210d4dfe07290b2a6fb15ac0ee537b81ee04dc08453798bfe192a9bbc13d0d9613b29bac0330fda1d8400383bca5f33d2497c4f619ec2068241cc76f10714dce212848ca6e317642f0827aa6df00e4075844500ee00741e747b98f721e62083c0eb020d4db60728f469e3f08a478f536b812a024c2f553698d3a4d1289fc497227d4d9e173802aa6cb00a40ed53638bfa17aa89fd22d095a12ac89f84da82bb057401544378be6104428a8436a03b04fc80e5335a66a0ef29b0c7391fa1446e37c911a9f1b43447a2815702a63e329afc40f086d400e20183e2857b17ec80142b5857a178415a49218c0224829aec50b0a1a127c296535b989612e461f5353827e4d4c09184a70a0d4d660e681b8a6af22444268566a6a34d440c5535581c242ca9a9c13f099246fc28653518f1e2282618c0b9072e30c29a7c6852555025e0548241012d2ce611b8b38a69b312c76184571d69) (ReplayFast.packedGroup 6 0x29623e2c4110a2210e22b2c5950aca434a304c5fd0c910dfe1bf86091dd1139e2f881c105fa1f143e3884d0f56220c8d7907504c21b442cf859d01aa139c16254f18b524292a77c699227149962f88595235e4994869517d8faa453a0cec2df033a4152283c51f0a0e1c3c8be86690bbe4a02283c51f0bb2176c94086750a0d53b61c289c6a9d7177c28354e99ffa1f72a73c32914b150de35f9436a97300e457a94b914315396241864ca9c71eb414b515b8bea456aa70c1171a0d536630e92a88ab70df42ad54c58e6e426aa61cf9910d9130e021803f098553061c3834ea95f01ac24654a188ce4d7aa47c5db0e294eae420853aa7433fdc82a4861881e2182907c73d241d4e660f18322a58b0ca4511505585be4152828c5ff275208ec82882cb20f6192432694af2449483e2909282a40f03d49074565a4ca15928bbc2cb26f100e68028039240e1ebe2fd8ee88237147424f94a10e2900e61c486ab05be0d1408d9399298200e481c86850de245dc508925b141a53149338a068073046c342889b1e02227490383890d560b7c37880390f5e53149629177156202b40b98145069e174ca5e887109222b3a962c6ab07121a14a62803927320dac44f884d240e294452385ed29aa121452747af823600e435582df0de21ebc8bb925b15b545de34294d88f5f046c01c939906d61aac44f92070e2e0d145288a4d0aa617b424c87af14460e7c9d54039a7320dac342920707121aac34e860500724b14192917712264e84a628a471e0e0f3405690bd039a114420e84dca743481c355838927320dac962832522ee536c52652c58d3a1a1444e884b0d9e164c2d190a5148e17cca618a4d235712642564b39875a0f3a08dc11b29c2226c1c482df15aa12440e2814b13c907167808f992355053634e92c4823712d4a70948f023652f452b411b91363c0444e884b0f961f0c1c486ab05be0ca4344927327420c7c18e86d107fe082c09884e9104e207c41087830ef24d2418081c5167246840a6811aa91f52f436287170a621d1c1c4948f0e2e0d141cf54e195c2538444e87cb07121aac16f8ad513ca045c18f832924b6295aa70cae10e2e0d14a72839d07121b14a71874729c24a4aa72c89d0f96127c1c487170d561b1416f8345073e538c3a3851d297a40b430f947d0bd24f240f1831d0652295aa71d4bd291d53860a28b391471537e7378e630a6e3642770c5ff0c3e3b82a47c6c50676523c52b54dd84b24a32a6dc49929a14a5e2339296a893186ca2454d98aa6227443894d7891e450285ec69d217953562899184a07b04c481e54d3808200fc19154d18d3a12b2a67c3c9095546ae8d584fca99b06b498354178be6505aa65c5530bde1a6aa64c68905f90f761ee92bca98f05147ee54c58be6530e28a91848f5f08dc34d840d0f5d53061b693988d371bc430b823710b9156e34d855aa9731a1c16f8329038249cc1b494970fb152d634493a0a8af515c9c652898456193a904c3bb0961159634385ef0ac9481e1b39209273252d490394b914ad481e1b3838905be1aac944884b0f961f0c90383290d124e8417f82fd063e0c7410581c50efe4d220e2c1a90389422e2c184da8967422c78184b2a96b0d9c9cc9209296952fe11d861f05960adaa5ec497228152ee7fd88a30fba20cc2488f870b9a13f2a5cc37b142d52de30f82b8a7331aac3428f74a41348243449398a4130d9c1c482df0d5648247d7c48f1f5d4e669cc837d06fe27e29ccc36727323fec4519004838b1e943d081f121a60712a5ac2330fbe1854563538d8c2a3e1a7bac2df07124e343838f7521ed52ce11d82b8a9631b0c311858c84db098c13685eaa95f089481554ad8c36163aa55d0f10b1d162e2d786c30c360f742c54b398c2e2ce2a54c0a7083a113a1e2c6031f2a0f1401554a78d861362a52c0b918690f161e2844aa31302e48c451bb865246eaa51c23f05a943de9c690f69eeb22242e78f191ee93fc62818ff0a50f188c94354a18cd213628bed17d0e1d527e30d86c30b52162aa4ec101024d526e2ff8648a90f521c1a3515b86da456ca43cff70e19498630d9486a3e347c42e085c924c21c12a4cc14510b5129e0938fb1094d525e3e182fc8baf0e442aa85d6a3a34744447517d8cde141a3d7c38905be14340a287af0e39218e3348862833b07b43ec87cb0639066e447888910e220ac8be40578336015c0ce5495a4164dfc22754878bf2521aa49c40b0919175e0f685d6a92308ec934529b8a464a6a9f1c6f104663b7e20793e28f5f3c0c1a745d18baa17443d78edea91f0ca472851f18dd621bc438889b111e47c293ed27d111152361c382df02964fdaa2dc6ef0e322274a2d889aa9170e3c9395207871a185c11b9206905f21c441784f4a913185455f54878b521922a42c619081e217aa09c4132825520e06d82171fb152062f0827e9e1f17e4787547f8bfe09f28f8d1f10e0951f60ac84210a1d51ee30a8718a8f317fc13f53fd8aaa4ff2a3bc595235d4e3e1b5938ea2ab0b6c8aa92549ddb052c7928eeca8eb05bc0ba808702c14bd610d92f49ddb0e2c776547382b64342a38d20b057151be302823b0c3e0b2c326864904fe16d495e546d9d063a2c3658e42a5cf17a420f842125ce00aaa27c6c10d053d0ea278f431f9d51ae2fd87350e1d51a60dd82fca8cf)) (q (ReplayFast.packedGroup 6 0xd9c1b154e791224452a72c0f7263304cc98c54c99136469a7bac6b11ee93bce4158f191de552e630f8f3ca92f18dc2f554718c3a4a02a34c66f0cd2147ca759280a8c317f4a2a544ba7ce4002a0fc0e101814fbe0398122a77316cc32753a18d7241da992c18118a549f635e86e4a48f1a64258524587864ed284ac5f30a22197432990952155484628891b79f1246dc38e88330cba42aa80dc5ff203504169b58104a40747249a450e589c63b4a7c7c8431f1e45a438f88330ca616fc87251b384b22eaa897c01f024543ee07f808d02c13f0622b8d1a9f0b120c2264f3988164c92772cc5702fa34a2387c5fb0e7e1c3a597c74520ed25f635287188f4b1a742b742ef8a2644520dbc1b705dd1e2632b87048ea301ec05d474f824a047c35e924c8e1f1a443874667a1a6165487d4357877612aa0dfc2ed06c906f62fe864b0c92120c3a340fd81fa2c040ce8fdb1521057ea258ee481fb067454880fd15c6056c362918d0676539c07e8ae31592067454881bd02be28ea0dec9e7033a2a4407e8ae302b63e144be86ab284e296416c81bf111e1f2ca0f81bd0df61b149498747242239ba0dfc0fd15c60674548942714b226044be940b1e0a28620decad7070646ca0afc9e702b60a1405c83911f820e8c60a824b0122057c1ab836481fb2b247c28ab9081e17cc375819d15221b1428a86670676539c52c80fd1476279c1c88fc10746055c77a8b2f14323f9c448917081fb199c52c82d929ce3e1455c85150be62b24342897f12f6067454882851e720d9c1bb870d1432223c3e182ff05fa06fc0de80fd13cd07c63a78789029d03f634285f30a2a1c34447884b0f9622443ea840f0dd61aac6db819b01fa0524249874f0ea21df43d28109269204dc18f83210da6061c0f88577248e118a79cc66729ce1b1419d84ef0df63ce43a3852b1ce53ce60ce8a91048a199c52c94e70d8a0cec7c28ab90a2a38f4735836f143217fc165827f275e3ce430f8f2d28e13ce616593af0bfe091413f912f24160c5479c512f8c0a188c16585a90c96150c93046679f0a2ae428a8ac9081e1a140ce8a91225e480c12290cf028a199c27c520385ca145420785f30d0a1bac51d887f14323f9c330866720bd44be7c28ab90a2a1a1444890a69f83279c51d83a3018e02e41c88c149f0b3e147e08ae29f0b3e149018a190d0a067454886c509de44bc9228a5906ea1a843e694bd1e22088c89a8175095614bc222854ca48b0b641b78f05111e1f0c17e81bb03823c1c57a4fc1833a494c5484f85833a2a447c2819d15223f0436286fb0e8e13bc90f5203930225f40ce8a9106ee44a437d86c524061d1c7e0921f8a563b62901c19d152226044be920d015a182c901815306ee08fc7de886704424ee4a20921f10fd4836305823f06ee219c05683cd039a4e4c228512f864a1f34a73512b8d420c4a7e0c6fb15da48442898f85a4a62b8a441d17106de0704a4b888e90ff0e8c8dc47cd86ea1f1e350912e8ccf20cca3045c38922417a2e0d3bb208244522cec3f707f610da1eec5fd29c9067601c83dd033a1a1451d85c10b3a28642fa836d27421c1a2e0c38500721a1416f86ab291e29649d185ed0b8617cc57a848f217a2ae22cec6a106f616741928fc1061d16760ce803912fa26041408af50bda154c35083dd14760e1434286fb068a0e7416f86f10d561f3457d859d0d9e220443d884d10de158c24792088b3b186c4be898105022bd41bd86a105e225fc36285930b3e16742e082d105a6199c9e79135025205043e38aed0e8e3a7c2718ca31b4a341c903819509cd1f1e039837b0d424fbc0ba84ad0956029492284dc8ccf0c2c187926d0cee40322e0c5ff0c924de43a38483091212b4255849b079d0a061bd912b05021a7c1e3920c89cf03d43b1419d87ba00e416f86ab160228ec34c837f070a53cca2f94e714b20d9c43f94b9033a1f6457d87c30b523e140dd94c887bb00e4273868529f6523c441803929f62964273948f29ce1a1416f86f10d5617fc1ee8ad70f8e1a742e086670922536c57145c18aaa170457d87070b52223ca34856e8f8f53ec1a294f687bb00e424b83dd29a22bd22e9c69d22710f762e984b5059608ec2ff803929f62964273948f29ce1a1430f82df0d56417444787c310960bf417f94b50da2434c0dd80f90b260ffc79d8afb04fa4de49438531015a0f722e9c0390bfe53ec52c84e7291e539c34282df0de21aac93e8af50d3a199c2e985c10f8d49f6342855324fa4172a7dc03909ce1a14a7e888306f653eaa7ec36706da2864a7dc97d130217fc165910b047609fc05284dd2281220e50c85f504661f1a273c28500720b7c3558b010d324e741bf94f315da517c50c94e714b20d9c119868909ce220c57a8ad709c61b44440887b10aa1f0417e81bb1f0a164c2d48afb1dfa2b22a7cc41110b953de165823b0bfe187c1cf94bf233a0c54905827ca9e70df43d747c79ff2279a333c6890cce21bc3e3887b29e551a63e19468a9eb0df449054f385fa4f34367548f86d62962259c38f096551de2f89476a8ab1be4a2a4f3d8dee3cf2a24c5f928914cde357938ca35f17c48d750758d2a4cda283c7370a0d3b961bc815b06c619c4a478ee49fc319c47f04883807253bc58042818c0a0dec89581d705021a7c1e380a526cd139e4bf897b09ce) (ReplayFast.packedGroup 6 0x1a3c8cb55a39b86096c5c055738d423c42388c5fb0d221cfc388541b8d5e4aaaa07c61b2835201e1b68806a81b0e348d2528b85b2342a91bcf191dd60e3c23c50f7807e139a86cc6bb0b5a1b7a85dc68b2151409e34a87450dbd408e19482d905f936de01f90ba8f6725f43d9914c8b8307042e04d278c2a4aaa2b9c5f90ae5342e2a990268bab138c35486d089ef3fcc2ea84f699c717cc6db4cdb83063332661c6690cea12c2648c681095d2fae6988beb19852ce609c8c90963f1a1486c49878bea55ca3b9c07b01961dcc3a848ed871e0b6c1b590f691c7012402285e90bbe0afa2b0d33f08ae50320ffc1ff0bfa07fc91b85f9204623b468c804119b64a2c0ff85f91ea6335458f8b690856238c4c382570ac2338c31b8d2691db010466d928b03fe17e47a98cd5163e2da491b84030c7a18d459c8ce31a4e342c12b856111d94a2e2ff81fe963f2c7c01e80df17a52c7e0208cdb281e3cb466a803d17a60a84671828503fe176c000804d00a22c8458f93a90bfa47e45b482572515503e0208cdb007a2f4c1508ce303fe176c91b8b21163e161469393a90bfa17e47a991f919aa2da412b88ed0ac2408e685858788022ce20ffc03d17a6010466d923716422c7ca0780e301ca07fc15582b10bd6408c32541ff807a2f4ca0780e501c601b40208cdb246e07fc2c385850c95503e01e8bd30082336c91b8b212b4603040118021011e02447aa940f07c5568e01e8bd30082336c5908b1f2702030a96bc02d007a4b5a161c2870585568651d959f871e28a208cc177025a04621a7c6b105be0d3a02bc7790f2a015aaaecb470ef2557404f559d81b206828e4d1c9264d566e1f78fd6ab330fcc7eb5317821e1de498b50db81c6436aacbc0090ec556562128474a02b03dc3b1447587f611d480a84e88b1312e42c45593829644da333c6870ccd0216042808d02e540f607d81852079481e095920685130a2416244e78256139aac8c13f034d1c361b6870cab1f0c64495558d8d161942581c13f237d1dce3b9809c95272c0c549814b13d9562e023804b09b5562603e80d50139561e03d809ca1b70a9486d5585885e028aac1c0c90185560614283a2aaff0a947fa557d8082082c3ae557b84b6478aabccadb03822832abbc04500920afaabac257251955ce1199486aae301cc03a8340aadf01cc03a8338a6af17b4345935722291c5638a8746aadb03f457f438595220e1453b556b960255a6a478a90aacf03bc32641fb843e07eaab2c21301b20b1aab1cafb07ae2b22ab0c2db06d60bf2aafc22103b54f0e24893c28cdb19f433684acaabb00249cf4dd585ea0be46ea555b85b20c728c5c5dd0bc2192201bc6a1006e462aaacc41108262aa2aabcdbd1da614e476555558a6e3b1e29a8ec6a3a3474438655539132201477e55518d721cec94051178922445aaa7c5b90b7601da75dcec918a2115c75d554d9d9a3afc22b8c5689bf1b0424f84deaa97119c9d5c513275655267cc8755215636be32b953e92fb18544be46218c421afca084da982fa36a422b8daeaa8f115c5e8541b8b5a506aa81c5f52a0520e604f88390a31137e023804b09bd105620a84fcaa8b12e4694554382b63bd2793c141237d2e3e5c78f26a9771abca5d55419056198482f553f8a2a429a7f2c3871fc954f63469096aa7705e461a434f892252ec0e2834f1136173c7c348099f523e4440455398d5e3e1aa10c6590e0d3df63598f7c8bc71a8437b85e308425082a7bc5f529ed3e862a985ed1f4241723adc75b069948162b3883b111e41726fcc2371bf1201e40395390cb24812a9ccf870ca6201a9b6c5150e191d962a985ef081e1d926c9c22503b5156630d85590bf24db4a244cf585d609241b24c25984a364c0be8cf4aa6f17e495c94551d3a0ebc338916486271a84189830f044644d2a9accfd02fa30b2a99cc1302fa339aa98c3c709613df63088f7c9def12443578ef6aa5f104c27c4df1872237c29ffc6f727fd54b61c78f8681fb03f453b552b8e7a3f42a94c5270e55549e1e891f4a9b31cf4a6c4cc997e206246645525817228e23cec77b0e9a013c085420d984633cc0be8d908387083416187b70f3a1d8400281c28fb71bc43ed55238e7a41227e9c61d1fa554862ca8efc89ef052c8cc866509ed547e248814b09f93e063058f80aa37546c27e54e790ba539aa8ec36d10e63fdc82e47db8296104ca8087db1062547c8d048618aa617bc43090709e470e2c0a584130f1a3c8c3ed88312a39547e33284fc9e47064c05c861908260e2c11b86f10f621f54a829159052e451c103846b25a91e360a584131e461e347cc8f012a3b13f4332900e909f1aa41eb8611109d546e41a8791031d405e3549016aa330db450c50e78c36439aa82c5532a094e462ff93908663064c0ca8330aa2f17f424195158836112aa89c6470c9203c424655118bd2112aa87c59510ed54361c6839314b9542e34d889e909f1654427550984c2035412f5507841e4eea87ec82b21f954162f88fe6a8c7056ca3190ce9ecf3e248d641f39ece07ca70dc7b30e3d37e61c5834a9853386c61482871bf1540e118833c88f31c7c38e85cf08f1540611b9412a7ef4fdc27e54718e7a51c2a7fc4830aa153f60378073034d4dc62ff93710c9953ee337866909a953de119836d1ff14fd635993f4a9d7)))) (q (q (q (ReplayFast.packedGroup 6 0x3aecadd852c88672304034801d079e145c92388d283eb0cfc05a88cb0c02234c2f6868b1192106c2b7804b009217f422583bb093248bc29695c7119e25f444f884d0ac6164c2ca94ad119902d64b2856f067e232402580490036019c05a846d08d607d420d935d0c0e10cc28d87a708ae35d489381db1ada0814025803b008a139c63847a7828a056c49d838f26a23eda28dc9650ade02d4464833f03ea106c9ae8607086611ac2368537032605f40248045181600ec00d8067224e076c5ff8031040a3f5c3be9349177110ce21985370a35181e0b1942a8a37012c02280471782115c66244338096011402395471a2102d60fa833f0ade02d4464841b26ba056c89381450c02011c21985fd2852112c0b183bb0a82146c4dd88ef1e9a251228dc51b1292270401c89348a8306040c48cc68a3717b4345804b00923edc44f884d0ac6164ca56854111e6165447844338932441cae3852c816b15bc30380b5067e232400e804500d2311c296849f086630e41e78f0d0bfa50a45db8145008a011c5e68049180e13bc00d8067224a449c0b381632692076c6138bef0efa1e045fe817f0f3e1f9417d92df0a364bfc2a0d51d127510ce0228047179a012c61e80b5176e0b0e07a812b249107d64a780b592ca15bc30a833f0dda23240258049003a0114034842508ce103c1e78607016a41c46238c3d180e2c5461c88030faa14b421983a907da0cf444f84b503563c848d38feb07b61e9c0fa40b588ce181c28b842500c6012c024803b002e011c05a854119b234346848033086a0fb45b280af049e5704663819302f232e40b382c319c209cc77489788587081c3dd82c28a83119c3038517084a1854032806302fa06247db889f11421f543ab92970a8212e44c588db19f210d40d38da691b7018c00b88da99f3019403181a716e5262eadd89a8922b19a433784da8c0f01140238cf88adf0cfc4b288c9003a01a446189950ade266c30083cf0c0d236e1bf80ae8c0f126492346019192106c303935d2852059c9cd456f8c02226c3aa90bb130612647ee8145224a449c49f88e7071e547219fc965119215bc84d833f1186245c346860111361d548548f051306449c4734601a35a24a219fd09b12ca15bc464912111b62454346833f0a6614dc300849f1f8a571c4c586a512fa227442586d10652249a300c06500c614b4300433f91b6518c4b2806500c60cfc29695bf034e36c219fc56f1192426c89089150d1a518c30a8065008e019c24f8fc52b8e262c352897d11da227c49e87d502b64d7419f8927081a0ca42308ceb093e012c02381891f6e226c3aa84db0cee3c147e295c528e6239246dd4632242426c2b788c91d76236c2964cf99a2e36a462248db91b624567e2891491b7253c24f8045008e180ca148f0d224e056c0b3816319f20dbc1b588daa8c74484ae588c8a243259484d856f11920114023851708ce3aec68b8c450a5a36a445a868d215222248908eeb12fa233a6d4c06500c6012c6d4509b92ca15bc464909b28c6145cae688c311723aec29688b70072448446755cd8ade518c4b2851700ca018c0258045008e25542338d17188a36a60d38da8ab973f144605463a8c62322ae2c93d124e00e4ae3898aa8c73f144a7509b92ca232484d95c51306518c4608dab80ca018c6d555c592aa15bc4b2851711923aeca31c52d093e518a84dc8c90d2f106c0ad935c8adf15bca7a89788adf15bc34b88d3119e1cfc84d46978d2e24844bc51218096011c89046978ade25544bc837912761a5c4895121893e571234bd09b0d2e0e3c7db889b1e0249cc890873f11e515be4aa856f12f136ae75d95bf0c03069c6d5456f8c021a5c4be889d1096006c0338913224207642b785932b9352d44924fc588363f12ae3c04b008e571635e84da88d3103c23480b508c156ee24f804b008e214c33484da919314ac4c095bb119226ac4c984132b8236acae28fb711363e64ae3804b008e05f4689cd1308ae3462ae3c9ab1192012c022804717a605dc27e849109ae2682ae2c045008e570e0c0817f17a557060328063034d56ee03280632b76069c4aa8ebb1b5656f4adfc045008e14dc623817d1a3156f6463851311a556ee0328063034e25844aa8045008e3aec2888dab0a6e311c68c817d2b7623026d5c04b008a36c45fa84571b5556ee3038ee906ce0de445f84b3127556e62998db09d77012c0228ebaa12310241e685bc913342bc848889882bb4184124815cab6f06744f155b5853a3fd2ad9cf2d0d7616b477090771ea50c463508310a5b74b6c0d355b18282047c09284d1249956be12c9588a6c7420c06280c3091a023c30f93629e73418479c55ad87520fb41df5379892e1af426a48058af6201422e5109a0c219d436f888d0456442213ed23d2452113413e856b26f1558634a84aca3d7034c9935065a7764bc477e50158d7a419212fc36904660b6c0e0868f0be222444478889109a1eac3e18f191df6097ca84956106060d341fc8213026a40527e3d0610cf640247e3486985b20ca48cb474f90d247ac350874e9ec33d8497244fb8fba3fec419889509f61714385538384f209fc0d781dca4bf17e42d99382861f4184350830f24be1a047f055ab8bfa186c24095a98b5e191aad3c03308560fd487146e1a4e6070478c86e0ab4b186405c8860a32f) (ReplayFast.packedGroup 6 0x1bac8aa4cdb82f2336a0dac1b503f9329e07a930496f7038c03b4b5f96be2dec6f082f9194e10bc6554de19cd610bc7304b7b9bc210bc6f34b5f96be2e4c17c8b7a843f012410f8076a6b306c40ef46e185b60da43705351a5fa161c9bc52f181721c82974c5dd0bb255da973c6b106394b7e65d817d17c54b6e15690830bd51bf6208851109f113d62e286570dfa13d2960c68d06d63dd264ccdd31c6a0be464c5299871e052c7c75297883e1084015527b85ce076a4b7c74512de43b48a08ff1066e223293ac14511ad497606380c5004201b40fc45e3883e178a445c53f11161c2a92ac66d0d0546f68de9140a48f01ac19c457f8c2615fa90ec3290d561b42906cf53232a3cb2188c22504560c428edc5f324ea42ba8e9d11515b546f61ba8f06a36b0b6c68551958b523c3a8c1c0a502e51e7618481d8800f08f49ac4005800e001400180010f3a4872887d4d1079d20be07a92e88b9b035c99344e786d6139a2e4c5cd0b9220ba886d50d144a0e24514510781f6060c0a85065809206b43fc471f94f21c7438f88332379418610b95069f170e348e94f7f84420c3253cca791142224c28991b494f33dfc4508fb710b229e27bfc8a1238a1c3c7db8ac49edb1044a9f85151ed937a62098619176d377e04480ae92df409c34fc67522810dce1b982e50d3d257637794f8929716cc3234849a20e25bc424895c91771af459748499bbe252c277896b1176255c85b884912ce1cec455897b108e1ab4775947b12a122ee6f4889d1f1625ec83a8951221a22ea424c69512d6125c85b901520de12a42c9822b079221226f4c83b1efe22ac4b390a50b26443a6efc515082222b43fd87ff105622446ef890f0d1a54fa6efd141091e13d2456c5f320c922ae0188033114b17b483048498e8a43b401894ff034601dc45288f1115a21244554dc19bd2377c2bc8dc09f17183c7c551758d2a1cec35c86e2a25316cc2d1495d92de446c4ae512184460ce288dc695235543b624590eca21f3bf44a8510d8b26262a883c9750e1e25ba7c8cefd1f223d7a84dc68d2185331e1c98cc6a0cb00b401984110a2a10ea820c5ed20ba4104832508da29a3fb48a75069a2ea08a46ba5065806200cc830c68b0acd40fe01481af08920f3a815ca7f06d6291a3a7c1410e9d407606a820720665622804d2df05f61e7c3be84529fe34184aa745e3a0c2178a0afd06102bd3f86830920c850341841404fc5a0c250f21e2d06107893e868308ff09f2f4184a054f95a0c250227c6d0611f193e4e83093f29efb41849e54d95a0c2365223fd06108fd1fe683087f89eef41848154f61a0c240727a6d06127253cde83093669e6741848944f1fa0c23c7a280d0610a013cc6830925c9e2341848874f07a0c24432773d06125313b8e8309182894741842514e1ba0c23f822f2d0610bc936a68308ee69b4f41847c94d75a0c240fa43ad06110e935b683090089a2f41847714d11a0c23dda686d0611f2d34268308f9489bb418426e4949a0c23cda015d061005501de83080768b1304c42c448cb82ca232c07380ed01de0384670894907460e7c9c8835b2ae60ae47a994491e59252667088cb01da03bc070806d00de1ce432792d10c9a16b42ee8d092ae625241cd82e723b5342667087390c9a17f432793a11b2600a44d6c3cf0955232e3508165119626b439c9194935b059446586a1073e1f1c7978745245a1b7a465d0610d42232caa783371e9e1f1c33b839f0e721b8a465cce10e2216cc2d685930036005c00c8065034e058c3a28d090376364c9c883a3135a483c46688d31196230c83288c49a1355cc4a4839f02c219dc94049ad80ca069c00d87110b6616b42dd85b90b260e0c0a2839b074655cc0ad920f0376364c2ff906b058233e44d688fd125226544cb906325e24eea4d6c9ad134a24ac14a88fe935b019442489331362241c08b8413092202e4a8d48499dfa262c42889ad10924eea67cc9b31352266c4c589be998f07b46634b4d84b209545a64ce18c3a508a66cc0950845221637a944e856f091437c93c9057e0adc04680910c76221433f95b4998f3df47c8933699730a1484987e48d1f154c34782d910dd19f633e86750cf219bc96044518d4211442564c718b8e173c70d8704987b41a40c4818119a11e76017879c987318449e1460180861802613d5b324d9302e0a192da980f034c7b04bff81a6557208cc0fb023100de172803697fb1baca814bb78dd63e823c6c38b0f19213e343884e96cb1bbca8048838d1a220a0aec09302b92c561cb959e8e1b17d438649c18c2a54b24c5c61127e925263508f3288a704ac22941ef840a07ba20ac49308291d46065875091e71a8488d430d8d420c32478c4972b8d07fe01f81fe89bf148c26f48ef8de24ef20cdc6ef0335236e3508f3091931baca0b47e5872e52923ddc68d271d1e9e2ed92e68c0f1bbca09409f8cde49ea005c42b26ea1db404f80010016569a300c0db2b3515be2b789e48a37146c6df456f939a0db44e2451b9d4a060462b44e78eaa3c0416d92550b8e0d1a228d061211a0dcc35081571e22072c26e40a98c0a1a741e68f07039a12c483083cd093a13747ca80a908a1112e6928c5302fa36f2219cd250306314a19fc6c3282107d624b9560816b260419f896511920074034856f016a07d41e784990866)) (q (ReplayFast.packedGroup 6 0x8149c2479d84461e72a9bc13f2001155e2ab9536838700c40e150518c3e414270dc6811c3509f6302827c900b1844402456181ae1582476c68d11d9474634691d09f8b1b0c7e24f8d8c163e327a6c5e91e99472624f85230a114646ad08b1507162a42883c083220d394e06b91c8855b19b415982ad08912e365c6842f086a394a0e9c1d323212e8e06880cb1745574e06d80cd188d57460ad8528ab9f0d641cf4c9d8442573a63ecc9d19260bcc63e5297a52e4c8aae7cb7b03c14f1e9e38dbaab9b36fc6b381771a51572e06880dd18213d1e96d8f46ab7f42cc0b65535ab7e380a643d5351b310c5e18b8c86a7274e4c2f555c79e6e44aa678cc2102fa33c2ae2c0cd01a62d6aadfc3191a29419e8338ab6a94b52946d955bb836607e263cc41b0a4d0c5e18b8c8505e631e2ad9d5b302dd56d6305827eab6705b40568380ab4f0c6c18c8e509acb283c1b78a4e8e531ca42f54d5f9892357c0c18d1a886710cc6b250eba1d634dc66881851b49546e29b819ea1d743ac6ab817f197943ae0bd90eaa1eb482c0b649f182f230da4f5d51b13d62f940be8cbc93db089487a49eb82f205dc5eb49e993d627c44f6851313d1551eaa38d3ea78f358c0bb8d22978f05fc0c08bc69997144c8ed4bf3999606245f9527b810e02ba5bdcb7b1e9d370e68493c707712dee93d830a86673cdc7a74317990e0bec17a8dc28397072c015427181ae3e92132c27104c909ce1148b7a84370c5c19941b5843606d2133c26704e617aaa40cf2d2449452e2ed914aa62b1764a404c5d89ba4c5262dcc5d18b5567e3468a54aa6308ec8894f558dea4fe4a1b8f491ea9544604880c6a5bb08cc96e543da87a2852822c38f208950f64fe819d13fd4c5634e953100554bae28993c2a4834c54a1e51918d3a4902708c36f140d371631282b8990f371470882f9190d419e2888ae09b470dbc3468a09141e282c9528a0c9ae728fc67fc36f13f90ee601584dd07712fae8338ac684df09bc0b64b7380422faa5a9cb5316e5333e0bf817d185d316e9758c5b025e31b2658d05b264531be04682af018d2d4e06c8b5297ef01b48594b7396a6037406a8b72978305fc6504bb1804646424f9cbf7199e06246d149ef98b631bc0c48bb093d727ac4f989ee977f2efc5e04beb804a05824f9c51513e527c6288851713e12f662ee9510979b084c1038d72829b4aec0a68314978700fc5e14541979a150467f426f84de05ba5e0cbeb17822f640c48cb0ab37036c0668c18ab3305dc0bf8d54a9db15740b04c5d826631726b8d4ed15d52f0e020803d178535ae6b88d8f042235aa6b8c20f042e35c2ac4cc1502fe2f12ac3c0e12b2155de6088d3f03063392aaed1bf1a7d553e6bf8c1102fa3392aa3cd7f02ee3392a96c5391c5130f661e8c371b4a05f4683550d81ae032c6244b39a71e2ce25dac0db17694bae09a8133025632fa5d2cba52b0e31225e4d2eb013a01ec61d4b7b808a2dea009c013015d2efe5e08bc9030205fc5df4ec1810a030a6bdcd7b1d9e0fcc7594d7b87fa0fbc7604b858442089c1854b6fa68638ba5a9cb5301a6036c5c24b5396de035c6bd4b4b96a62d2ca964befaa1a2fba5a5c0d701a22d2aa96cb7301962fba5a9c0d301b603345a9551b9a6e2fe40c18cd0aa1b15046cd54a5989205f468d4c5d827204b462e4c61893a1264a3a4bb5819a31225d7cc61176a2ebaa0ed4a51e9d3b1ea0e8ed91d8e36ca083c407020d33e667c88d2aa0f2a2c5408efd150523be35b88eeaa07068c0d28076aa0314dc71354f9958e2be44c58ae0a9db2abc28a8ad88b5714bc2a7410781d6041a1f1c409075a161c2d583e2a823144c44551efa0ba1a2c8f746238c465042a68ccf31aa2060c6115087848e421c15c4eb787de3ada200c04b080201daa52c223225551ce3618f2ca8cf12e479d54238092508a819c13b07fe40caa31c0f50239513e1f990f6a87b004c0b04589807e1622a11cf37005606b48954c6182fa06046304d0582fa060468241078026041a9a4c0432b314c5e0999316976b05fc5da5301899e049a8eac38729d9438e8868a3a90fb21f48ea9348806700cc8714b3b96762cf42998b40a46710a498043f587ea0ea491954218e4a1d1aa0eced50a663b62a0bc26b27c9404e809874ea82737dc1038e169b9b0bd417d8dcca817111c0575409a44e56b2698c217283932d6271914897bb0ca40f692e6865b0cb418f81310da12f2665a8d3102fa2f725e0cbc9030e05ec0c28bc097932fac0bc81771791336e5b18cdb02ee2f4a5b1cd3519b62fd25a4cb6308ae2d22901cf2f0dc53b2e901809c975704d43b14b9f9d9650245d58429173d1a46348946aa81310ac2178ea89d973a9c5d284351d954fd660884571c45002e1fa800aa7e70fd487b51878a22461a9e5c3bb29414f1e1e1802aa78717d411886eb082618649e1885d1062224482f865722f54f0e330865525450d1e1b682330bea50841a353a18e724e829dec14b069d3ce60a180ef1e713f1e11d85570c0a17aa33fc67f1f8d201e119880684bf2244426825f235d4eee35094668fbf08cc1b687dea72706bc0ec4c918ce232429c7c137027604f463653658ad64d94942537581c24f1c1f0523f81d6101c91f42a3835a0a8c02484090ad63d4c1368d0926254d9e92692a6a2ab12e407a92149bcf) (ReplayFast.packedGroup 6 0x6045f146d7a07e566465d46838db61b5c34150e58bba17843254d379a6e2fe40c38da4a0ff34bc0c38d82a07f05ec0bb8d02a04327244f2836b13992fce61a8d0302fa36825e8cbd117e6510a7ecc685274d077603681dc9f3717b434592049eeb1a3416d875a993b09ac64e43b187624b3a666ced31a4a12e475e46739a6a0614666411981b60462335c66b0ce61b92784c77b0211367e1c6900e9b3b36746cf85330a6a366a756c3f31d5901fe040807f10b93bde0bf8181179d3b0e075927a839307241864e998bea4bba6cecd9f1d2214dc6ce4e85843a56ea6cfce991d2614e46cf4e7d8bba0ae26ddc6a524ae1b3a429c6870d9d111e93c92cf0c95072e33681ca869f0d3c22346798de246d20e5c7af03951496292955684ff19e476c41cb84fe3ccc0e5443b8d2a214a1a3cf010eaa0d1a0e5c43b039614b45768a8713ba0e3c1cf8e7483972bac54395ff06da072c5074db9866e57526d9d4190619111e2238dba9b2f121c240807692a301cca5747e1847a00aa223cec90a723b4221dc447087614b476c47b5893214b4284443b887609fa223c52d088d1a3e74f85351b491496aaa8db90a6636ca223c27f0cf210ee88d8746869f0d3cadc8db4869f14d429b8ec284ff09fc21d8ad915da2bac5578f9f157d09fe2238e850876111c1a785250df23b446dd8ed9027614e43a38ec90c8a18fc31686391c5a3b5c06c821507fe09fc34780eb1bbd09fe1a2824f047e3d149d782c704fe022c3da92bd247e108c3f080750ada00a499d83708d1f2ea4016825911be410a21dc4471d0a10ec1a7902115d510ee2238e85069e111caf187470a4a3b446dd813b0a723b24322863f1c5a3efc76b80d9042a0ffc21d8ae3160225ec4bf8a1912a22b2221dc3ff042a036409d86c51b2e1a3c506836f08762932347c2150d1e25645058957157625469e182c48d1f1944347868b12a2254c8f64d9781b22b844ba897715aa2b1c7ec82c50d5e12441cb94568d1f3e6c32844478d1e35c41a7903f0d1e3bdc2238acd15da283c7ba86af0bea1a34a4492aa888f1be411f85251b2e3a0474484250e8e1b147848e7d0c8a18b4af38447229540fe3478d711dee0d3c3479021a262283c1b78f75949e10ec0b787472ba212ac0ba8caf1b7e111490595d3262d3bde3478aea8dff104c83f938c8d1f1a3c29286fe8d1f0d3c34786792ba205ba6d1ca4d06de2832347c68f0e06144c1a7874720ce10ec8988da314991a3e56a8ae1160212443579067069e2c3c77b8b010e8e49c421d8af314ae2b1ca3d889b0d1e29d277bc5250cf336fc29a8ed488770b942289271237a45048ff8157093612ac0ba92b919c20f2433c434f88760d3c5474679a2823cdc33c84dd207e44aa37fcd970a6a3a021a7c43b069d072e8a0816f0d02127424d81752256021c0e5434f95c22b54580816f028a40841a78a74887752ec7ba8ef715062a1454891170ca22a343458a890876476c9388a7e88772a445428a830ca21a2c54484910d5e43f43fd9117151a1bfc2b69271077629fc208843b013205d277bcf751dee3a162928e849def3dd41b68ef715c62b5ca478a1921ca12448948af50d1617b49518ac8a1cb1d1c8728afe9def0dac1b68f751dee2b2c5068a4d0d5e46dc8948adb0d1617b48c2838914d946de3a390e515bd3bde7ba95e30e8e3bdc63091409def0dac5258ef70d162944938902b25da46daaf1c5251db13dd6af1851315c6580428990672c0649c456d868b1eea29b2b01c36d22622832b00c7470a262b7c56584e30a4a3b52a5dd601159a2bb45438ad902de29bc96f814529764512b00d6012bfe2b3456c8a8715da2bac77b836d0d16283c1408ae4ac0335c45438aeb06da44c450755ff95d62a1c1b58a4eabfb2fd40c48cccabcf18b4af355fb8bb6177c32655f994de067454355f7aafe424c32655b7939656dc4e655f5862a527c79655f3aada2a14536803915bd57c6223864ca7a318b49e855ef8c064592af6c44f0c5a17aaaf5c38f2bd548269048efaabd749cc78191c4a6c703949b155e98c3a4f02a0acd23282a358aaf3c6390bd5502e075940a99bb3454695857919b93b7675f8edd0af2383a833d0670a26145c55655e58bfa52a470d55e3951e144c5424cb399662f6c0be8d2e9a0317d4119875a97a32f440bf817d18652f46680818117a12f065e08c62abc30e2c3dd55df94d20ca45244edb9d7a3b6c70655dd859a0b3c03b42d185a20b4c03b55db8be6145c233888aabb30e3c54744f58e1613d438450dd8dda1ab486e8feaabaf48a432555d5866a01da785cf9b1e161c22ad0c89f1f6d4bbe2f68a108dc317c437052dfa5de2bb214ec0e320b60a72154c2a91fe9438e3128245036a0afa699c17b1d491cbe360872e99b70a6c15385ea998b36ec691817d18a132de65b8cc5030a061c5eb4cc597ca062465e4cb7986e341c0c18d5697db44341c2c38521c52f7e1d483ed07b52f2e5e58bed198a060c6994bcb97962f7c0be8cb6979705e40bb8bca96c7336c96f8b629ea73d4c1bd83149dcb3b946df4d5d9aba05ec74a400b81ae002a2b0c3ef0ac14f769ee8d9698731bbc61c558581ae561259cc1331671336e0a28cdaa77b0e249de54258dde50928f7c5ed23dd4a662899298800b034c00253c58d664f12a31c12b28c54d961129364a70b))) (q (q (ReplayFast.packedGroup 6 0x4b6a5ffcbff104119b63368f408e5319b439446298cda18a2315c66d0c5554463369510a86719b4a194d8f8cda363a93fc66d24fd09de3368276a91319b4a4446838cda1a0aa5cc66d2971099e3368266abcf19b4af34cdb8cda336aa05c66d281557b633695ecabe319b4af8531d8cda4c727a3c66d1e8d09963368264a77719b49dd50138cda404a843c66d210d4b6e33692daa6cf19b49b342a38cda0a8a3a7c66d0e9d377e3368ddeab6319b4ad844498cda1122a30c66d28c109b6336826ca6c719b49b148858cda22129ffc66d27fd04163368104a0a319b482854558cda515279fc66d1e7d4dae336936aa8a319b4a28544d8cda513279ec66d1e794ea633693a8a70319b49c048f38cda23ca044c66d011120f6336883ca58719b496151b18cda46c2926c66d2499221e3368886898f19b42634f458cda3d127a5c66d1e9517ae33685eaac8f27547cf89d694ef0e4453b5645877610dab21c6a1039e15cab20c5fd255d58fe1d483daac73398c7348c9719e60fecb1c55998bba178432354f9824e049400f94c180d6030a8bbc61f22ed4056518839314d90f8e33686bd20de4054ad883e309b552be0c08ce8a8b753e456a542395fa29d40ce8a8ea76317e432541e783ce15f281fcab9226e2bd269ad42327610a767fa866d05391b5633682e50daa1f1a63bc39514e92f065e08c7697eb516c81f8d35030e2fd2a2dd03f1b414efe3389598a4f30e5451246db8cda1b6cad84d37870634da7bac36b1ee93f260a292788a1b14347e445cb85b2172a9acc67126b1442604c94aea03b0b7ca604441811611020d7c263035d0cb6355832c97bb00b480e42b78c3e0ada2e4c5c928b5172e1c98bdc8b93172c2e4466f8cde44222c4c3f10b11155e9df855691df0e1c4774e1b85d2386a403c5f5100d45561f89154ac7b04fc931476b81aa1daa80fd01f08f958ee214847cac7303d479d498786da261a833d0bf02e935c68338d70ac6f01a4031848cac6b133c09256339276244c1b589788f3b0894186427584ea1e72948c26b252148363508049241a3cdc186537d92d225cc2ca896c8387095c0e152398c3a48ea913d37d244e48e2a4bc9e313b2138c4ee462b8c56525a911c5f90bfa488c967864ea977137425651d5939647544e64f418dee3d02a09d4bb282534de69b818102f62f92b18c52b249e14b2394c6f906b61ca2a88d5110bd5569e4e489e30652272a659ccb32b4e2f9c0c18cbeab4f05e40bb8bc49b1f1be4409863b0bd5218e431946a99e333c46c75101a20211ea700ce012b4e341aa99d5331b0158be7438e830a6639fa91dc64f24761932b16c499227958ae17c81c2ac53193c30d85bcac4f44f420484aa9d6f0ff41fd8eb6ac1319b4b0456259f8e4aea9a4c20b2691588e80a85ad0d7a125c845d08b25f95886b0a956cac3f582c523561d95fa295c1948a748527185c149561b8d7a223426d4f1b8bba3c6ab0cc2170422372aa17c1b3285d07ee2c281fa888311049ef530387520fb498183da9b9b373489c56178b6a4292227d23d089e35b41b2560f95d2583c5274b5d805e00b45ae56158d4a1ac45395613ac1a2912af7c68109b54e3e24b84daa58b00bc3b04289807a0a2213bc26904ee17aa6e6c6690cde136263aca25258a28da59ccb39271e31d263dca81158a06745344c759b1204d409c8c7485e7373463d82f3191d4d669ac81b12bdd5816b028a18ac2308940ec560f865229bab06ca8d0652297260bc043007a305ab05cab50652299aaefd5df15894e4e97e858326f1491e036924698bf04dc62f53838c164e0a93fd27f044a180c9c95609889212aa130c1c10be20982a61c33b1cd5405e11986f127f92c7e80b8b1f10f61714a61560794fe49c45444ac39fd63d7c5615601ac022c020cdc49103354876344921c929717e44a5560593fa0e4c4fa495d902a11f2309c5550c2625721f2c02907c9580e5268a6d06522b7a53dc6af14f54a2e35b928aa0171a5437243e9a0160fa2b00ca39072629d2af1c5f51fcd575e24185fd089d57562f98a06aba70b2c30f83dc94f71ac453d52cda59a4cda86ec55521b956ee35095ba8d9b1a1436655bb9b721b8a53dc6a514f556e635786b315f556be1d98cd8a947180ca5155998cee1b8aaabd56f0dcd5556419889323813dee2098f7b0b8554f63468ce2a9470f3434e9164900b0f5c4025011a0ba40443834de78d1a379a409c2452945169e1fe85a7102611f2781c61f05964f026cfcf8b1e06367aa9dc24905d606e2a21c68128851b5e2ed85df0c8d19ce33986d71b4152ee10482131bd952beae280cb17f1523e10980cf17555226132863d19b60b52a2bc4e509c22b4aa21cf1106c91436280850ca71b088c0ec533b93ca27644ed89d52a7a2722998cad515060dac52552cb938a27941b789c8a4f349e4902818517a53f1e7e3823b259516de109928c8b6b16dc2da8076835f06bcaaf507fa0fe2f9a6dfc00100060542699cd331b7d4bbe6da817b1d3549e60c392048ed709643b595aea4af176c2ef864a987f010c01e8c3e8ce71b5c3395205986a35540c18d02a3db12ac203913c9ac7358c69181851d41476e74d8d1d030a35828dbd0f11e924bda8dac5fd2bad46ce204821e9def3a1c8d98e2e99933bdc66450fd8506008c998503fa07e05eca9d503f9aaa) (ReplayFast.packedGroup 6 0x17402b922080bb064402e95472a9e4dfc7139663011a560c5e48e2f2a02312c0d08b870f3210bc408847c995b00a49834c4b80ba0644905954e80bb38c47158c791c56312c2678e23191600bc65383f100862f2402e902e994f034c0668b872416304202ecc4b096a01747154c798a6a38ba62ac3f707e2388471183ad2181312e09380ff1a7e05e46088c8b003e38ac061806b01ca389c29c83fb17a7049425a92c8979304cc6454bc39bbe17e49c54bbb81be420c9d491f89753019403880732a050f0609580f521ee0424101877d0f02252420087ef105238cc71083c10b3e40da5d2d20b170d24a6217856091e354345d2950d179102867318b951cae028461148db983e398422b8e5a90cf43a4733482d9a262f4a138c8f1047e1be46ba822106ee3efc056827123fa05d2138c0ad125209c411088db004208fc1bb924b11de182c4788f4b1f7e1be47f48867036220b463c84b51faa583c0ba95372c7120b6056844d084a05d4a9b922d1b9a41b4878960f1059290e77289dc925309c4110837711b600847df8fe9257208fc43381ad03623ccc995847f10fe24a405684250c8a190439c844d27f2583c2c1882d9cc22e4c60f85611cb511fe1bb944084e30ddca2083771e66236c95c8221105a4cac7df8c5500423fa411f8867035a02b40d88c4b17860dfc212824f1b2611341a791fd1b9a11fc87886410e7209c45d48ed719563b447058ec901ae082c65342719486580caef851317764d3457e95a7195a13941384a439cc214cc733482d815a0ddc79988db24964ae430580211f7e1be47f488f104420dfc11f88670362312c62a8d1d1b2623bc7a581ad1dfa31e47ea833b2c5e20b47f096030a26290c65695a694872ef436482f514853f8673185331cd132b6b0195df0a265492416c33b1cde314c7068cad2b4e0c6417a882c9dfb3b6476685331da93476056824f073214ac5d68c5700f6032c7658cae98ab02b41bb8f331f7e236c95c8221189631549958d231a3a191468c4d1d8a66347262ac0ad1f7e08846258c551b2723c411f86f91aeb110c2554c559a3634942998d2098970ddca9b817496b314e47334b2f80e6400223fc37708fd24a69b0833a88ff510443f42719896307c5ac8c55188e04dc10b827084430ddc11f88671f7e088405689290346540c23f8b1987921132494c377226123c62ef91030c623efa477c2ed02a6434246dc23f06ee02b47f0920091770a1452c8a4f147e3eb444f889b0faa3c044e483a3229e291caa192b32932291242bc4130a2a3e7c42b8a59149e272445d8145226e13e452888332742224c8a68a549177215c527954910063e7c52c914f144622ec52a93a10e7241645289593148922ee42b8a4f2a92200c8a78a230a2a119c420853f0f9242547cf8a590be61a148a692a31112199441591872a5e29140bd8177239a0e6451f9399056d215e7cf8a59241e292c84b90990d1629549d08a50903b1ac4a6a474189164b42359c6b9165d16e61d18ce105710f8e45d84c50e8a406434a849725fa161c1f19378898b1acc26287450b7219d435e848329fe058c2a58f0d0a5d16e626295670b7216ec2d987450e8202b4a7f95030346011c00d804b2c36136c6c98b190d02236a3a0c6b3098a120c3a285510a96058cb3646b38d72548c3a2861d07ba131480c95670b7603a405682d505365822262d5670b7216ec2d985930e8a120cb2087410d2a53fcaeb942b247a57ec47886b92a46483c8ba8d7519f2050c8669141119605cc24790cf06ce13144ca8929132224fc4c788c30aa61a2c47744c592b625b430886b3098a3bf41eb892d219622da262c6b51dfa0f5c42b881d098a045c45f48f18e8a120c2a5942b20d223c429750698e8a120c2a5942b245217f4a7f869520d21af4297566fa23614bab36cfdd0a5d4a460749290aacf48b48134c39846230e2520c15b252d1b26606831917ad130618f86c90981288608b91ba905b288405c8a408f5b4564209882d0f5950be165823b0dea4ea439c904b0c3a193496d8dc503fa00a4010942f015a108a834d069240603b4ab350699eb2151483486468b330f4c2cc91e8abc71bacaf1566b86de465a839c04720e558c69268126a7ff0e8c77a52dd83aa497a959d6312565405e35e93fe90cb18442aa84130de217d411992dd202e219444484f10e194d162d4900d25764d12b34c3a306c13da61ca8f691e41596609381012cb148de1c7836b246e139c444889b1dfd13de28984f6aa23444ca884fd58d7a1a5424b9254823320cc3ab881d25a614f429d81191fa9599e2fa8706accb24ec4bc836d11c1598e1fd8e2aacc304fc6e6565f9fba055492287e184821f82221c443087a17aa3c2c13101ea1e12874c4b91cb52fd633990e917e957565428a83213229faa8cca8506da2832592c5f52ba92c8ea8c8a9096432c8459281771645591eb2389da9a6734cc6b3565d86d629329d9c6a12765596e66d864cacb34a747a74f458bfe3d12b2bc5f90b6a191aa40c39b1e0647ea81cc39b06ce40e42ff82cb27523d1ca4094b2963b17e458e56559e06594e9d490831ffd286e2fa85f3143559461c68a30a3771aac8dd564f8d7a128c4795435892e50d2b26c9e1139607b44e3564b822e29d258ec22f0bd521c658e8870a5e30e5c9785649902620f27a0d0930566)) (q (ReplayFast.packedGroup 6 0x28c0a595c112c24a4c62784b912b5028e02e8b5b05f2308c0238bd700ca019c5fc910913d604b40cb879506721de4178813480bb00c461682f91846012c6218049181a011c5eb806500c6006c0338069099a059c13a8169177a27ac6008bf918a600bc095820500ba004c21282c31876041c6248bb5065d01761bd833880630124606804717ae007403480a3177a01740e3803106da402460088e103ae02b44d6403180622fe40518bbd008e2f5c02e82f108a61dfc3f181630096310c032806300ce01a41b8824f002610941618c3b020e24ec86788131e35071e02e855b12f101760518bbd009230340238bd7038e40246008ca500ce006c0ec826b0006081c2af812b01ea012c6218109021e1df461d8845260e017462c805b0af216820e3cbbd05f2308c00d824f271a300417d891281472d6c17c8c23009230340238bd700ca2ef41f28c01038e44840238bd7009230345de83e51802006c00e806700d22c6c17884530efa1dbc1f681db079e093c21280a32a1a035421e80030c6209b21f6cbbd008e2f5c17884530efa21140248c0d07ca30040258c430abe15ac62c820b0af20fcc2d041c7808e2f5c0248c0d16b60f940e382f107d9071e0238bd7009230341f28c01038e32921f6c04b188630ec1f6804717ae04ac17c84530eee1df43c087f30fde20a462784b9244e13acb1f85652b590f9612d9008838f30ec0238bd7025603d40258c430353157c087d409021100c61b3819102ea043c0188c01194a019c00d81d9009230341358003040e03645de804717ae012c621805d18760fb487b405d8096310c0238bd70ad6513c62c4031808e2f5c096804b18860124606806500ce00c410281a91876071c5de900900ba093c3be81070c0231220e3c049181a011c5eb8b5b04b640245de41a980923034102804717ae04b40258c43099a0fb40d48b5b2b8a096c7d2843518a506a65de8049181a011c5eb804b18860194031806700d240241278013084a0b0a087c04b18860124606804717ae0194031806700d22ef408795c501b22ed400181c71802402412781070352004a0e3c04b1886011c5eb8065002e019c1359417020e06a621282c31875043e178804717ae2ef4229877d0fde1dbc3bc802f025a06441b3804b18860124606801b099a4d2462c81a91802071c3ae820700060f9461d810f0092303410380030036019c0ed90bf049e2d6c32188f087cb15ac83341c78096310c1f88c4e83530bc40238bd7177a114c3be879f005e04b40258c43009230340328067099a08140d4957b038e18047eb8b5b0abe31241f6936f18750cbe1f7951a85f3012402386c91249089625c8c4e826b114c5de410f8abe56b203cc6312911017617d845280af0104863400380ba35fc087805700f255dc5d28c8b00ba35fc087805700f234fcabb80e100062cb471781a71c564dec039877d26c61dbc9948e2680f338bc09a805d1afe043c672800302c6322c5c3812b02121df43b780791822312c99f8e27084a07ee4a8926280f301746bf8c8b1c5e04d403c8e23021e33949bf8e2b1c4e05461f884b90a663cea09ac05d026a35fa03cc05d1afe04d402e8d7f0f3238bc02e8d7f26aa3044645805d1afe043c672812b00060424625877d1c4e1dbc077840326e64cfa02bc05d1afe043c6728e2b026204d464582f91c5e015c69f816326aa2e1c11281fa80af01746bf810f19ca38ac0988135191604243bb878705f212d471880030a4e13bc0a8910700f2015a17ccc8b00ba35fc715810f0f0a3392112c05d1afe03bc0878ce5000612d425c8e23080643c497c41fb9c4e312c608405d9c5601740018c7913b9067e1788338833310140fd858507c904d60878ce501ea322a087c13f021e413c69f410f827e000cac3959124c6389c60880e7170e043c3b68b6e821f322c596800326821d3c70b81350ef6486207dc279262a452c7e340bda02a2b8a001c0031c5604dc6454003800638aa02bd31f1821000e6458e2f00ae33942988003028203ec6bf854f0aa201746538c551ec61f4c07b80bc81f738c402b8ce50006050429885451c4e0fec07d8bd31a7d03ee2a28e27033e0662001ce1701f64dec69f810f0005067e9aa95ca821f043c17a81651c39066602b8ce5160612d409f80ff1c5e14c42a293471c4e4d549fa8475085e1e62001c0fb1c2e00bc02b8ce50a6235fc2a7855100ba4e7c6538c55021e000c0cc819f043f1e5c197882281f714c43bc879501f635fc653819881f7385c07d8b870a621e0441493771c661df43cf805719ca04fc07384270862102c7b0821f040608946f68dc900820be497f92f323c6157c710824f088a4e2a218c05719ca04fc29887811052389c1fd84e9096a0492213c0fb170e2f24713920b2b9503ee3bc879501f610c40698426886314c40cc8427979235fa0ccc05d033103ee3c088290efa1dbc717805719ca14c4713855107f610bc09f84e90b9a02f625a955c80af03ec02b407ba67e1d4405e807b084e10c47f3809c81f703ec64543c180ea080c1f083a7006503ee6898d3f1c5e04ac07d8bc91c4e14c4084877d0ede38ac1fd8f3b096a12e471190f11c4210a42e68b8701ce482cae58ba90781344e6458e2f1792389c9aa8c11025603d43cc8c4ba4364d0a5e4c5451c611e660b18b8680af35fc2988c8b025a) (ReplayFast.packedGroup 6 0x2f2a26ac045008e2efc4f58b630e72508223ac6830685114e34c91aa887b056c46b442da45e1264164d22d227212ac26a869d0b0d0726b22916681d703ac057419b8d423cdc92a419380423cdc6dc81c882e3144c0cd414d949629ac1948ad281f7147c28585090bbe19d494040ab815657fcb198541044a02acaff839f02e102ae05580fb044a25e48fd836708a62adc056842c815703ec112897923f617fc29883670dee0b240c9823b2ca6187c9c882cb04f64b6c055923f2966524c0a6419381f614c41b391fb044a25e421382c912a2498c55b9021158e295c16d897712ea1bc451c9093046e0e2c21e86190172453c430880b0faa2bcc3ac889f22b20a5c103876b08ea4e8457e91c90a6247ec127933109c62fc45aa819325aa0fac95e447594721864810956b074254e47d48cb9177e4cc457c84cf293d114e8108427044a295c16d91fb06ce114c56340fb844a47ec2139127156e2b1c23380fb0c3a17fc29883670dee408423a8a392a2208dc05c914f0716311c617880b0e4a1d648af95e888eb18742ff823b1e064e441658739241609eca59919d28424192229c9790dee05140aa843d14724ea422987a6887b453c1c588031e02403a07dd021044a55acaec91fb224e2b1c21e80fb08e910f6233843c88eb0e7c74840fb81f64084112956b158e47ec893843d2bb2119c1cf8e92887b089455b40fba0420894ab595d9158e47ec1b385350a660e7c6cd80fb23ae5494617443182860ce2213c225151d0b2620d860b015a449c2188d10844b10f481585f3059255a4213836b0c3a47ec2ff96330dd62a042a095ff08ce145c23a82248a8347ec1b38f930a3e1cf4229839b0e61089630e91fb0bfe58cc1b39021044a4e4416584532416401c13d87f91b8a1c94a378314844b2a0437b8a292a2202e46228c5112a219b411244759502103cb1991fb045e17a411d823d1a2228a47c990c50c3257fc810914f0172200c58b833c887b0b24ab4861d23f658cc21e42c9884e0dac34691fb049e2a0423a902b051a57fc8108a810e2e58cc2ad8a2907421504164455b86ce47ec38b93910596187c905839f23390a362f986150dd6145c85488911112224c3ff87d51dd61d5c78990711f6e447438c8773051a196ca424475ac6647ec1b380ad224e10b6218843c82e347ec0b8836701f703ec7ff4171884e4084547902923f60d9cab582db12f228e456382c90a3a4cc499b86af113e367c0a2842d241605c2216c97914720b24216816f0a8a449a164c7f9004211d207dc6f7241603ec16490b5196115068fd83670a82156611d82cb2722482c803454186ce150490590c502e3475c0b84541a0424644213956b23f650c428e90210a824cc499b86af085a227a2a0c61523f650c42ff851d20420d9c1b5902b14524cc420780b9266e2c4c44f88c90faa30dc11784630a8e0f5c0b78a8b0c3619b2216ca8f156e28e420780b9085911d606387e488a708f49c8861f24161112216cc330e422c4c216869a888b17fc16594b3035a09ea218c6312629109e06c8a4d0dee295c8fd842714b2187421895ff0a3e51c439e87310d7e1d0481c94808863109c52c861d23f6036452689130862291c21ed65f1e7910c65248a5723f60d9c2f9840f08ce145c2188a55229a22443ff87d5087202649c88a23229e4082218ca49084e296406c8a4d0dee295c3758a4523f64e8452890210d2a10c451182372b4910c639c904b0c3a0d9c9c88f0321b202ac81c44279492036452686f714ae47ec1b387170c2a109caff88bb14463cfc9d493912056103404c85f308ce145c21c87fb0ffe3bac44887190ca642a2213ca4901b2293452b86eb148a47ec81092ed286240ac2f984272b421c5c37b843114460e7cb2944279492295c8fd80d9149a50c4815840f0be629142138a55007228fa218c7b1081e29149768717050a08dc05c94cb0d360e84a00915914a22c4c52982c10ab1109e97685ff0e8a4abc7818a5314461554a858fa881b329248108a4514ae47ec1b38413084e292c2188a5910ae483c52395ff2882144c7f98a23106220d43d887d50f223fec06c443194ae109c5258a45029647ec1b39299071e3e7c8d495ff1f6e291ca97889f216e1c04381884d090a2942213d02108261244522890f122247ec127836702964ac441888350f621f543c88857148e510451182370716186405c87ad0f1a451c8cd918887db48c436f412d8a4e4d8206cc14b046e0e2c3c68619228e02e48ac91892342216c06c83ef052e063c1718207025a243c6db43e5a1021454aaa4371828a210a197cbef199e150217cd119073d0b0e9cd8921079d09d65788a51065229c2136cda513e2355a135ca852bd62832112c16f264205ca102c69928d5075ea8890870185071e6a18ce9030630520cfca8709662bb2083d12d23b21b0492640a38e6a3dc202ec0ff225900c65de810700ba00c46168047014627ac61e8355127504d61f88f3a820f0be461180631e5e012c6218031185a05945f2804717ae2ef462b85310a8a312462783ef09724b22051c2f91846012c621804717ae0194033833905e20894903405d868a00c461682f91846011c5eb806500c6019c034805d16b6028c0b28bbd17f244240838c3d2482249408b839f1e86256a083c0f5033e4c62051c8bf0096310c5f2804717ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x224442e822f0516371447f434588aa0d1222dd2710a11115602384551a4214d4ae08cd088ab144c310804500620034031806908aa12ec25e84b9167e123430e854124a6422492d8f3d045e158c1eb845908b6247c5db89b68ac724fc4ca89170bda379a2a0c9b107ae264222ac04b008e3ae429a95c121bd0d16025804719990cfe48589bf03da24d2197c0b9006102d647192e928a100364aa800d016a012c0228047006207cc45f81891f8234520f9ce9708ae3a3a08ec7db16ca2304462807b90624202009c515128623a48ad892a801b25540068013023a02d4022803100965534393807b11a602e419f8fa31215047603d89c28027003405a804500620194031801d00ce01a408e832f133a235405c81f3121a069c30f8f03098a252c009898c865f047405a832f12a90cfe022803100ca018c025804700ce01a40f981a70a3e49046af84571a2a060c6ad432f8c3a252c9b0804b281e0114018832f117e24ec05c905911f10cbe37d8045006201940318345117e25b44b480b903e61a2c47c81a71e06147c49288e12cca258416f86b510c904760068981016a047403380690c4248e44aa84df0c42019402580452a9a147c80081f3119e231446689dd07ae428208ec067016a01a4310923900ca0474907900112aa22fc0f9c045009636b40188047294a05f422b8d14823b255405a895b023a3f4c310859303e622dc496898b126507ce022803100ca012c024804700ce0d042ad953507ae25b208ec06700d2188491c86f50dd60114018804b0092005c00e8047084604744d3898f1556267c4d28685081e17cc28a953f11222224a00882b045e13e43158cdd0306231208ec6210096011c08e898313120f5c68a81ef9182045c493411d802e007421186210096011c08e899113620f5c68a86c9022e24b208ec61d0c421bd484c9097210226644de86550d1620c430888c9163a26e2006c00d00f702d415e400d865e02d402280310706012402389551f6e227c44e889b109600340f7811d00f607cc22b8d1b1c0e0c6449a41f3809601240239535126901ee3528755109a185437680b5008a00c41c1804b0092011c033806900f611542c985bd0d9a186c19f854108ae0fec59b8e032a6a082449888a70bda07ca2a0c04b0092011c7598d1b1c0e12e4ac744558c2a1bb40258049008e35eca56896b136e154c2f6906103e6346c7038319126507ce02280310096012401d804701a2115c22a8d151c0654d419e812f051607ca03dc68510aa1bb405a80450062012c024803b008e019c03485750b32428c2de8cdd025e158c45785410de23acc06884551a621d7c3b687750f4201ec380901080f702d4022803100963acc06880491c06193c2aa801b049e3c0c9c289051b8202e485f807b17411c0602580490036019c74c81db142250041298dc08de3115c2bc8e068a8315048f445638b2a543c2a0c4571d9d004e1e78013173d07be1c18fb7113a212c30a89730096012435281ef0d0a36ec2c994ad26f907be02580491376214c8698593295a26fa006c979016a47844b6832f001a25ca08ec32f12e500362fc83831f6e2274425889f10aa0cbc05a80450062018c03386850a82047400682850ac60b542c98003050e202208ec6151b76164c2b1400d816a428c1c186ad0bf247842af80450062011c2b185931f2247a4366880908ae04f468d95c9063207bc6f193331d4e00343f495ac801b1e0c3d1800d023907be97f879b03dd158e031804b0092019c3278b2b0dae336c16a4541816a3c0c2a088f88ab7398c22b8e5c8a83011401880b9117d0cbe1c180b500960124022940f0ab6553475f8e0f1d9a0cbc4cb8579113e226c76e884d0eaa16cc4ca82bd1336445434585ed0ac6150421484c51305156e38b854107c659ba284c04b222a3af44d189af136d0cbe7f58fb7132d02d628480b50a12156c0328063034e01143928047117e25945e88d9d008a011c197853319911b2646788c12132231a341c4972b15188e02480450c3e0afa2b2c04b008e19dcaf7432f80ca018c0228047034e0cba284c5090e8625e2284c9550c46156c34187170a1213bc2b2874512e6156c31186830a123e7c31186830e8a3fac44f884d0aea012c023895b129e125c48a90b709524df44b483bb0bda4382284c7450a8e14244b0851d12b514264b98f910b260f5c7f5889b0eaa227c42a860f0d5a54844b088bf0df614240ad86c9128a429492d893d084e3bc2364c8ed24b6244a351c04b008a011c68f89f31a0a2f5425c8c408d3701140238cf08d071cf44c0462392aa012c02487430e7a1d144b694ad0c36164c2d485910d4626044bc897312d2185438c85ed113e213466183bb21c1182e31085211349159625a852e8ab7159439e89550aca156c3058621009636ac46388cd09be23141eb8eaf08ce48bc460460b8096011402389ab09be26844ee882d0c03045c497455b8ab6159430089650c42012c0228ebb0a2626fc1eb8eaf0a664d322b2c5650c0341cc4ad45658aca25540258045008e20b44c088bf0826012c0228f5f0922226c7cc84fd03064d6a2b2c56512c117361c78fb68acb1264917801d00d244f22adc55b0ac9161e35d86228acb1cd44c0455b8e86150638b80b485870dfc00d801d00d20df4a7a82c3192247fa285c0f5189514260258045008e) (ReplayFast.packedGroup 6 0x1244898047127625e4346804512b61abc2f986150e2e4aac03d803127fd012600b800d0906253c4aa803b12f201a4009404792f201144ad85f30c2a1a341b5941a808b4a4c7cf896080774e7400bc0170032004c38b800d00ca01140239263117e2d8c00dd4ef0a59005e4bc80170026006c48992c11249006e00d803b002e2594489896d1276249416c80130d5a183c34680190092253c38c90dd1136123c3aa8f0d1e0a2584470865121a215944ad4049924a004c7d58395117d00ee025940e8037003400c80130e2e1d1c45f8065008a011c93189ea802f018c00b801b00260e0c311910c8037006c306801700c6004c006896512f224ec49288070d6223847c3889b0eaa18c41bd80488037005c031801312ca25e449d8925007225cc03c896d00363ea41bd889b0eaa00ec024d2691f7a25a485d894e8077004c492893b007225cc03c801b12da1c5c006864505962494024839d22a223e200bc92500c6004c38b801704760e74886824f0bc2012401d8045008e1ac445488f91276185c7d682df00ce227c44e80790f6221543e5896d20c607b42bf83f30522301466b92e7019e0854097904280f3012c024917880cf0194024804700ce1d1c1a08e00802f005c49280630026006eb3288e11276414c4b64017802e006c031824d0026161c492893b007225ca031c019219e17a49918019219e091417290d112ca25e447088f912c24bac4aa403184760b2c30f907a803300c400c814500262594ae0806312f2144c28b8961117e253c0ad893b071e3be41b391312cc9018e009814505860dfc48988e100c63f6c49d406385b60da4119834d1ff6228c802892480630064006939d12f200c44b085150906253a018c013006241cc4ad86af273a25e40a2800d08ca0124022815b0aba22fc49d840d0bd2177c4aa838f13821c8444d80b91e0223e44398947057100c600685430062018c009800d08ca0194025806709060f8ca078955129e256c4b6840f0d5e20142c983390dcd018e006939d12f20064241894f0a2a018a018d39d12f200c4009800d090625544a780699f3e018e92d89608063004c9ce897312f200342418955129e18547cf85f312c24d3c0ad80aa803322fc00c800d00ca018c99e80130e2e0114023803102b60e7c5e84031803200c40068045008e150c225403180261c5c2954019808a011c45f8cc5001a019403181a70a923b62009c981002600c403280630e7a069c39c80790e6a003431f862100d20f5400c848d245e422439288bf12b64df4351401980ca018c0d396330c42006400b816109aa277446988cd117222d446788c7118a56f434291cb0d4e0b6c0b8407980ca018c39e81a70e6a019c03488bf09aa496c920403180260194033803100f21ce41a087cc80f31cd44bc800d0c8a018c03480791f7e123203cc00d00c601a4246800d0c7e03ec0c88925117e019c03283390e721cd403c862112e613540ad80b506521a6c852937c81f7003403c846524a602d403d88e10bea2594a088960816b247448d891711ea4bac46c407b86de2382018c73d002700c4009898080f30e6405a40138026007691694708027004c907861d001a120c03c86f500c6006400b801d00ce108c0b096491e8a047407d807a823b01240228399056903ee00686b920964d843948635204d004e907861d001a120c03c8063002e007400991cd01f6108c7a280af00f64d842a2816c8027483c006848300f207bc08e80fb117e1cc41cd806700ca0d0431086f5002e007421193a912e6004c7f18cf880271a14145899f00262aaa145c68512c2253cb3290c2823b07bc907861d001a120c03c86210dea018c00b801d00d2151428f908502de0a2c1c085ff27520994324859319f20cbc305899f1556263c47f89430aaa17cc08e432f808a011c4f586c88517018c00b837b015e05b20f7c00d09061acc00e800d259e12aa03dc62100f6234c46188cd118e22cc45888c1118a1bac3088555046217dc28a8f7a80f71884145807b137e266c4d4833f278901ee310807b13122aac472898303de23ec2fa8c3880f717cc28a832f08aa0d1447e898f0c2601ea1a2c5550a2a17cc37786111ef60d142eb892a88ab1bbc0228047132e26944998907022e186405c8b111ef50cbe19788fd0462239a197c045065e0d1647f909912110a2e4d989b111d626444c28a1b125a240437582310bad01e628394c50c421bd40068063002e007403380690906187438785fb1f72218c21185eb0b7a01e48c54031806226020f7c1ef155500c6018820512f100c6022803100ca018c023806700d20a2c22a84df0d82264c82489dd0172240c1cc81a706891156310828b136a012c02389a113260f5c68a860113b90a2e14583d58d821a0a1a2d24113d50a2e1a28621001a269414589a70d0a11544c7861d07aa144c4cf925321123f7479e925b1286268c0a2822f12320b6c2f6836b0eb50f5621280450062012c024803b008e019c7068d251d7a3b6c76983d507a6190c848813100063aa4067820700651156b1b800c851700340318069091a0d140228031001a187482592710706263c4d185ed0516144c4cf92531fba3cf44628943028a08bc05c8f752a3a23fc48c944711d10a2e93889a30bda18844d2898f0c22155437580450062012c0248e0d1d7a3b6c22d84590c86)) (q (ReplayFast.packedGroup 6 0x20ac447884b0f9622443ff8685044a1b04a328383139a145c142841120f213e4247866502920cb405f81772376291434d8539039102fe355853f08ce11c423784d90222063418f80bf0656454a1dbc19b076e089429189cd0a2e17cc8a68891111e222444984970ffe1f2c415875715022a14233935f2a5e14fc1dd817b02ee459c52291bb14b90896541822507a7066c1dbc739151908960f586a3150d07ae0cd87370e761ab20f3d3df08460edc254409f895a027c255419b8d92066c545869521b1066e31286c921621ae437a857507da109c0cd86910a4d066e37885f3084e08942ba86250d921ae439683830d8a42b4424894114c2273c54a8a9f0d6a184428a906d20ea0c942c9870103364a8c448888f1112199424984950faa21543e5882b08d215f40f3857b063e54bc0f583d3022605247d347018d164e845504691892e41bcad8908a884f08943128fcf15050fb634a86c8844b189436482250d2a12d42ba90b10d721bd4b1883ed15020f5c68a84272aa2277408b8a64884f12d435c857507da1bd4b1883d71a2a149c21389d107ae3af428a869113a5109e08b8a631316164c83a42258d921ae42138a810d42089436f44278d9214c438784b50c4a42c42938575084e2a0423383d7044a1c04770929f070239ea380c4b50aea554c1eb85931d66555c1f346c98d921bc615e8a8e8d931bec35386c90e021bc45538a970e061ab455147038d0a138c8474701951e1b2484c86f18d5a2a6455286c9096a2ba444c8a8b0a4e4412364ca830d9253bc54746c98d9242b4541419baa7e066c54f46c9951a18945418f430d821cb41c18a87139a45344498757111220ac44787cb11221ffc28b85f3150a297454090ab08ce5284a97848f0a7e0eec0bb91672376215a356c4250d5a2a3c3538a8d084a5752359c127024a19f425684ab004e01cc89d46ad892e148416446a78336081454742258b2616b4aa98a8a83372a040cd8225150e147c24c842505922a0a112c19b150e12d428f94710e7a19a435f83e91f9a2a2a0cdca810336145c2f986fb151a496c112870b11221ffc9e5843a83371a8c0cd8a828d471a14271869ba11e2a0227ac51309e91a0e24890dc8cff278c1c78a8c8cdf0e848c88da48613008c00f80a50611188e14f827a808f011c6c6462181ca3d1a309c61b091256a2306d45d0cca0e3c8b0460ba09617fc1cd8ee10b7616b4a1746018c3e0b9435082450df217fc7a282cb27224eb4885816124164954a3982b88bcb0da491d442d87f60ffc75840678a261a1458f40658aa617b4a73404ba8d246aa01dc03b085a27a201dc065050a1b14194804b111e22244258eeb243a52d47d6859313aa525c07e803b27d6125c033442d93aa1b144ee82f106760ca428b914d1cde223c3a3884b243a525c0cdc5230859019603289d4801b00340cd4193801a064a110c00d044109c600682708bc7003452045d7801a597a2e9c00d0fc116d6006964e8b330034b2b4587801a3ce22bfc00d2975113e006844e8acb0034b0b4563801a510a2a0c00d0b691436006850c8a1300346dc41cb801a072a283c00d1b2d140600695dc89bf0034af242d1801a0b4226ec00d252d0cce006833289b70034ae343b9801a0ee226ac00d18b9131e0068dc2897b0034a8144bb801a46f2251c00d12dd121e006866e88a30034228415d801a057222dc00d0cfd02a600680a8861f00341874459801a3fc222ac00d0bc5057e006815e8503003414043c5801a0f12225c00d1f41110e0068f9687ab00347ca43b5801a3e321cec00d0ff10da60068f76868b00347a6433f801a3cda01ac00d00690ce60068f32865f003478f4309801a3cc2161c00d1e210ad60068f0685230034773428b801a3f7a126c00d1dc507be00684a28373003470d4171801a17920b0c00d1b4d0476006887481f700346b640b5801a345a03dc00d1a1901e60068d0880ef003426e402b801a00aa034c00d00ed019636289dd229a223c425921d292e125c2e989dd229a223c42594b50b260ca428b89c713be434c4f086c300ca52c201dc9dd0d82145cb2684970075012e344804a80cf1b04032c1e30075012e85389d480770b644ee804b06de275401d89d680971a2416c84b50d561c2444787c30f960bfc43e832080771aac2f9914d081e119c448888f0ffe1f543e58f130642044426d83d108ba117c30c8772806f003401d873d00961c9439188f30a02149c0068375006d012e17286f50d3e46c430e869f23261bd401d87390f9a1cf4ab888f305ca1a8402583b507c21644936837525c1012e2fe88f327b23cbc8a1804b001a0b94788849d0bd634240dc8063861205d2025c00d1e225822024d52d1c49011e5ac8e60808b3a6c29c8e9480770dd417286f5008a00ec36091b0808b003430e82e50d4217f437a86490c9a102c2438047008a4a0c36085e5110a3b8c26385eb2be2110c250936b1b4e452cb218049241a0c342c88f50809308ac89a8174808b18742fe86490c9a102c243804705ca1a840228f350f8e42f49874045801a18741ee8675008a3f42023c00d0d7256ea022cee70a4d00ee006803b098a1ae49b088f31dce04b201dc00d0c3a0b94a1c8f8d27ce4f3c7a74031831232ea00cc61d0bd5005e0dd88a480273b54aa28ebe801b004c00c8017007600344aa8483129e) (ReplayFast.packedGroup 6 0x6661bd8308820f1bd4083413d87e210b2051c5fb0145043e1da8270819f033c144410b8732438a066d0192c1102ee0208bdc8107055c015406187961504787405b80ba016a02fc69d07964cbc2b8405b86be0bb4896405985e6326201ac6f50e7215ecb11403385423fd2005c033017600cc064800b1d8230b2005ce83001633f401a84b91cf612d4019805b00b2327c09580d1019e39fc70e8403253e0474321857524423a2ca3685a4806b00cc0058cfd006a068461680cb030604f45cc40359d06002c67e8785193d00ce01a962f00be002c67e8c9f01ea04ac01981a91b3100ce01a853100c239ec2018e83001633f464f80f5025600fc59980ef091a17f42128083096a138487883e1253e3d2473c83a70c360f0401983bd0bd601a43f881430f02390c0858213042e0bc482b8e1d1d16098c93f408380c239ec20180350a6203bc246842500be30b40058cfd193e03d4095887d0212060c3be8d530ede4cfc105406180be00d42988e83001633f464f80f5025600fc1f884b90ec6020c07780611cf23a0c0058cfd09720fc464f80f502564854924810f084a167ca498e8a8107327c0058cfd190e21f2030c4070105017e01a805f1cf60184b1740838406087c0a1806880c33a0c0058cfd0a622ccc90593631732101c205806080bf00d42988b3300be100c9b1405fac5e00d601a8e83001633f464f80f502562ccc79d810910fa0fec1fb83ff07e21a6c3bb8e7f1cf23a2c73d85690f061604a3181b31bfa0c6c18c8e771c8618842c38c86806b3a0c0058cfd193e03d4095803f096a12e473d81090efa00d497980cc806b002c67e8c9f01ea04ac084878110521df44088e83097239ec74484b51666017c27680831b3200d4721946d042608242028e1d1bfa3d240cc82990c5500d602f8203028600d474582151c3a03b48fe84010a8a39e473f963b1d0d00d60a1800b19fa327c07a812b0b0e101473f9375006a081a041c00b19fa327c07a8f630322002c67e8c8702ee05fc6a98e7701064312105c1631731081e6168b9918963a1a0d4cc872635020eabf82af0106000a09ec1631aa503368788e78817703346cc4083840e37f2005ce89001602ec0418b9901ae082a041c0bb027a020c73d413d801604fc9059347185a009c06883a8810706a473c800b0106390c2758d53193e3a0c743813d2466082e1058e7e8353002c0418e4309d602ec6a98c9f01ee3a0c0d48e1d26f61e04414813f041639fcb1780d126ee30b4745840904e5082e2a2963c8353327c026805b291e068461640bb9d0602ec5cc84eb1aa6327c07b80831c8604f41058e7b00860fc43b18213041e087c70e8dd91cf206a464e420b89d6354c07b800b01ce020c721813d027e482c21a84cd0ec6080c10b89491d1502ee0418e431d0604f42758d53001604fc05d8e7b099e10d49a3802701e6327c8608e7f0d2210ac73c86a7043e1d8a05dc0831c863a0c09e83f1005a010c05d8fd70efa13ac6a99219193d02ee2758d5300fa020c721800b027e084c10b821f1c3a3a2c1fa832f1cfd020e005813f166656c433880bb1bfa082c0418e768417404c94e90d72682148417c40bbab621a8433886690992087486a963508ea00943e84083854630b42758d530106061c0058343099a2cccad886a10ce204fc264828f041602ec3ba84751d06327c745813707fe4b121a1c0cf01a2387473f854523f9082e0058b332b621a8409f820b1d161b6c1a144eb80ba002a1fac3f51cf10a8e00581a1a6aa482c0b9400b9b32002c2758e82801715e494e82a31cf615e46cc80cd1c8604e474184350b3643c487e920b1cf239fc5cc81a100a2002a2cdc2a31cf63a0c21a8d99019a13340d042a39d060fc46cc80430af2033494e81a1993e0684741421f9c86083c15141a19b3200bc09d902f1c86366409d81a1043e4c5a151c2a31bb1165e09d8bff09d115e674184cf1cf6366406684eb1d060fc46cc813b096a40c2066c0d3019a1ab45cc44eb8a6a3a1a21ac3fb0d360ea68608e7e80c304c425c8e791d160fcc016803f0d6a38741d495ad258e1fa43f887f317be15d42bc859b1bfa1b2403043a9807e3a2c73c84b902621ad470e83a907e600b42cb87f3103e13aca36859f0ea6034c21a8d988b2f1ad470e83f3005a2f7c2ba85790b2a165c6fe91c30d934bd40658c2c8d6b0fcc01680d5042a1d743a991c30fd61fccad6859517bd10d60988e7923fa14c421a93348d5b482c61642a39c862ccc1048213042e37f470e82a31d151a9e02190f11cf51a8e9b492ce8547533499c82a28d370fc41fb8e7b075a39e221ac4351d0d1a46729921884d317841348dde8593125c16441b3875a16042b492170b0a06cc83e85ea8cc727744ed851313c919866508c69030a318a32dc6f925bd15ee34a95b120dd143e83f817b03022f6a26ccaed072a29ba254d4390bfa116a238c2cb0bfe187c9b08739112e3c0c7708f1d08164212237c0910a1d11a630a8460884f55943dc959c87db23cc1cf43d38dd2160c9c743b78716104c0a587db0cc2195432d866327ed0cb61c78806865702b4a5f8315044b0b2c11d947e83d7120c262962907b907261bb93ae8337092c0ab8360831b16cc9d840bf817e1cd40cd40bf951e07ac54380bf0d4e2a1205fc3b714ba24e449b83d3229a224c3ab88890f16))) (q (q (ReplayFast.packedGroup 6 0x1ce4195807500da064c1728f5706c6232c1d3421985ca1a8437c82190d7a05c4126901724aa128428386f902ae08742118628843b1af410e86de843308649b0836924c6072a10ec4232bcd08661b482e50d421be4293829124aa1ae429641eb93ea27f450c8a09198e284a0dcc22b0f39053e10e8219061904ee1138f7e807734dc13640358bfa0f3485290bd2c8618fca548076803b00ec01a801d13b604ec2fd82bd29e63ba439f89c906f2278c34489cd0d4a0b6c7d785c8827700d400e89db0276277438b89e503721d1c0a7927113be17b481d89d6837300d400e813b00761c5c90f413b82764e740a7c9e5006a0074b23413ba73a279401d8035003a276c26289e3222e276485b89df0bda3e744eb403b93ae04ec4f2814f13be17b401a801d0cc60cac4f186a50d0a276c28a89d500761854a3d92ab113e0d9c0dc884d0909053e00e89db0276279428a89d5006a4294a7890b70b2627844eb8f9113b104ee01a801d13b64e7434c870f28be0dfca7989dd13c60d9c1bc89c51392144435289cd04661a244ea82db13ae51ec44e889b1e020d3427890dd0cf22784a7889de80770c9401a8717003a276c01d89dd0cc6144434c82bd0e1e517c1bf94f313aa278c1b38379138a272460586a5139a0b6c4eb852b28f60d3c44e863f0f8642948cb89de80770c9401a8717003a276c9ce832b13ca278c28a868513aa120c09d803b0a9a068c0d2856513be17b40a781eb037a275c2c986151b7507ae9e8861b0776199c4f0414fa99e047201dc13b0bfa120ca54803513c61a949ce89e50d0a151c25583bb079a0f0c4ef85ed0076227c44d884d0eaa159c82e81bb06ce136c89892ca807700ec01a413b890653fc2a581eb095500d601a89e6825b1bd49b086950d7241b4ad890d907a604b201ac035040a279201ac31b003a1bec01a933b027613144f1861d0e7a4aa413994ff0bfa272487681a304d2140403095d30c26277cad389c524ca278209dc01d006a27644ee812d088a278a01ac31b13921a3400e89db13ae104c37d88bd241e2774331803513aa552c2f984672a9254fc95188411122222424a84930a7e1ffc415813b1e2652842ce84f901a63d7403e87930f2a1e1c5a387eb029e4b8c12f83be806b11d401a8475003a1bec9078663092e0c6c4e4861d0dea121c4e595a706760b6472584a9138a043c05691d5041e0b2cb29827c8953220c85e89de890f007437d866306364cacad3833b1cdd11d600e920f0df6198c18d93612b4e530a18dc01d063611d4a5e852688eb00744ed920f13b211d44ea90990656278a23ac73d0c3a53fc24182731fa6068c07683d784520a2c255431b93ae00744ed936113c61a1418d920f0e7a2764882909713c227541eb85fd1dde3afa18dd36113c6277422289d9092e1b04479831b28c9111600e844513b50c6e4e68383003a1bec331936113c61a1435086f5092e028ca1a839b05ae12bc4c383ad138a0deca23831b272111c60a283831f1d1116222859300cd111600e89db00ce42644ea90a513be0bbc2ca888f13c2206ca93943688570b449e041b9a5961f342b740a3892e221201dd47b13ad007622284990076273421586950d724e84825873913be0e0c00e93231fba108420f84550736272423886e113890076222842b003a028c0db89d4814700742818145088a028c4f2842b2742277c34585ed0aa61ae444382d720960e0c01d89cd0a3e2774375861d13ae1bdc2078517130e27142ff93a90cda271c11786191ef2403a0dbc1590d72221c30e85fd037206da215c03b139a111400e852313b2147c4ee80a313ca18744eb84990dee278ca4b870313aa3f7484485fd085605149b589df0bda213c7ba89e113921afc21ac6a10372495201dc445003a148c4ec851f13ba028c4f289d70076412c4f1870324a6275201dc49921e6126400e84450e4e23cc4e489cb0a3e028c4f2841b0a0600ec03d89e306a2221a00ec445014627944eb9361245e278c4ea843513b21c0c00e89dc886b48bc222936113c6157405189e509321b0421a8455139200ec4e5401b8036235a222c44513ca446c0af95b6888b446c22289d524a656da222c5f32236278c37d89e713ae18549a783670672496c05544358a3a0b22216c15b016910ae1198237138a51344e3440b911e227487f41eb8a8a151c1e683c9023a4a240f542bb995a4a12123c247210e4e0415d4401849e4aea1fbd22f2c590fd62ec8e7c87c337546e782fb1c790f2e6448c81050e2ee21e0c23f07823f0c1b143c182c608fca3c43bda4b255821dac88d2ac10ea635d8f2c874f055c2da81ca8687153c0e5432f80ba05d200cc6f5003101160228da086571a543a284c5013e48b483b41b782aa056c0db866c86374ea4052842283e707cc61b431985a2526a184c37505ca1f34a0e91350a990be630e84a885e7223c42588930d52138c90e8118854708cc1b6814b1e4a13dc1a688330cb2224c38642a18296472c14ccf25111220ac27b428f8e3e226c7808a7910661832144c73d1fa509ce39e83dc84d308a487694ff05aa12f405684091f09098e1c091fb001508b62c8932d0b19087e0778486842b077c116420fa88e0caa105c61f0889064e0148192841304dc27442078df21b520d9c2e909bd018634e806080bf01d402f41a98bba09a20d0c6892045) (ReplayFast.packedGroup 6 0xe0600d83808993006c52b44b980362872258d2472ade1232254c0d5206902d605a8cf50a1a0d9420f8421094b0bb40154487a4164f7223ac47519ee04ac64d44758262317a237c3fd07fe3ab2090c121018e127c2374453986e034474b444ba30601da222c01b15d510fe00d8ae087c3006c57e428987c231f2139c4830c3a09cc1148288885318bc31d936a880b104c8b8889111125504af143d387a24e3a1e6d37f26aa15421dcc01b16462c02131c01b04c50336241861f17b203347c2437d8036508a147c01b15a9096e87a8b62840b081412d8b8304aa2de212dc25b04b2371a102cdd31c32095c5cb401b840a0ee400d8fdb0d321ebc1be8a45079a007400d92ed09660a3c1b385112712291a1e6c453003629321dcd4f307990816a79820507710f369ce801b149d05c60a292b282d705c40b543c3aac62b5a1dcc01b14b10e9e2958ea087271d1c36094648633186c03485b106310dfe57b93a115dd0d2661e90c521d509ae7fd88a30b9a2afa0cfcafb284a2b2200dc70f040a006c539801d00362bfc1bf8a15072a216444d8f0129163f6c546415f9076482207ed6511509006e9ce80fd13ba08143d78367033e006c0af814515da2a1c35282db071e0d247fd88a313822afa0cfcfdb0f5e0d9c102939d01fa277456c939d033d03f610280fc82fb05f465f8be70312360a07ec0fd273a00741bf87af06ce09ac16d95eb071e12cc50691c511363c041a48145003509ae13583291fb62972135c4531fb60dfc00e86a50d1209ac34c87af06ce12cc1c986d109c644e4541439390f23bac1bcd1ad14b909b6377826c869b39bc731842f17290d0e76c8ecd08523aaa1a0c14b00390cde30f965a866b2e345c88e54866752c494381f71ef90cbe259801c8637212c3e194b5279a0682038c125024e01c4013802503f208b2189c231046e27fa186d51f1e2a54e2111c32f02e5046e71c84571c6d025604a851d25260c3418d4095812a152428e93b706264a3c0d7409587c6147404a854d0a3a01747ad4095812a483ca03839e812b007404a811b280e411208dc51d2ada1cf43974095866a14748169293276e025411181650a3a17a42ed83331cea479c08d835d0155088e89a833b0446059426d43358a3a153218dc51d276e127ca5384d72006152a189c51d093e529c26b90030a990c3602e854e857b1c2438586570cb2171c27d834c857347647d895b30d650a4671f87251c6909de05f8a2884db0b7c1c384910ba2547c248948c80633f24902803117c5050e1ba814284d318947c1424d803a092683f850f1a8605e460a422b90ce33ba0bed58902fa52ba113c06b209d08766a68219983e05e46c641ef9a9a307c0c18cee83b7037c0ba41d5888209da0d7c2c90d65027e04f801c809301246be4171872e29da0b5d27914750576a12889f1fd505061b2816706b9027e6ae8db0810f189c31985ea80c307540308068802b04ec17286a10282193c04f815d00e200548958551227212ac0e5803726c90056172813b1e360d8c32795fb06e617fc9e09371262a442c30d9333010e16f400a840507710576172813b0282193c188809f05ca05c204fc13b0282057432685fd27721a8404f415d8276050478d8ce11ead05060a082e528720574895414185ca44ac0a08363048a4a440b5414185ca44ac09d86a102823d5cacc81af0ad60b0c25841418d4244e40a0415da52205d20a0c2e51e9e04ec2a895d11d8e154486b90db148504ee0ed8193028204ec0ae834283cf592c56a41db8276050419c852e835b420c07294550189064e0c9814105ca446435091ab0c5a18e437c936b09061a840f395e7058645020c9c141032604ec0e541938c7205040c986a10a921c520b8c3411e9d050617281410c3a00dc0c98f4f2ae205c41b98f452626330a0b8c19305ca3d3c9ec815d006e36a20aec19302870b9418941418df21a841729255093600dc0a082b50586050c66c8019107a053e91184aa82871a8492a849b19b2579a0a0c291094a3f449e9815d0c72141400c413b85ca1a84051819305ca4ecc0b8814f0bb60b940a183630282413c9bf8f570746338437c92ad20fa3cb426b82b9089604ec1b4852a829f1be40a1883d05ca0d8c7ab819319c20e8c2f5937f07ea053c0d693b282e31be40a186390c8a18b41728f570282064c310817106d2053c15c83a282e318e4350871482870b94350869f02e1050617286a1028605c43618245047e050403581930f8e4b849f0918b26661ba20a1cf5707460b941b1814100e2064c37c93b3035a187c7a7814326fe0ae441e82cb087e05d20d6c2e506c63d5c14f81ad1e5a498430081da828301ac0c982e50d421be431686450c7e18e43e3912b02823d5c1b1936b0746030c15c81ad1e5a07bc8c04141828201c411f8249048a3a148bf91730b06135c2a187148327064c0f5c3370f8d064e10c83350b76496410e912504320cd435085bb24fa0b940a78f6b032609143738739061a074419592dd0e22089c0f58ac715762b2455e958d158107ae0f58acb15ae2b5474c903a83d707ac1158a3b16024bac571422b9586226c3aa824d045628c451a82ef147109365368a7105de29d2115c393198e2be456e8aef1d321a2c40e422794de2bb45198ae7157e331c566421d84320cac03a806d0919064e2dd83350dce)) (q (ReplayFast.packedGroup 6 0x3e7c385956d1112483c41585c3029908161ca8204878328ec5188a2d1f3e28aa1dbc5351cdd0d2e17584a486834e4c093408382b6020c293430d891a3eea183c37707810aae0a582aa821f043c1384305871e0c32150c51305410bce9db83f685d302ac331407786f601da121c50319b1082e121820a83d70dd40f54269873209a20d4c5e703510ac639e92808003000461f42ab9e4a0d2c2e38b8e84af215c26441398272109a0ebc29d03ad09462fe95ec81074ae49cb85e107be020a125c843234d020e0a9808283871bac78287671111065e289836b05e50486342851309221aa403384e323ea1754261853d0a760fcc09c9482813f0e7c04f410382b61ed204fc52d1d4901e630a8f7280a71bac3aa847910dd01469168fa2809f1244864404d8d1e18b2024d04d25a62aaa022c76d0a2e4cfa020d1f707c100ce00e843f09b6137c1db84fa801b01e4a304005a46a1b04a2940018082497402082af05620a140228033241607fc0008051008653e40028e8d166a393470f8b9b1942132c26994dd009a39d46ed8f2d27761614b12908324ad00160ff920b000a44b408f806b2b7d00160ff8041055e0aac1428045000a00cc9058001004e009400f80ff0202040c061931f06ca01b407281fd0a9a027c91a86c325be012429c804716762dd40e185b7001a1002022c04103fe435c86a925d004a007c08082ab055e4afc061931f06ca48d40728044809b0134027805304ae58aa002c0410066482c000805124ba0a147148ba7000a55d46f2400580a20004020920b0066001492e82851c522e9c95d824f2519001602080332416010c92e8285055e3ad435082f103fe000402680511c5232a45d394dd1d02065c09082e9060e0c1489681c31bca095c00241979f6247646b08db525de5392090cb3d258501060cb91d70082065c8628d3b212601046bb8e091c0a14e40208d77032e037c5bf814503fe02c4090824b02f60072125c041164e013c47b850712a6301c4af86190826092a0cbc1ff0d5a01046bb82511bfe482c5bf804d009e0d0469d817b0aca065c3c987950f0e2d1c6df91eb0a2a382a1a0c6b503fd0946020920b16fe0a946f586b31aee0d040208659050a2c9c594800100a225fc49188bd0a0e254ca6e928d0c2a3c842fa8dfb04a20dd444f869f1dbe51644a64341808207fc1a092751a761ad611390b2868301040ff90fb068234ea359c1ff0d5b1a6c98f434192720d044af46a78cd61502022c54d208e01144b1469f870601046418659009a014c028892312be141c488897f0d1a207498440c181c2030434dc01f22591a6615793d483870134027805316ea35f463981c31add19ee74c87048cf3132428781c10a410b3e30f86f923f209a4167863b1bbd19ce2bc8e6e880f191c20395128cdb11249f245fb9ace061469443cb8bf62cd217acc2907960bd460e8df3050e384a311cea518ae062469444f584aa4022184c61f019a0f7495484f529fd01860d181a500c1064e1ea8375297a064c29783088c0b0db468044f58452102425e43c7a12212aa1b9d50906050ade5098a5306de13820e9c835112a13d20e6c399056d04b639c812c80bf056c8c6402b8c0a0dcc47790b903a6017c1e384bd0056055c9f840078c0a08fc17592b9039a001c311887e821f0b94888810f10fd0b4e169901a8b571d142d54077834605d48a080a500ed199e2ff86a105a2442c0cc857e80ef126c24e8d3500ed12362898f990eaa1e2482f44038a1e281c5069137142103c6916864501e2123403a8fa305aa23bc078848d00ea48b43228fd112a240047d182d5023e00541bb827106721234293922d08064e3a331c0d91499195689780c285e70bcc8e544798caa455a038c07117ad0fe6273889b06d611e47fb8efe8607070441d87c3235e3bec8cb8303042e0fe45d5465b8826185c5fe94c8871b08dc1c686170e35196691691928caf0e6431746438d3a4d1231ccf990eaa13d2306c5a90c1918be916952288df435c0df90d4827b3adc237813d1d8918b66de93251d4518ae6b28444849708c45fe94e282e743441b18173049602ba310ce511846062467945a58a0a29b428985a4816b056c05a401586ea005230dc37502860052306c61b0bf21a7478787a524da4faca55458f8c364fac806858f21e2330a300c4bd13d50a9e8a78276821f043c1538fbe8b570f8c2d545e199ea4f541b0835f0bc2092c1768fc48bf72cec32d45e98ee20ff44ae45d99ace34a40c18c568857187421545d18a82002a2e6d02b0a1917266b985048b7b0ce405542a38a260a8a2ddc245222506ce2fe8f4f061e19ec0d980a70c5a4dac0b945b58746463a2d2ca2514d229b49e189fc8b3b19cc00e44ff873e51841d1445589fe11521c9c6eb22dd006e00d83928573006c15c41e78036079a2cdc01b2ad502ae00d80aa81b3006c06c4591803658722c6c01b18ed161e00d95d88b07006ca2d4581803658022bdc01b23f515e600d8d708ae3006c5f5456f803656ca2b5c01b284115a600d8a92837b006c0de456780362c3a2b2c01b11a1150600d87468a43006c5794511803625d2287c01b142d143600d8ab68a0f006c4bb4505803629d227dc01b147113c600d8a9a89db006c58244eb8036296a270c01b15f1137e00d8a8e89b7006c56344d780362c02266c01b1611) (ReplayFast.packedGroup 6 0x573218ed0832bf50aee60f8e4d030e3532115c5bb06c9002641c851900123c2441b4219a45a12ac9c783ad227d082e5d789ee835b0ddc0d641bf89a62fca0d6c02b0e721d140d681f5039506b611f82d300561ce43a285ff20d63cbc1658641283221fa0b5c05d037e44b2050c4492a2a14ba041cc231ca218840c381811aa201746c8402b88a2001a00dc5ff018a06b47814007847e0ddc16985ff04e223bc1278007003218749168443003a012c19d802b00361cf4907952b1846049c679820d0306068c2a28d510856191cad781630812156c050402ba0b6006200dc00700360b2c134401b80360cec025801d00562b149f48a368057082c015801b000e0ddc19d804b003a110c2b585271dea4ae4041816b04022c3451e8df114f9082e19d804b04e20aea015c3e10037001c11f83770676012c2ff801905a600ac00d805120b6308c00e84db017213ea00dc23f06ee17fc00c844304e2006c2b591b9033619c434093df095d006e10c823f06ee0cec02585ff0032110c169827111de006c32c80c5041635341ac95af19b253ec2508884843308fc1bb833b009600742ff801908860b4c47781270a4e19640629395034e0c1c03986450c823d54399822b11b613b2015c33b0096110c138802b0a4e110c10c42bb888619ca015c33b0096110c138867300560cec025844304e205ac10cc5791cd5082e60f801d0432060c8968cee82d70f1c003823f06ee0cec025801d0bfe0064221840d0c3a0b4c13888ef20b615ac77a92b903363ffc0a28fc5040215e427c88331126429c5338a2b1be22aca015c443087e110c1388579000e08fc1bb804b06760f1c00e85ff0032110c206827100562ab45368ad90be6429c3558891111e1ffc42586d10baa2b2c0b58d8b0a72397c21c8645013251e20b5c23f06ee0b4c0d396611f8615ac8dc402b80a22ab45188ad9211a2af2003c04b000e082c01582bb047e0ddc16980c5003a110c138833b074605ac1e08c1501722aa428a8abc85770074025833b074605ac725420b8b0a082c7e1887e8417055c13888ef06ee08fc37c82cb27223c0c9d78bbb296e082c26a8314800f55b4211804b0992007428282d90d4a17fc1bb86f90b1a471444e87cb109646ec18e94b503ce078c2c993eb09c2172c2ca84fb0a420b2c30f869d000e421c2bf402b8a8212ac1bb82cb275e1be49d4861f0bfe09c41d782bb0056111a211c3e1088655b41388ab515be3e7c56243b3a0b6108ca5b83b32be9161622183770df243449ff93a92722110464845658d560b6490e805310f500ae34e8377248600aa28fc3f70015023604694ec848314b412084d3ab8657f2120c52d17e503fe0b780ff28e908f605695b5047a09042bf44a5984a2f1c25244cba45a3f4218cc5ff0c260c62261cea118a2062469144b79cea33ec0c48c2a894b2fa466044798c12193ca4d8ec284373a940c38c56807f00fc10d442799ce35040c18c1282a303d40a843f3870205d21e2c5030a3e0f121efc3750276232c8c787cd0dba43921e2d3a907410d7e25e854c8613175c79e41938946064c30d42f7835a512213bc3ad2622402a13ac19b257209d417683c484eb180ca5492b906be054c1e2427380960c948ba404b80f2027c39e80710096580a038c079013e1cf490783f305ee587c317807106120e6a04fd5a72c1e16441e395df013e587c2f990a90a2e036644887ff06ae528204fc0790b220f1c04f83f72112494c7ee82752c2605142f6905d11123c646fc8c750c4a3cf41178f751ff228fa04fd5df2c06104c04f85910a260f1c06c909f2c25027e2c883c72bbe580c2fe80790c3a144c138809f08b6471c17c814506ce4274a97409f84e6580a03cd5df2ada01e404f96030b220f1c37586151f3e104cb0f926704ea154c2f696210e324aac44f8367109a217424283df13f2094c1ab88a4813f16441e383f7012a577c53d8615255617b42f982752112587a03cc0792ada569cb0785410b220f1c0a686512c06040c822809e80f355b4b078591078e577c213961f1f3e1ecc28b828d2c0629541b7827700f1109eaef956d2b4e583c2a085910bfa109cb0186f724a2493c20d8263208a0e7ca4a93a9186e02e463a442789de144c90f44018be64db21fbc3670b790f1e342959e84e731d42c8851309de577c2d293c313f20ca450a4071ab4e1874317865704e6536439e85fd2bee002c1aa8071078e0444ad5860080e3569c916861d0c5e195c13994d90e7a17f4afb8c752bbe0f1c05c807087e703642c8814d07e6295451f868507ee587cad384012c1e144c65a88190eaa09c48bd89f888030d9c2c8814d01b20fcc52a868507ee587c20082f918ea17f430e922d147e569c08b862f0e7a5364afb85932bbe262c05c807114a510062c8814d07e628fcad3811701b2295434286a906ce124427786eb2ada46b41ca889d2bbe14bc37f814522320b5ca4e887087ef425c2c843f381b2164434683df04e2425cb0f43df8b220dbc50a83290b910bde2c8920f2bbe05341ef909705ee095a06cc59101b20dacb0642778b2217cc28b95df08ce222c38588930eae14ec4448eeb07e6103c44887d50ca6197c36383f708ba117c2e7861918ea569c0c08a73290e1adc13b814d07324a821fbc3d1096e4a6c0a643f3abbe55b430a96150e310f7e2c885f30a2a)))) (q (q (q (ReplayFast.packedGroup 6 0x7cc23d880f204a082465140eb8a96009c01dc0150a5d009e00a80e50a3a00740978123029e009c2a2810524b602ac131800b1e0605940754027804e126409791ed0aa1009e0a78123025e03d4072801d0a3a1bdc00a8531004e00a420f84dd02d6496c13183c5049e4ea401d8b150cde394409c80030c6209920b5c12f0aa1053e37b812f04ee0f349914123829e04bc0ad8122820b12640829352829f1264097855123da009c01485e2825f03d400e8745025e053c5628aa90d0a17cc92d83f7274e29a20a7c12f01ea039428e874514f6007430a947b11361d540a7816b0353496c055416ba4b60f1c38385f314fe23b4523414f81ca03d428e874514f651ec44d8755025e00ac592925b07ee050e1e38706825f136c072812f01ea14743a28a7b28f622743e580e50a3a0a3c00e925b02860e0c05a85868287132400e8a210a0904be3a283e08247126407285452646041620f96270dad00ee00e83491e4e00ea07ac32b002a55b2075c3a1196d039604a80e5073a0094953843d002a03941ce8021263e007492d88d7015605941cf84b681cb0254075839d0042030c072854c81d700740758b6302b63b9439e801d073e06fa075c39d004a048c03982f281d334e46058d2c818f451ca7491a0813f052c24886a905be09b408b8387038a1f2440c84c081130f1c384406d9a7a337c0c18c0e802b0cac044873d01d20074907802b00da00547d881270aa253fc0b6801f01d5005639e8015067609cc106406d8cae483c39e861d018a3fd492e80c700de01b40358023013e1792074c73d0112132c907853123b21514195814304e60cec0748c9319da397c73280f507f612ac87894671cb103a6907873d09960cac2a291d904e60cec25590f119e6325c72e8e6902a2398a05fc42f1c71022604481a30c3a1cf40d280e90a8a166431780bf2afe0cac00e920f07364f3c8ec8f03059a04140a7816908661cf4317839b1e060074abf861d0b324f3c166814f07021a84280829f29a20f5c39e83eb1abe4fe4907873d0a620fa4097816b1ad232f46358d5b0d9645520b5c16b0352060c9bb8d2a82d72ef40b58b5a825f07541148c4d18122d545e7812f048d08a60c18b671252343a0eacbe11ab224a45b641a9904a20444108b4701a2060c9a18b4908f5053e5bd82730af6109a082c08901d2151439e862f07363c0c90791d9034a0cac0d180bf279e18742cc957f0012058c5b981652abe0c2c139857b1c7a2e246468ce708ea38e42858c1281d348b4a9540bf811206940d1873d0c5e187491684ab0e563d642a292230c9e008c8d9931f07ea0e6a049c01d029602fc2b440698b6216bc0344089812605b40b7873d0c3a1bd404492a9020a03a41e581a9011620f42a84105a552193ca4d848b091203365e184aa8113024c0b7816d0012187437a808903aa12aa044c6f50c3a18bc39e822d012602240b6920b02de1c9c00e920f07021a84066806b263a27aa066c3dd1bbe18d42a8408982da09bc31b822901d20b546ef8089053619b40664093845a00245d8873d0aa2024ca7f82430c5e1c9c30e86f504ce1a84082863d029d099e133847929360fca049c62f045a1bd4004873d0aa253fc5d882430c52024c158829101d50ae61b582e8856318bc11687270dea002430e873d0aa218d408294ff0d4205d45d8824307020a469d4839a845b1cf42a741b7859652ca0acd14f1fda42a204fc6bf04590026004866923550026a6d861d0562496c00485230522101c0ad850302b217f40db8309292a0fdc1c0801d05720cec04f953282b3187400482b10522101c28184210bfe05540ac8f4b2a621bd49d4815b003a148c92d911b05720e6c19d809f02f9108692d82910012101c0ad801d0a4610840ba8da9241601ac8df83f7094a1c941314421a4b60a44203815b0701099e13283811b290996132826702e9101e30e8fdd2646176c210841f0796111c25543cb82da09bc9f24291a236002400e852324b6187415884ab07961cb41fb8c0b080e4d540b28b03013e0a4467381891825101e7ee93230bb6107c9358b2f088d0f2e004861d056212ac24c872507963f7499185db083e589c20343cb82ca002492d87250a3d002630e82b1093248bc9db800929fa44f2004c8d702aa4edc9178499001244f416493ee80131874158925b0e264d842ae85db003a4edc1fb849928fa235c91784ef0782059c00483cb25b20bca1e5c09f272900269b0861d21b64dfc0618c6f088e2d4c9ec809f18b60cd40048d79197e361c6368d85179a4fca004ce6b192a2e4c730853700110f0600e848702e909de2ed829d063900c61e38704800b00740188d55000a482c1e040058b3a00c48ed8ea1000a08ac29884391d2a0fec6aa80d7085e407c993422b8b3a10ac1158540800b18bc2ce803101c2069c039800504ee48d475091db1a06198474a81511d1a3ed4255427780e618bc37a9362848f00b406b842f264e2d1cabe422b887210ac11586410c4e18cc07083cb018a091c98f422b81c2069c0398f2f08720074a0c8661089209dc115904688930384797925925f509de74a8d03003a476c13b8e8d02a2358a21cc0e1085615240d38f2f0a8201cc31f866b26c510ae00e85fb1d49108e69485491a310f065b48185173505ae21783c081830304122816a878304dc34843af8a82) (ReplayFast.packedGroup 6 0x29b2059c60f071e0cb491b8fa9141a293444d837b059650fc89487550af2474a045c17b224501b614790af087d018620784110999017e1b3944500a20e6439c85590045001e003850c808f0dec0304007800e007201cc5130d0a065c271809f00ce47d42ea853d0a760fbc10b8330800f00e455c800714fe00540048aaf155a15e41518a07008e28ac7768ef30b9a222417782811561011e01c8ab9002a2abc0038a7f00122ab41518a07008e2ad439c860a808f00e455c8015001215e4556800714fe2abc37a82a3140e4ea42068ff31066224c16582a105de0d9c2e694911561001e01c805f157201b4004944500a2195c2bc8a470e722abc3468007164a011c05981d311121f3c41581cd1552078c951952f0cba1994533960b2ab60614190405f8072017c55c8015155d017e02f806d80722ae40048aac80bf14c4515803900be2ae4503861d06ee00ac11f85ff05a6412c39c8a67070601b416080f10c8e4abc2c98ab3052a2aa2036d5e92926526a02fc51327862aa201cc717016e0e8c036808b003a00e42868a0714564e94523837500be45ac2bc8aad028a092a05bc06d0116007401c850d048a281c53391ad11361d547828a47284e433c2bc8371155901b6045801d00721c5c195819300da222477591ad14cd022e01c801300720ddc11f82d30e2e110c2ff802b0df202dc9d482cb233e022c912801b035a463477a80c3088216e42b6831480370b2c1bb86f92752489411f82d30056595400d8c270b7102de38b80390886007428693ff028a2ab42bc824b145502ce023915d23ba27ea036c50d078e14340239667140d00e65338a7f0a1a00e49608a468073299c53f803900da128c55a406d94fe1434059806d0fbd02ce01c8ab507121ac428680b3140e44a4558868b0bda4612059c039156a446c2bc406d8c2a2aa2030c23b0bfe0b2c13d81d122160b4c03081fd073e52fa030c6a10b163dac2d6850901a9016e2bd815727ca00741b380290676012c111820c808f291c708850c8053000c011857b00524ad4a0f808f2cd100a60ed8003804615ec19d804b003a000c014862b0a823644ab696210b920e548d6889d0f96011c88c8d5105ae458a023d37f29bd00a62bd800327da055c141857b048a011c1ae82af0de6000c9f690db00b654ec01482b307ee01b42fc80610bd6192c999920b1f0a3362036cbf703c1016e2bd8245008e0d7415980230676012c00193ed21b6054c0ab83f7003a00348fc828300b601b4ad1825904aa2dda036c1df2c224ec202dca1913fa46b45038a0d1f12143a023c57b00064fb40ab835905d60d2c2bd855703be1bcc011800327da054c0068157028a0fdc00e920b008e016cab685c9040a100a02dc63b0539011e1418550800715ec19d804b008e008c9aa91190d324f54176912d24960a9402d806d054a1bcc8fc82ad26b237446798c971bee13d4001406d80960cec1428b951aa2504c001807d29b9016e17685470a9200348fc8e151a9a39847338cef1bea2e4c12c813107f602ea023c0e100960cec01186f30c5615040d38e6900e639bc29993631cc5008e023802326aa15ec00a802302a6055c004805b0cb20144a1c82690c82042c199852680b7012c02380152896016c4fa8047002a302c315800913f22834287851305124aec17a405b808e0054011800902c6302ca25805b003a01742e480f5016e02cc0368cdf1702384c6428115022615e40848425242501b612c8255050e2ddc95d8b7c80b72d3c12c8c0e804715ec92593d7008e00549a081f903b2512c025833b032203d401184c90a1e016c8eb801d01d2095403640e9803a03a45fd818319a5016e09f9587062e4c845a68259050e2df2011c57b008e4f5c19d804b003a172407a8391002a18ac00486f3078e368c289802313f24f0c5244023803a144c9eb805b002a18741b78a15004603dc088810723761a743e487550cf5008e0709433283e069c2ee85f90bfa008c0398363079e324207bd4d10ad607ba02dc01d0336016ca0f81c6808f05bc00e857b002a48b430e8009008e1cb407b82f90676012c16782230af204166c58e4b02fe33b207bc57b02ae054c02392b9245a187438990c5003a0cec025817d0446413c980806b098e02ba07aca2309f60dbc4fa40478af6012c19d835b02ae0054315861d0de603d42b581752816011a07ac1752816537a043c6e3010e1b92075c01d209e05f2050c0150bfa028206ac6e5075236ca03cca7b28f501862fc82f680770514a974013865600aa000c0010656009c01d80150a6214bc25a8219099e44b419d807901e6325c73481351cb900060d181a50a62152c1b48203000205a40b282c9095643c476a8bad1ace32bc75f937b01ee04dc1f8877d026a4b5c009865518ad00062a582c903460da410180011daa11940d285311f8612ac657817321e200bc0b18b0326fe3afc5d6842318ae032c2c440018346009c00a8001007603542a58369228212ac188849b0762018435140d58cee1a041f690471d4900eea5e803a8003068c0d282630632093c00e801501d612242a2836905a2080c00182c907ce2d1476a80011d7e0fc4657813701aa2eb40b48163241641446b383a10435035601780d52b2e12a2075c263003a069400a85311e06152c8c883a11d3e3a5c1fd80c508a603ac25a8219099e)) (q (ReplayFast.packedGroup 6 0x2edc4488f9b081a1eac1dd826101324bda029c009141a17d454295190e0e222478c905514d9006600c8a0900a62a04151801c80a70064504803b00622aec85b8ac100a61a14289917b111e1f0c00480370046292443485a480a71a14289917b111e1f0c00e82a3150200dc02f8039949221a453440198a2600ec34280310826006450585f5278645ec2468a2f11122064420887b105613e40a2804f150600e400e40198826144c01d868500a642dc74c867b254622444448495092620ac27c81450032013c00e814b13fd00660a290b71422154c74c88dd11be104c2fe861d0dea27d430c806516ca08bc1898239046a00640f880fb2a223ecc05c83650e4a314a029c4970826144c01d86850bea4f0c8bd92a31112199441590bd09f2051401d86850a2645ec44787c3003a0a8c0298a29146a00dc0118a230096465a029c7c30d821bd40278a8900a646c4522804b2cd5014e02784970ce245040af8a44809f17f430e845b238d00ee2fe861d00122b7c5628a150a2600741518a8d006e29548b88405111228dc415845b0076471a018c009096a013c07683e115be144c018800700a6021456285c31066224c1778af1015200d40208088810b00c4003804f001212d40768adf07c2004c01b8a15078e17d49528ac480a712d400a861d001248b4a944031896a03b402783e100122b7c8578833112600c41778af08063013c00484b501da2b7c857883311260f842f985130bf21c2c01883670502010491688f32ae60b0c15a81cf02c20062027c04f00a6021400380970b26138c3548009087e2b6c36694f111022b74a018abc812f00248528ada810b013c0048085087d014e0278009087e014c00380858e062af2029c04f001210fc2f6868709c61aa436284b5010a2b7402985930d9a21ec3aa8707012e019a029c04f0012138c0428add00a650da04bc0370d7e00241b39519015a511c899813121cd0216004884f1579014e0278009087e17b434384e30d521b141e880530d9a220443d8879109a1d5440b90e10e0e12fc1dd8067091e459a029c3d1009e002421f85ed0d0e138c35486c500a61b4443d88790eaa205c38384bf29ae019a029c5fd009e002421f85ed0d0e1b1430e86f5064a014c40c87550e0e0d9c0338037061e54649b58085012d019e21f81232cba00ac542405387a2013c004859515ba1afc27186a90d8a12d437a84bf091e04c405384350095013e27186a9009e144c02982ef1122223c449884d1036212c3ab8119115645240904053809e019c2c98685212e001c85285130922138c354896714e2159452880371512027c16f80531032210443d8120809f007427186a90d8a12d4004850503ce452404f804f1032205c26f80070f8221e400980370a1e008c264804b10d21a2407486d280470d9c01140658dd601920a7c44d007d04e62408b18826343c48db8481089904a6025833b1b220edc734410f869e15ac29240efaa3210fa076d361002a002429340cf802a002456c40c985720a8201cc2a311be237401c8a0a807f2e7c003402fa6820074293803f019200bc79780e123b2505426188cb086103260768130807f03bc087402f8a4e4d8401f81a7019203847688cab1cd638b47648c51005e04dc10983fb007a033c09c403f8a4e4d843628129027e07fc7688d23195639ac7168ec9005e084c06e83fb007e04e61629581074d04c6043832b1e5e0ed432083bc821f021c1958f2f077a18fc1da4087810e00542d540878026149c098956126c21be433a82c303960d9c1aa810f0d2a4a7498e8087095605b40358f648263149c9b0801d095643c4a0795610ac61274098937f06820902098c52726c212ac878834f003a19f426c8bc11d36340c1d38e9502a23a32091cda3087d043e00e83c106aa096a052cae30a26135a00dc445159a293c84d8ad88027004c015812d047e0ddc169802b003a006c33886770a5602940d695cf21664efc901846f037d029600d82e50cee19c400e810f047e0ddc16985ff0df24ffc165945527220724183905b014a2d8c1d996308037434443f81ad0035044e217800682170fdc6d14109a8f62af2083c8ed0039005e955871906ce15ec44f80ad0ba6213400b86d88117022c93940f7897a05d207ac4df0b0e0b6ca6392cc81e34294349859309c215c443b40e9a4de148206ac51301aa4e8492f8a9114b2286495d85f5046645c47b5819f112103562bd80d50e72412c1c1801d055629745228a8913fe0b642e088830b260c9437340d5952225fc52c8a1915ea097c8b840c38a260bbc57a85b30186168c2cd915d14b1030e1dc91dd143102ce061929901660de444d8f890c72001c1b394410af5030e54882a314320b2c0a580bb06ce166ca1f9129207d02ee0a5851305320af205bc2450a26187c908871f000e226c42185fd08b618e40a294ea8167144c0598245239e11c486740b3a532144c05989ff0bea297482291df24221a2cb0340b3a532144c2ff837b059608ec13d912903762a241ab9356808f1ce43a28ae3087e2b6400e80b7113a226c3e58755017629340618a85071e02cc1a38add141a3dac02381e314da3f9456540c38e722b8c3a28ad9003a02dc44d87550176293437c824506ea0b948e7813b219e232c7ea8529069d02ee21f868d246e2a1478290a9141a11fc00340b7a35a) (ReplayFast.packedGroup 6 0x2456c801d0046006400a809f150e00e43428023092200dc00c80150012004c5078a4f038600dc362833b0096008c25a80150012149c5984037803200542228019002a29bc3428023003a013c84b8007006e1aa400c801504da2a1a011c0430046006400a94bd149d010e00c80151599008e00a8019159a00e4011868905b6006400a800915b200740a58605141e010c877838714dd010e00c80150be617b400380a915c9008e3628019002a017c02182f10d8a008c027804900721a2400c8015141e599c44787cb109628cc02881cd03c629bc17886c5004600e400c86ab06520b6402994b5243a556c190800707fe40f4a9e404f8032033a024c019002a002456c803905e21b14024804f000d017e0158a8680a70b6419486ab00721bac34482f10d8a006401190b71d321c1c44787c310960bf417f94b5243a084409b83ff1e7613a407c88270726342c87c404f8032005400480430026008c85b8a0f15ca08c46f48abe8093006400a8abf0072145400c8015150e006400a800900264f0c5074043803200545434039802a006422240338be617b42fa800714e202a44fe403186521aac0f6955a803300540048019000e15e402486c1092e00c421f84db0066004c479850f003a13242fb84ab077652843fe87fb107620ac4008efb0dfa453c290814509f617e432191c700a221ac0e640338032001c01884db08ce002421f8061009200542bc84df0066024c00e904d106220d441987ff1ff6010ca508f130776026401c85cf00bd00e63ea861d08ba11841e880b1007208cc287822505964e44a59837b2be900e6004843f0dde1d94a00852100721382021c5c700bd00ce01884df09b600640038467001200cc27d8009087e17dc2f7850f0a420a0426482db018e007201cc69d232900c600c80070be60054004857900622af40278adf01b24532018c019000e012424b86c1009e002403f805300622b14560914d111e1f0c021801311e62824011803880870064003804f00622b148a6888910560192018c019000e01fc3ff88ad0faa55642f98049092e013c00a80090af200c423394a11e260eec0428685229a0c34951888f1112125424987c31056459c37e8257008600748c382a6808701f406984670012004c011801d02f241c422f861100862f7c3fa8b470ef21d2c04e930d05b9021600c8007002a00242bc807f0ffe17cc78980532ab2012424b86c1009e25c457885530d160214546801311e6285400e8a550046578c04d917119c628dc4478145028e471c16b8302810b0064027807f00a62bc43458553000e005400485790ffe17cc789809916ca28dc00e814b0546338c50a8367272101fe00c8007009e00540048579106222448a68ac51b5e417a029c0490d3a028c2fc855f0032556400385f30dd6125c360804f002a00242bc87ff0faa014c562846729423c4c1dd91950ae60dfc0d885550c22117403f84612b5a032c3f6876d013a093c9f1916511e62a32029c0490d3a028c00c80070be6125c00a80090af24534444882b010a119caa5830d09ca014a042c019000e453444786850092125c360804f002a00242bc8a69010a0a044798a091502456c00e40858d3a17e4524831b00460dac0158a8080cb00748c38a8080a71a742fc855f0be614e421b87c521561bf41dd849322ce42e42b983bf13da1fb41279404809300640278015001215e40038031051e255c4ac8acb15762b4c37585f32ab2119c342914d091a4a8c9d5830d212a2244447888910a221ec2478665092a124ca2b87ff0f8620ac9af8f1300920eec03e916700a62b3c1df85f90d3a42e48ca87e90b262b443a493fd0c2206ac2be40539496034c1478ad30d0a25644ab814d2cd61b3c972859f2065006600c804f83ea03b200cc03100120064054802b009e014c5658abb159e2a0c289841305de22244158ff30039014e00c802b009e014ca5e86c1015a02a42fe8425002a187400486f5003a5444032808506ce019c15c817505de2a0451493411122104c30c80b927061f54231953707a502162f685532082417444888890faa20ac78c8085150a2a0451489390a26181c8a3918924ee02e4a978239046a11b41d5849516ae1da49934085817602141c58a30810b13dc52691a5146101965788adb01922a22029d4bd015a02a42fe80150dea083c165822504764ea418a841d296e3d0498f810e809f0064056802b015200c4004843f07c2136c147852109be52f4264804f2882083c112801d06ce0e0c0dd814b0a0a06843df9144809f137c2888507001210fc27d8f230039006621280310032136c14790b70a42013c27d94bd001210fc20986ef0a1e17c42a982310c320cf4401885f108e0f842648efb28ee4c0c8c4801c809f42dc29084db07c2143c029803700a2073402784c90096054c932800d03ee1382029c3e1216e148434384df00a652f40114053803a002421f814b0a1e08cc85b85210be2104c28380530f5201943ec87dd106613f43328495297a132433c837280cb002421f814b0466017e80e850480a7052c4158f1909fa00ee3329198803300c4004803b0d0a00645658a0d003a014c54294f714d9014e0048685157a014c5188a0d0bea42dc01b805f149a050c5369579111e1f0c0d04053801242dc56d8a0d0bea08c430c8053006e293403381432af2))) (q (q (ReplayFast.packedGroup 6 0x102488740538012174403d80aa80a3014402488d70012056c0b281a90ba101460048049003a1504028851b00a6056c1cf405391ae0122028c00900921504028957f063a4c8c0ad81550119014600e8d331f96055485a831d0119012600480490a8214ac13f801480930024295801d0a82014402486232c7a04fca9b8ed9034e57ec95b8578809300242a0852b00a2014c5d68c572682007402484250bfa4cfc3b6877b00aa177c03085d91a5205942e88caf226a20bc7394061ac7a54dc326405f80120e8a02ac00909fd014600485410a562d148eb958726aa4c7c047861f0456024402485fd0bd5012600485410a562d1400381fb1d9a014402491d72afe0c7419b4049801215040248053801200742a0932102c604fc2ec4051801207ec003852b0a8217e42ff80512642039c1a180732715014600485411d9a001c024cbad085e3b62011c009073d006600480b30029005e004801706de17d400a8019000e145c8b888911112224c3ea8eeb1e321d5c0118049009e576c0458a90809f002456440498a2e1a3491b93a7223a297a011c0170032001c00a851722e2224c3ab88891dd622443ea836f0bea1a3401193a7223a29a2011c009002e006400380150a2e45c444887ff06de17d4ab68009002a001c28b8ac92bb652840c883bb0ada10ec004852b26a2021a00cc009002e0dbc2fa868d1e0a22247758019004648dc9d390471f6e297a011c009002e0dbc178824f00320e042e8868d002a2a4406a82db0c0a05c457140198012005c7828889105617f430f836f0bea005437c869728c2116c206801915c6144c436956d1faa2b5a00cc68d274e29b481d8a68802f1a3417880150046006400b80068047002411d82f1002a187c2ff804f0046012413894b90a56014c02a805121f609c42b74053801208eca5c82f104e2144c571923715090146004823b297214aca5f827105963e0401185ff0c3e015402893c721662dcc0ee40518bfe0144029405581c22d040eb405380122c841d78f4103190146905937f04f9013e165823b00923ef47c080a91ea5012600380150d1a01241788009073e0b2c2ac8fff297e482c1128f531e5a512493085a909621a9cb294049803200de221801280330024504828d1431005e0048017002a0064138804313fa283450c8395016d006600b8019001227fc91b8a18803300241cf8018802f002400b8ac90012005c01b80490d1a00540ac800704e22862024c0090d1a00541c28049000e145c85487bb112245f454e404980120e140248a9d143e4e8c2f680a91615012600483a5070a02e4024852b186a431406291d700d62fd2024c0090172005437b92b3083605148628c33186e00e450285d7015a094201cc0b90c32139c9d1836b0fae200c2e2853708c100de00b8033801228ea00bc68d002a48dc0198037235a226c3aa90a9000e005c5148271008627da00bc0150d1a48dc0198037235a226c3aa90a9000e1ac400b8039141a010e00486968073002400a868d235a226c3aa90a9000e22843c78395246e280c50083a5256602e40a290c5031630cc29a8c30802f005434690a9000e48dc1388617150a0024054827125664ed4922815507762a242f68016806f002400a89fd00720e5c8d1889f113622843ea87550f1e42a40038271015a298c1d28a5f2566449c05c8145218a11940c7818b16a211a40888191032a0204765820a8067005491b868d0a2600dc01c83972346226c3aa80330e0900e64fe8a29144e09c41468006806f1a343288513246e1ac41ca82d91ece46b48b4918523e220fc2058c71000e226c0a284f30b7e17b424987cb0c720d9c01b8a2904e2492ca518a10806f05240a38145006e00e48f9853e807346b444f87b1072a00e406e80d1052500e68d6889f0f620b641ca86b10072010c149829703ca0b1a021c2d902f2060c29e831f23760fec193916c8073534c3db87bd102a11dc02a83fb0e9a14f40f48177064500de1ca8a791ffa1ac47b48f1725e246240f281ed08d611b41ed87e7058d008e30f81b6803302a4107401580122bb40118ad9006e0054574801d0d4a471444e87cb00322b342488abf0c2a104c37f8305028a2a1c8c68a6f1442293a00cc009002a008c56c8aed088a00dc57491c51f12001c44d87550032125c85e8ae520ba0d9ca2094bd0c5500560118014806f002426c801c8047002492d83f7003a1bdc576844514de008c2218697020602d419c8b2506a23f647ea8ae880470024537925b149e2bb422292c1150d0066004801d14662bb400c802307aa2a1c5378237006e3c5c55f40378012006401183d52bf22ba45378a3303c607b47b58ae6804700245768a33003a11145278023150e09aca0640238012293c00c8aed146600742228443274a283a00dc0090a8230da00cc009002a1504222801d15b22bb45198397234e227c2958abf1d4a2d0c20995e300320e8200ac6c5002900660098a0e802b2ba400a802300122ba400a80190026283c34a862b010e4d0437c8529149e006c003927115ca07840e08dd71bca12ac0b483c918fe48b48db93671bba455466a40238032021c1ba81eb02764c84800802f0af212ec2fe922907be193200cc019003a2b645438acd277a29ba00cc00915d900560fa8ae88013002400a8019004604b45744023803200545378019002a) (ReplayFast.packedGroup 6 0xf84562868d0c2a01140158a150bea0dbcb0a92aa808b0f84546867f07f1010e00483e3098a0a3c55d8007004e3e7c5654035801201ec1f180848037002425a8035004e020400e80070036164c17880430346069422c80692462160c05b8ebf0d1a17cc84b80d500ce04449554043801212d401a80270102006c2a78008806b006c25a82f1006a098c0178009090617f4a14833902d21542017c009090600ba01ac0090906006c25a9127005f02042a5401b803600243a282f1000e009c018868d0be600d43579097005e2a1415c8d27157900d600480270062001c3a2808521320372017c02b0be612d484b8da30286222477580791579006e004862705e2007400d806500621abca1883f71e7a10b42c3871d11363c0407a81028037002400e863f096a164c017804f0036020406e898b011e16c42d7835e80370024a1895170776006a017c009003a48dc3578745096a164c017889f113a226c426885510961d5478280350aea3e44a838221141100d6004868d0c8218fc3a2859305e200d41389127151a2a1403886ce806b3c143468a1514261b3ca248a1120223a6494a402f803a01e48d68a68803701441b791ef24ce013200cc3811c69005e05182f1021633fc7b3801c802b14c4004c01b012207d400c80150012007400b828f09be4ef42824017802e006421f40158032005c004801b0122005400e802f235a1412017c43f051e1244376889f113a226c42a8f9900da001c28280f1008a148494584c88033006c04880170012006401780131596011c5188a0d0d5e185c38c889b0eaa3c145268375040e0b0c070402f802a010c00385170032005c004801b01222b2c023802f01f200d2021c019002e006c04880432a32043c15c8a848087006c04892710032005c004804714622a147f78ada805f011c0524019802e00bc00c80a90086005c00a851300fe3a82021c017005e0064044402f802a144c00b801b005e024200cc01b0122011c00c801c807317d450540178036446c0484009802a005c004801b012200e40fa802f805e021a01cc015002e002406e801d00ca006c04880b300fa030c0198ef31111005e00b925b00a5005e0278015003a019434680170066056400380cf0086051403e80a70072578201dc0a901123a8a01ad1c11996222406e8a85071a28c200dc01b0126012200dc1f5003500c603287450022132421f8097006a004c28780310076138403b85210a0a1244945889d235a007203bc69d2456190a01dc0650e8a0f84344868305b21412018c53109b601941f086a50992104ca3d889f113a1f2c01d84fb2a0a148430680b90a0a00c4270403b80ca0f84352947b113a212c3e587c3051e1324344801d0a0a163402582d9243a46eca5a955b022a164c1ff81e31e7652c417f830109c20974129815c806b1d1406540118e8a004407380ca80231d140518745002200ac03b4011803a00443a280c501ce008c06980ab0e3a52f444d9659068e297454181170102340a008c035002252f403d401186f600d4028836706ea04243a280850d0a599c444882b00fa08cc78c82f10a62007401d814b2a3e46640038415011602342068413082e0b8c170848300221d24aeb88150eee059c239810d18cd00d6084837b06ce1d140908a15141218547cf934f000e00d474c412186ea0d9c09086852cce2224775897d15020d9c1978108824304241ba83670e8a0cbc546410986f6283406e83670e8a2b7c35286852cce2224775810901b904761ec83ef220104661f28ade822318543078b06808b0dd409d81eb010e12ec195900100fe0f7c022410389e213aca4584b88077052c01d8f6c81fb03f408180070036043e056837b0d4244c411e8139023a55840d9888c820703f492d84250af103f692d801300ed03ee0588515019501de03b837b226617fc35084ad203215fc630844b033210a4000407780ee0dec05681390ccd03e62f992110d5e4614542951901621a2cb2e912915b5029607e80dc8013002405240c38012030a059c009016503b6004966881d3002421c40e78012064a070c0090b6903760048ae281b300241dc40d580120f0a069c009208d033e00492b2819700241be40c98012447a063c00918f503160049620817b0024b0240bb801202f205cc0090b0102de00495b881630024af940ab801250f2054c00917d9029e004919081470024ab6409f801206f204ec0090339026e0049118812f00242b34093801214b2048c0090a81023e0048afa811b00244bf408b801225ea044c009074102160048afe81030024297407f801214a203ec009152101ee0048ad680cb002426b405380122962028c009143101360048af48093005413f801b008a07ec240821f2ac1011677e8014803700242a080150092014402983d5073e411c0269341226a019400d8ea300f605540b2816300ba3d3c6518b9d1a0e0b9c985804506f901ee004852d003a4d7465b84d108a9019600486f726aa09dc9ae404d8012012402983d5208e1bdc2a0801518f655b430a8fb7113e1f5402680b104ee41c400385fd292a4aca026c0090092014c1ea9047073e00742a0804d0029014e0048541002a014c09440618012282452484db274a2b22029c0090092014c0ad816501561742029c00900920144296849f0a824acc0fd805302d24d740a7841f0dae)) (q (ReplayFast.packedGroup 6 0x3600a80030002003c05a800d01721a3401580bd0bea02ec1b3801305e2012c19d801b0a2a10048618e5f1cda22241fe882b20f2199424a91d11e763992006c003001e00ac000801305e2012c19d801b1c96391c00c800d0039006600a8e471c9e0ff4003801702ce05a46a18c8f1b06036c23e880f0ef64dec72440178bfa46d422790c527ce0594075400380120054000800f016a00ac37c800500260bc4025833b0036187c122801d0006005c00f8e4b1c8e003400385fd2552116c04085470282027c14e817d1716305426785611c890036212842f00322e2a001c00f048a187c015800100260bc4025833b00360d9c1b08e9d2572066c00181530cee0d2c80382bf001a4f940da8007066a0eb49a5401f8012003c00e82450c3e000405a802b0df2001400982f100960cec00d8017004210942fe94a92552027c22d93c901020a742a38141257612d45a5817d003e133c0168b39182e04f4011933f03021db46b58760804700545f38c1b0b2e2eca010c017003a001c00c801f0042008c60e8025020a1ad40b64025803a008c60e81650182352c0c28cec8047061c0c08d4b02ca362a010c01d085e008460c81870302351c0b28d86804300740118d8702f605fc6a3802119d5008e00485471cc5007e00e801f169e008c5b880c11e5606145b04023803a05ec0bf8b6b16c200860ab94c1209d007e0c381811e522dc200cd1f902ce05a41244017848a0d8495c819b1c7a38e40a9800d000e10bc5c491f927ca401a007c00100260bc4025833b0036003c8bb857b0702034c71a400f80020bc4025833b0152003c2bd8018801f002400a82f100960cec00080130152391c00d8e4f07fa392c002824f1ca2151c6c180db001e1094056847d171620345a39584801f0024178833b009602a40008e4b1ca2001c09780fa8003004c00d800122ee00dc044400180be0bc400f857b001e054c30f801b0002027c006829f059a54ec85281e08003002417883f70026006c00380170062193c000805a801f0024178801f0af60d9c00e824500061bcc30f800500960cec04d800f05da068c2a3811f29a1007e004861f000a004c178804b0676006c00f8021054a193c04f854727f50086004801b05e20cec0258013000a007c30f802100720d4c37c800f0a8e05a4954834d000d003e00a801d000a004c178804b0676006c659816d004612d4267813d004a003c6978c6d25923622012c01500862f6a011c009024a049c050943a801f0bc419d80130096566c002801d003600f40bc8d471a9e31946a4800f004a03cc9828203042207649ed400f802a35246329301024e351425a8457026a003c08e40219826350400e80230136109c0bc82ed225a360200fc0150c3e007406480231c7a38e40a9801f182603440108163191a54cc6c08fb1209e4c040998e3b096a01ac08d959524f500860048e3d003a088c5c49533085e151c9548006803f187c152920b013e044c5c4400580260bc4025833b0036001400f802121b6495c064802300be0154015800723f2000c5c480bf1c79008600f800500260bc419d801b008a008c02f8ce100560a94905809f0c96001c2fc802103c22d7a022d0f5003d00e6009801b05e202248bb8380803f001400982f100960cec00d801f003a008c02f82450072307a021cbb32592306a01cc015043a07bc896810106c605a401c8e611cd639c45c98ba307fa378480f9328807300546a58b6b1a8e353c06b842f0bd24d0a00fc015000a004c178804b0676006c06480230056007c0b1805d1cd638fc01c8e611ce22e4c5d183fd1bc2407c9a14039802a2d7400d82f1183230845a78bc517660ff406b842f02560bec23e8bfb101e4aec02b8c02803f1534004400585e2012c19d8005008600e2002c00500260bc4025833b0036482c8da80071bc22e4a002c2f1008a42d41788013008a0024071920b20b63fa41548ff5003e0b34023800501a6363c2a54047a25a05b2022c04b067600e4025833b0087007460f8e4d03120604677805d1b1900e615d801c8027002424182f100960cec00d8013008600e47618037008a150c770808901523942022c0090026120c178833b0096010c01c8ec3006e059c00480e50916007485980ff2729010e00485490906000201cc0090026122c178804b067600e42a190b3003a083404180c9044500e600480130906122c178804b0676007485981af2729004e009803900463384004802b0df212242458483019a05b2009c0090072120c24482f100960cec00d81a30a92151425e801d0046338402f80e50026140432485f9004206bca68402180360bc498f82af0042085201cc00905e2012c19d80390a92151400e8083263e1a6c074403985e2012c19d816d2416093201ac0270011006e00d80350d8a028c004801b006a0bc4021828f157618540228acb004e0fdca188039269d0116004828f0d1225f47cf889f1136001c426875524ce3c145678a0b0bda41741b384848087006c01a86c505e21a242c9804309b618540258dba8087002404a801b006a1a940218abd0c2a01140838a84808b002430a82f1012a1b1403386a50d1200ac50685f52555010e00d80350d4a1a24362859305e2010c022802b14123c14447884b00961b3a022c2f115020ae419740438d121b1430a8dbb05e2012a01ac0350086) (q (ReplayFast.packedGroup 5 0x141b38001001e1224003827903a203da003c0090002128c004800d004e00141b38001001e04ec06c800d000e00440658f9f018d003e004800506ce000c0058f1b28f2000400782e5001a001c00980ab004e03ec77b401389460022008c0ef0009003e004800b0c9e00040028367037215440d181a505160034005803f0007000c04c800d000e002c00080a3018a186c0658011016203ec00994bd0016000430d800e8027003400384110be6002c0028491222e21b47b78041151a20cc23288a11e063e2c51b40118012009c006c0090016001400084c50c36032c00980ad01560db40068a5d2a321bdc04a841b094e007400880d329c22a0a009c0090bfa120ca5484c5001600141b380012bae113420c86d7067e10240dc93b3097a018c7a7400b8012002c00040118012120c2fe8337011100160048001000a002e92d8010800b0014005800100260024a1681671fb900362778009001a0002009c009001b0044a5e802e800b00540098007001a00d400b80dd1de222247758004802f003400a86850026430c00340158026001c006803500060462009c001297a001c006803500f62b2c7cf8aba801f29ac541809d15a50036004803500020044001800b06ea032a000c0090002004c006803705d22914029801d004e003a009c0090002003401b82e9148a014c00e8483224e003e2598a4c801b00240008053099227e42fa800d001e131452a81430d4a2224775947b1491003e0008009000e00342648053004e293428a8f0b149100360008053003a1324085800d000e3d9c2e4400d8002007402984c9021627e49338a510aa60034511865b00c10036004800109920074029810b098a29549338a51078e17f4174836728aa0d142e4807114920e548f28615056e36ec0fb85930b1d00167af8abc80030024195800080070cac004400185e20004007802b000600340cd8017002a0014212804b0676007400991f9015e0064113817c80270074025833b044605f40828029085e2e22002c009002a10940078001001a066c015800500260bc4025833b034a151c057834c802b00240078001001a4ae400180050026006c00383452bae00542a381632b3203b200ac007001a003c00092b900560bc4009827503be0cec02c8015001e00ac1788001001a4ae4009800704ea077c00b800300960cec00d80bd017217d41b78e411b9636041fe96190382036c23e85a714e2203c3fb85a10aea08046f781ed0aee4d3c0194017801a000c000800f0056004c178804b0676391c71c80bd06de02e2006c0030002003c015801305e2012c19d801b001a001c00b816702d2007400cc0df0491) (ReplayFast.packedGroup 2 0x90006001c006800506ce00040058489001d002e000800506ce003400380030016003e0048b85097a3652005c00900de002c0398003000e4e1c2cc8075065600040018007000a0d9c9e78b7a800700141b380032722000407e8451001600ea003c0090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29929 : (runProg 6 (evenMask 217) (s29929,get4 s29929 0) p29929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h74 h78 h79 h91 h96 h103 h106 h108 h110 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29929 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z969 u91 91),(R Z5104 u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),(R Z6958 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2784 117),(R Z7604 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3862,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1127,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1127,Z1127⟩,⟨(R u120 Z2068 120),(R (R Z7103 u74 74) u110 110),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2944 121),(R (R Z7760 u47 47) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4224,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1312,(R (R Z5652 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2334,(R Z7261 u110 110),Z2334,Z2334⟩,Z3177⟩,⟨⟨Z713,(R (R Z4468 u32 32) u96 96),Z713,Z713⟩,⟨(R Z1548 u96 96),Z6818,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2645,Z7434,Z2645,Z2645⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R Z5193 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),Z6990,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2843 117),(R Z7666 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z251,Z3885,Z251,Z251⟩,⟨Z1161,Z5553,Z1161,Z1161⟩,⟨(R u121 Z2123 121),(R (R Z7142 u47 47) u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7791 u47 47) u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4303,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1365,(R Z6224 u47 47),Z1365,Z1365⟩,⟨Z2433,(R (R Z7286 u64 64) u108 108),Z2433,Z2433⟩,(R Z3237 u47 47)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4596,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6868 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2689 u56 56),(R Z7458 u47 47),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3759,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5316 u91 91) u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1957,Z7020,Z1957,Z1957⟩,⟨(R u120 Z2903 120),Z7695,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4076 u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1182,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1182,Z1182⟩,⟨(R Z2212 u47 47),Z7192,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3037 121),(R Z7832 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4387,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z6692 u47 47) u110 110),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7343,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3302⟩,⟨⟨Z882,Z4724,Z882,Z882⟩,⟨(R Z1738 u42 42),Z6902,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2722 53),(R Z7500 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1101,(R Z5422 u91 91),Z1101,Z1101⟩,⟨(R Z2001 u47 47),(R Z7044 u74 74),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2926 57),(R Z7720 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4140 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1253 57),(R (R Z5630 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2247,Z7232,Z2247,Z2247⟩,Z3100⟩,⟨⟨(R Z651 u79 79),(R (R Z4440 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1497,Z6753,Z1497,Z1497⟩,⟨Z2576,(R (R Z7389 u47 47) u108 108),Z2576,Z2576⟩,Z3353⟩,⟨⟨Z916,(R (R (R Z4986 u32 32) u79 79) u96 96),Z916,Z916⟩,⟨(R Z1813 u103 103),(R Z6927 u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2745 117),(R Z7554 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),(R Z6966 u108 108),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2788 117),(R (R Z7624 u47 47) u108 108),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3873,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1137,(R (R Z5515 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u120 Z2073 120),(R (R Z7114 u74 74) u110 110),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2950 57),(R (R Z7767 u47 47) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4244,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1325,(R Z5730 u103 103),Z1325,Z1325⟩,⟨(R Z2344 u110 110),Z7266,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z3181 u64 64)⟩,⟨⟨Z722,Z4496,Z722,Z722⟩,⟨Z1566,Z6829,Z1566,Z1566⟩,⟨Z2659,(R Z7439 u108 108),Z2659,Z2659⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R Z5222 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1935,(R Z6997 u110 110),Z1935,Z1935⟩,⟨(R u120 Z2891 120),(R (R Z7679 u47 47) u108 108),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z264,(R (R Z3922 u32 32) u96 96),Z264,Z264⟩,⟨Z1165,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1165,Z1165⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R Z7164 u47 47) u74 74) u108 108),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u57 Z3002 57),(R (R Z7814 u64 64) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z546,(R (R Z4328 u91 91) u103 103),Z546,Z546⟩,⟨Z1398,(R Z6439 u47 47),Z1398,Z1398⟩,⟨(R Z2450 u79 79),(R (R Z7291 u47 47) u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3257⟩,⟨⟨(R u1 Z814 1),Z4616,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R Z6878 u47 47) u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2693 120),(R Z7470 u110 110),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,(R Z7026 u64 64),Z1969,Z1969⟩,⟨(R u120 Z2907 120),(R Z7700 u108 108),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z334,(R Z4096 u79 79),Z334,Z334⟩,⟨Z1211,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1211,Z1211⟩,⟨Z2228,(R Z7197 u108 108),Z2228,Z2228⟩,⟨Z3068,(R (R Z7837 u47 47) u110 110),Z3068,Z3068⟩⟩,⟨⟨Z614,Z4416,Z614,Z614⟩,⟨Z1470,Z6714,Z1470,Z1470⟩,⟨Z2500,(R Z7348 u108 108),Z2500,Z2500⟩,Z3317⟩,⟨⟨Z892,(R (R (R Z4939 u32 32) u79 79) u96 96),Z892,Z892⟩,⟨(R u106 Z1749 106),Z6908,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2726 53),(R Z7511 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3823,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1110,(R (R (R (R Z5432 u32 32) u91 91) u96 96) u103 103),Z1110,Z1110⟩,⟨Z2034,(R (R Z7065 u47 47) u74 74),Z2034,Z2034⟩,⟨(R u121 Z2930 121),(R (R Z7726 u64 64) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4156,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R (R Z5635 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u42 42),Z7239,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3104 u108 108)⟩,⟨⟨(R u78 Z692 78),(R (R Z4448 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1505,(R Z6761 u47 47),Z1505,Z1505⟩,⟨Z2598,(R Z7397 u64 64),Z2598,Z2598⟩,Z3372⟩,⟨⟨Z928,(R Z4994 u79 79),Z928,Z928⟩,⟨(R Z1817 u103 103),Z6936,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2751 117),(R Z7566 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R (R Z5121 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),(R Z6981 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2818 53),Z7633,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R (R Z5520 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u57 Z2095 57),(R (R Z7123 u74 74) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2973 121),(R Z7782 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z493,(R (R Z4263 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1338 u74 74),Z6033,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2350,(R Z7274 u110 110),Z2350,Z2350⟩,Z3206⟩,⟨⟨Z758,(R Z4524 u103 103),Z758,Z758⟩,⟨Z1570,(R Z6835 u110 110),Z1570,Z1570⟩,⟨Z2665,(R Z7443 u64 64),Z2665,Z2665⟩,Z3467⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5239 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1940,(R Z7004 u108 108),Z1940,Z1940⟩,⟨(R u120 Z2895 120),(R (R Z7686 u47 47) u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z281,(R Z4052 u79 79),Z281,Z281⟩,⟨Z1174,(R (R Z5592 u32 32) u96 96),Z1174,Z1174⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z7173,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u57 Z3012 57),Z7821,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4348 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),(R Z6521 u47 47),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2454,Z7298,Z2454,Z2454⟩,Z3261⟩,⟨⟨(R u65 Z845 65),Z4632,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z6886 u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2699 120),(R Z7476 u47 47),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3786,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1079,(R (R Z5346 u32 32) u96 96),Z1079,Z1079⟩,⟨(R Z1975 u110 110),(R (R Z7031 u47 47) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 Z2911 120),(R Z7704 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4115 u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u120 Z1221 120),(R (R Z5620 u32 32) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2234,(R Z7201 u64 64),Z2234,Z2234⟩,⟨(R Z3075 u64 64),(R (R (R Z7843 u47 47) u108 108) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4425 u32 32) u96 96) u103 103),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1474,Z6722,Z1474,Z1474⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7352 u64 64),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3325⟩,⟨⟨Z901,(R Z4971 u79 79),Z901,Z901⟩,⟨Z1765,(R Z6913 u110 110),Z1765,Z1765⟩,⟨(R u53 Z2731 53),(R Z7521 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3837,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1117,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1117,Z1117⟩,⟨Z2045,(R Z7075 u74 74),Z2045,Z2045⟩,⟨(R u121 Z2934 121),(R Z7730 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4172,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R (R Z5640 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2302,Z7246,Z2302,Z2302⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4459 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6782,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2610,Z7409,Z2610,Z2610⟩,Z3380⟩,⟨⟨Z940,(R Z5034 u79 79),Z940,Z940⟩,⟨(R u4 Z1827 4),(R Z6941 u108 108),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),Z7579,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R (R Z5126 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z6986,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2822 53),Z7643,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z228,Z3881,Z228,Z228⟩,⟨Z1156,(R Z5539 u103 103),Z1156,Z1156⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7128 u74 74),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7787 u108 108) u110 110),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z514,Z4280,Z514,Z514⟩,⟨Z1349,(R Z6098 u64 64),Z1349,Z1349⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z7280 u47 47),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z780 u14 14),(R Z4544 u103 103),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1594,(R Z6847 u64 64),Z1594,Z1594⟩,⟨Z2674,(R Z7452 u64 64),Z2674,Z2674⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3746,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1039 53),(R (R Z5245 u32 32) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1948,Z7010,Z1948,Z1948⟩,⟨(R u120 Z2899 120),Z7691,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z301,(R Z4068 u79 79),Z301,Z301⟩,⟨Z1178,(R (R Z5597 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2198,Z7182,Z2198,Z2198⟩,⟨(R u121 Z3026 121),(R (R Z7826 u64 64) u108 108),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4371 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6652 u64 64),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2472,Z7309,Z2472,Z2472⟩,(R u120 Z3295 120)⟩,⟨⟨Z859,Z4684,Z859,Z859⟩,⟨Z1706,(R (R Z6897 u74 74) u110 110),Z1706,Z1706⟩,⟨(R u120 Z2709 120),(R (R Z7482 u64 64) u108 108),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3795,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,(R (R Z5351 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1990,(R Z7036 u64 64),Z1990,Z1990⟩,⟨(R u57 Z2918 57),(R Z7714 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4128,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),(R (R Z5625 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u108 108),Z7221,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3091,(R (R (R Z7850 u47 47) u64 64) u110 110),Z3091,Z3091⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4435 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1485,(R Z6728 u47 47),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7378 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3339⟩,⟨⟨Z911,(R (R (R Z4982 u32 32) u79 79) u96 96),Z911,Z911⟩,⟨Z1787,Z6917,Z1787,Z1787⟩,⟨(R u117 Z2737 117),(R Z7530 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3593⟩⟩,⟨⟨⟨Z175,Z3858,Z175,Z175⟩,⟨Z1123,(R (R Z5462 u91 91) u103 103),Z1123,Z1123⟩,⟨(R Z2054 u56 56),(R Z7083 u74 74),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2940 121),(R Z7747 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4204 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1302,(R (R Z5645 u32 32) u96 96),Z1302,Z1302⟩,⟨(R Z2319 u47 47),(R Z7253 u110 110),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z707,(R (R Z4464 u32 32) u96 96),Z707,Z707⟩,⟨(R u78 Z1536 78),Z6797,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2623,Z7423,Z2623,Z2623⟩,Z3413⟩,⟨⟨(R Z964 u91 91),(R (R Z5075 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),(R Z6945 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7593 u110 110),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,Z5107,Z970,Z970⟩,⟨(R u68 Z1851 68),Z6960,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2785 117),(R Z7617 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3864,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1128,(R (R Z5512 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u120 Z2070 120),(R (R Z7104 u47 47) u74 74),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2945 121),(R (R Z7762 u64 64) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4228,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,Z5685,Z1313,Z1313⟩,⟨Z2336,(R Z7262 u47 47),Z2336,Z2336⟩,Z3178⟩,⟨⟨Z716,(R Z4472 u103 103),Z716,Z716⟩,⟨Z1553,Z6820,Z1553,Z1553⟩,⟨Z2646,Z7435,Z2646,Z2646⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R Z5195 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1919 u103 103),(R Z6991 u64 64),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2845 117),(R Z7672 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3886,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1162,Z5559,Z1162,Z1162⟩,⟨(R u121 Z2125 121),(R (R Z7144 u64 64) u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2999,(R (R Z7793 u64 64) u110 110),Z2999,Z2999⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4319 u32 32) u91 91) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1367,(R Z6284 u47 47),Z1367,Z1367⟩,⟨Z2439,(R (R Z7287 u47 47) u110 110),Z2439,Z2439⟩,Z3243⟩,⟨⟨(R u78 Z797 78),Z4600,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z6871 u47 47),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2690,Z7459,Z2690,Z2690⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5325 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1962,(R Z7021 u64 64),Z1962,Z1962⟩,⟨(R u120 Z2904 120),(R Z7696 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4080 u79 79) u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),(R (R (R Z5603 u32 32) u96 96) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2213,Z7193,Z2213,Z2213⟩,⟨(R u121 Z3039 121),(R (R Z7834 u47 47) u108 108),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4388,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1446 u96 96),(R (R Z6705 u47 47) u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2488,Z7344,Z2488,Z2488⟩,(R u120 Z3304 120)⟩,⟨⟨Z885,Z4732,Z885,Z885⟩,⟨(R u106 Z1743 106),Z6904,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2723 53),Z7501,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3806,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,(R Z5423 u91 91),Z1103,Z1103⟩,⟨(R Z2003 u47 47),(R (R Z7050 u47 47) u74 74),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2927 57),(R Z7722 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4143,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),(R (R Z5631 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2248,(R Z7235 u47 47),Z2248,Z2248⟩,(R Z3101 u108 108)⟩,⟨⟨(R u78 Z680 78),(R (R Z4443 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1498,Z6757,Z1498,Z1498⟩,⟨Z2581,(R (R Z7392 u47 47) u110 110),Z2581,Z2581⟩,Z3355⟩,⟨⟨Z917,(R (R (R Z4988 u32 32) u79 79) u96 96),Z917,Z917⟩,⟨(R Z1814 u103 103),(R Z6929 u47 47),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2747 117),(R Z7556 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3688,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R (R Z5118 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R Z6967 u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),(R (R Z7627 u47 47) u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3874,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1141,(R (R Z5516 u32 32) u96 96),Z1141,Z1141⟩,⟨(R u120 Z2076 120),(R (R Z7117 u64 64) u74 74),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2951 57),(R Z7768 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4248,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1335 u74 74),(R Z5742 u103 103),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R Z2345 u110 110),(R Z7269 u47 47),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z729 u47 47),Z4504,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1567,Z6830,Z1567,Z1567⟩,⟨Z2660,(R Z7440 u110 110),Z2660,Z2660⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R (R Z5235 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,(R Z6998 u47 47),Z1937,Z1937⟩,⟨(R u120 Z2892 120),(R (R Z7681 u64 64) u108 108),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u78 Z268 78),(R Z3930 u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1167,(R (R Z5589 u32 32) u96 96),Z1167,Z1167⟩,⟨(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),(R (R (R Z7167 u47 47) u74 74) u110 110),(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110)⟩,⟨(R u57 Z3003 57),(R (R Z7816 u47 47) u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4336 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1403,(R Z6448 u64 64),Z1403,Z1403⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7292 u64 64),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3258⟩,⟨⟨(R u1 Z823 1),Z4624,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1674 1),(R (R Z6880 u64 64) u110 110),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2694,(R Z7471 u47 47),Z2694,Z2694⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5343 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1971 u110 110),(R (R Z7028 u47 47) u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2908 120),(R Z7701 u110 110),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4100 u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1212 120),(R (R Z5617 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2230,(R Z7198 u110 110),Z2230,Z2230⟩,⟨Z3072,(R (R Z7839 u64 64) u110 110),Z3072,Z3072⟩⟩,⟨⟨Z615,(R (R Z4421 u32 32) u96 96),Z615,Z615⟩,⟨Z1471,Z6716,Z1471,Z1471⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7349 u110 110),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3319⟩,⟨⟨Z895,(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),Z895,Z895⟩,⟨(R u106 Z1752 106),Z6910,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2727 53),Z7512,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3830,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1114,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1114,Z1114⟩,⟨Z2035,(R (R Z7067 u64 64) u74 74),Z2035,Z2035⟩,⟨(R u121 Z2931 121),(R (R Z7727 u47 47) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4160,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R (R Z5636 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u42 42),Z7242,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R (R Z4449 u32 32) u96 96),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1507,Z6768,Z1507,Z1507⟩,⟨Z2602,Z7400,Z2602,Z2602⟩,Z3373⟩,⟨⟨Z932,(R Z4995 u79 79),Z932,Z932⟩,⟨Z1818,Z6937,Z1818,Z1818⟩,⟨(R u117 Z2752 117),(R Z7575 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R (R Z5122 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),Z6982,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2819 53),(R Z7639 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3878,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1153,Z5530,Z1153,Z1153⟩,⟨(R u57 Z2100 57),(R (R Z7124 u74 74) u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2974 121),(R Z7783 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z499,(R (R Z4264 u32 32) u96 96),Z499,Z499⟩,⟨(R Z1339 u74 74),Z6065,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2351,(R Z7275 u47 47),Z2351,Z2351⟩,(R Z3207 u110 110)⟩,⟨⟨Z765,(R Z4528 u103 103),Z765,Z765⟩,⟨Z1571,(R Z6836 u47 47),Z1571,Z1571⟩,⟨Z2666,Z7444,Z2666,Z2666⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5240 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1941,(R Z7005 u110 110),Z1941,Z1941⟩,⟨(R u120 Z2896 120),(R Z7687 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z289,(R Z4056 u79 79),Z289,Z289⟩,⟨Z1175,(R (R Z5593 u32 32) u96 96),Z1175,Z1175⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),Z7177,(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110)⟩,⟨(R u57 Z3013 57),(R Z7822 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4352 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1419 u32 32),(R Z6568 u64 64),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2465,Z7300,Z2465,Z2465⟩,Z3263⟩,⟨⟨(R u65 Z849 65),Z4644,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z6890 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2703 120),(R Z7478 u64 64),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3787,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1081,(R (R Z5347 u32 32) u96 96),Z1081,Z1081⟩,⟨(R Z1976 u110 110),(R (R Z7033 u64 64) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2914 57),Z7706,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4116 u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u120 Z1224 120),(R (R Z5622 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2235,Z7204,Z2235,Z2235⟩,⟨Z3076,(R (R (R Z7845 u64 64) u108 108) u110 110),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1475,Z6725,Z1475,Z1475⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7361 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3327⟩,⟨⟨Z903,(R Z4977 u79 79),Z903,Z903⟩,⟨Z1771,(R Z6914 u47 47),Z1771,Z1771⟩,⟨(R u53 Z2732 53),Z7522,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3839,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1118,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1118,Z1118⟩,⟨(R Z2051 u56 56),(R Z7076 u74 74),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z2935 121),(R (R Z7731 u47 47) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z387,Z4180,Z387,Z387⟩,⟨Z1299,(R (R Z5641 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2313,(R Z7247 u64 64),Z2313,Z2313⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R Z4460 u32 32) u96 96),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1531,Z6787,Z1531,Z1531⟩,⟨Z2611,Z7412,Z2611,Z2611⟩,Z3384⟩,⟨⟨Z942,(R Z5040 u79 79),Z942,Z942⟩,⟨(R u4 Z1828 4),(R Z6942 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2761 53),(R Z7584 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z5130,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),(R Z6987 u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7648 u110 110),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨Z1157,(R Z5540 u103 103),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7132 u74 74) u108 108),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2979 121),(R (R Z7788 u47 47) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z515,Z4284,Z515,Z515⟩,⟨Z1358,(R Z6100 u64 64),Z1358,Z1358⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z7282 u64 64),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R Z4548 u103 103),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z6853 u47 47),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2675,Z7455,Z2675,Z2675⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3749,Z88,Z88⟩,⟨(R u117 Z1053 117),(R (R Z5246 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1949,(R Z7015 u64 64),Z1949,Z1949⟩,⟨(R u120 Z2900 120),(R Z7692 u108 108),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z302,(R (R (R Z4069 u32 32) u79 79) u96 96),Z302,Z302⟩,⟨Z1179,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1179,Z1179⟩,⟨Z2204,(R Z7185 u47 47),Z2204,Z2204⟩,⟨(R u121 Z3027 121),(R (R Z7827 u47 47) u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4372 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z6664 u47 47),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7329 u47 47),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3296⟩,⟨⟨Z864,Z4688,Z864,Z864⟩,⟨Z1712,(R (R Z6898 u47 47) u74 74),Z1712,Z1712⟩,⟨(R u120 Z2710 120),(R (R Z7483 u47 47) u110 110),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3797,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1093,(R Z5371 u103 103),Z1093,Z1093⟩,⟨Z1996,(R Z7038 u74 74),Z1996,Z1996⟩,⟨(R u57 Z2920 57),(R Z7715 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4136,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),(R (R Z5626 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2239 u108 108),(R Z7224 u47 47),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3093,(R (R Z7851 u64 64) u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4436 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1487,(R Z6730 u64 64),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7382 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3341⟩,⟨⟨Z913,(R (R (R Z4983 u32 32) u79 79) u96 96),Z913,Z913⟩,⟨Z1789,Z6921,Z1789,Z1789⟩,⟨(R u117 Z2740 117),(R Z7536 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3859,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1124,(R Z5478 u91 91),Z1124,Z1124⟩,⟨(R Z2055 u56 56),(R Z7086 u74 74),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2941 121),(R Z7753 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4208,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,(R (R Z5646 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2320,(R Z7254 u47 47),Z2320,Z2320⟩,Z3158⟩,⟨⟨Z708,(R (R Z4465 u32 32) u96 96),Z708,Z708⟩,⟨(R u78 Z1543 78),(R Z6803 u47 47),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2634,Z7428,Z2634,Z2634⟩,Z3415⟩,⟨⟨Z966,Z5076,Z966,Z966⟩,⟨(R u4 Z1836 4),Z6948,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7594 u47 47),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3683,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z973 4),Z5114,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),Z6962,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2786 117),(R Z7620 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3866,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,(R (R Z5513 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2071,(R Z7107 u74 74),Z2071,Z2071⟩,⟨(R u57 Z2947 57),(R (R Z7763 u47 47) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4232,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1315,(R Z5723 u103 103),Z1315,Z1315⟩,⟨Z2339,Z7263,Z2339,Z2339⟩,(R Z3179 u64 64)⟩,⟨⟨Z717,Z4484,Z717,Z717⟩,⟨Z1564,Z6823,Z1564,Z1564⟩,⟨Z2649,Z7436,Z2649,Z2649⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z6992,Z1924,Z1924⟩,⟨(R u117 Z2847 117),(R Z7675 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z262 78),(R Z3898 u79 79),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1163,Z5563,Z1163,Z1163⟩,⟨(R u121 Z2126 121),(R (R Z7155 u47 47) u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3000 57),(R (R Z7795 u47 47) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4320 u32 32) u91 91) u96 96),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1394,(R Z6340 u47 47),Z1394,Z1394⟩,⟨(R Z2448 u103 103),(R (R Z7289 u64 64) u110 110),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3247⟩,⟨⟨(R u78 Z799 78),Z4604,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z6873 u64 64),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2691 u56 56),(R Z7460 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5327 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,(R Z7023 u110 110),Z1963,Z1963⟩,⟨(R u120 Z2905 120),Z7698,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4088 u79 79),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5605 u32 32) u96 96) u103 103),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2215 u47 47),Z7195,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3052,(R Z7835 u108 108),Z3052,Z3052⟩⟩,⟨⟨Z599,Z4400,Z599,Z599⟩,⟨Z1447,(R (R Z6708 u47 47) u64 64),Z1447,Z1447⟩,⟨Z2489,Z7346,Z2489,Z2489⟩,(R u120 Z3307 120)⟩,⟨⟨Z887,(R (R (R Z4908 u32 32) u79 79) u96 96),Z887,Z887⟩,⟨Z1744,Z6906,Z1744,Z1744⟩,⟨(R u53 Z2724 53),Z7502,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3808,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1104,(R Z5424 u91 91),Z1104,Z1104⟩,⟨Z2030,(R Z7057 u74 74),Z2030,Z2030⟩,⟨(R u57 Z2928 57),(R (R Z7723 u108 108) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4144,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R (R Z5632 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2259,(R Z7237 u64 64),Z2259,Z2259⟩,(R Z3102 u108 108)⟩,⟨⟨(R u78 Z681 78),(R (R Z4444 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1499,Z6758,Z1499,Z1499⟩,⟨Z2582,(R (R Z7394 u64 64) u110 110),Z2582,Z2582⟩,Z3357⟩,⟨⟨Z922,(R (R (R Z4989 u32 32) u79 79) u96 96),Z922,Z922⟩,⟨Z1815,(R Z6931 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2748 117),(R (R Z7558 u47 47) u108 108),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R (R Z5119 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,(R Z6970 u64 64),Z1871,Z1871⟩,⟨Z2806,(R (R Z7629 u64 64) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1143,(R (R Z5518 u32 32) u96 96),Z1143,Z1143⟩,⟨(R Z2078 u103 103),(R Z7118 u74 74),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2953 57),(R Z7779 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4252,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1336,Z5829,Z1336,Z1336⟩,⟨(R Z2346 u110 110),Z7272,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3183⟩,⟨⟨(R Z730 u47 47),Z4512,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1568,Z6831,Z1568,Z1568⟩,⟨Z2661,(R Z7441 u47 47),Z2661,Z2661⟩,Z3462⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1018,Z1018⟩,⟨Z1938,(R Z7000 u64 64),Z1938,Z1938⟩,⟨(R u120 Z2893 120),(R (R Z7682 u47 47) u110 110),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u78 Z274 78),Z3938,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1169,(R (R Z5590 u32 32) u96 96),Z1169,Z1169⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),(R (R (R Z7169 u64 64) u74 74) u110 110),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110)⟩,⟨(R u57 Z3010 57),(R Z7818 u108 108),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4340 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1404,(R Z6492 u64 64),Z1404,Z1404⟩,⟨(R (R Z2452 u79 79) u103 103),Z7293,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3259⟩,⟨⟨(R u65 Z840 65),Z4626,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R (R Z6882 u47 47) u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2697 120),(R Z7473 u64 64),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3780,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1070,(R (R Z5344 u32 32) u96 96),Z1070,Z1070⟩,⟨(R Z1972 u110 110),(R Z7029 u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2909 120),(R Z7702 u47 47),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4104 u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u120 Z1215 120),(R (R Z5618 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2232,(R Z7199 u47 47),Z2232,Z2232⟩,⟨(R Z3073 u64 64),(R (R Z7841 u47 47) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4423 u32 32) u96 96),Z618,Z618⟩,⟨Z1472,Z6717,Z1472,Z1472⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7350 u47 47),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3321⟩,⟨⟨Z897,(R (R (R Z4966 u32 32) u79 79) u96 96),Z897,Z897⟩,⟨(R u106 Z1755 106),Z6911,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2728 53),Z7513,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3833,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1115,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1115,Z1115⟩,⟨Z2039,(R Z7071 u74 74),Z2039,Z2039⟩,⟨(R u121 Z2932 121),(R Z7728 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4167,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R (R Z5637 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u42 42),(R Z7244 u110 110),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R Z4452 u32 32) u96 96),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1509,(R Z6774 u108 108),Z1509,Z1509⟩,⟨Z2607,Z7404,Z2607,Z2607⟩,Z3375⟩,⟨⟨Z935,(R Z5000 u79 79),Z935,Z935⟩,⟨(R u4 Z1822 4),Z6939,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),(R Z7577 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R (R Z5124 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1888 53),Z6983,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2820 53),(R Z7640 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3879,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1154,(R Z5533 u103 103),Z1154,Z1154⟩,⟨(R u57 Z2102 57),(R (R Z7125 u47 47) u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7784 u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z505,Z4268,Z505,Z505⟩,⟨(R Z1340 u74 74),Z6077,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2356,(R Z7277 u64 64),Z2356,Z2356⟩,(R Z3209 u110 110)⟩,⟨⟨Z767,(R Z4532 u103 103),Z767,Z767⟩,⟨Z1572,(R Z6838 u64 64),Z1572,Z1572⟩,⟨Z2668,(R Z7449 u110 110),Z2668,Z2668⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1036 53),(R (R Z5241 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1942,(R Z7006 u47 47),Z1942,Z1942⟩,⟨(R u120 Z2897 120),Z7688,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z290,(R Z4060 u79 79),Z290,Z290⟩,⟨Z1176,(R (R Z5595 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2189,Z7179,Z2189,Z2189⟩,⟨(R u57 Z3014 57),(R (R Z7824 u47 47) u108 108),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4364 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1435,(R Z6592 u47 47),Z1435,Z1435⟩,⟨Z2467,(R Z7304 u47 47),Z2467,Z2467⟩,(R u120 Z3292 120)⟩,⟨⟨(R u65 Z851 65),Z4656,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z6892 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2704 120),(R (R Z7480 u47 47) u108 108),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3789,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1087,(R (R Z5349 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1981,(R Z7034 u47 47),Z1981,Z1981⟩,⟨(R u57 Z2916 57),(R Z7708 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4118 u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1229 u96 96),(R (R Z5623 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2236 u108 108),(R Z7212 u47 47),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3085,(R (R (R Z7847 u47 47) u64 64) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1476,(R Z6726 u108 108),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7367 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3331⟩,⟨⟨Z905,(R (R (R Z4979 u32 32) u79 79) u96 96),Z905,Z905⟩,⟨Z1777,Z6915,Z1777,Z1777⟩,⟨(R u53 Z2735 53),(R Z7527 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3841,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1119,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1119,Z1119⟩,⟨Z2052,(R (R Z7077 u74 74) u108 108),Z2052,Z2052⟩,⟨(R u121 Z2937 121),(R Z7738 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4192,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,(R (R Z5642 u32 32) u96 96),Z1300,Z1300⟩,⟨(R Z2316 u47 47),Z7248,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R Z4461 u32 32) u96 96),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R u78 Z1532 78),(R Z6790 u47 47),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2613,Z7416,Z2613,Z2613⟩,Z3385⟩,⟨⟨Z943,(R (R Z5060 u32 32) u96 96),Z943,Z943⟩,⟨(R u4 Z1831 4),(R Z6943 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2762 53),(R Z7585 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R Z5146 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R Z6988 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7651 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z249 u14 14),Z3883,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1158,(R Z5541 u103 103),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7133 u74 74) u110 110),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7789 u108 108),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z517,Z4288,Z517,Z517⟩,⟨Z1363,(R Z6221 u47 47),Z1363,Z1363⟩,⟨Z2428,(R (R Z7284 u47 47) u108 108),Z2428,Z2428⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z4552 u103 103),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6855 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2680,(R Z7456 u108 108),Z2680,Z2680⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3756,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z5289,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,Z7016,Z1951,Z1951⟩,⟨(R u120 Z2901 120),(R Z7693 u110 110),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z303,(R (R (R Z4071 u32 32) u79 79) u96 96),Z303,Z303⟩,⟨Z1180,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1180,Z1180⟩,⟨Z2209,(R Z7187 u64 64),Z2209,Z2209⟩,⟨(R u121 Z3028 121),(R (R Z7829 u64 64) u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4376,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z6680 u47 47) u108 108),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R Z2477 u47 47) u64 64),Z7332,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,(R u120 Z3298 120)⟩,⟨⟨Z869,Z4700,Z869,Z869⟩,⟨(R Z1734 u42 42),(R (R Z6900 u64 64) u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2716,(R (R Z7485 u64 64) u110 110),Z2716,Z2716⟩,Z3551⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3799,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1094,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1094,Z1094⟩,⟨(R Z1998 u47 47),(R Z7042 u74 74),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2921 57),(R Z7717 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4137 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1244 57),(R (R Z5627 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2240 u108 108),(R Z7226 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3096,(R (R Z7852 u47 47) u64 64),Z3096,Z3096⟩⟩,⟨⟨Z644,(R (R Z4437 u32 32) u96 96),Z644,Z644⟩,⟨Z1495,(R Z6737 u74 74),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7385 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3351⟩,⟨⟨Z914,(R (R (R Z4984 u32 32) u79 79) u96 96),Z914,Z914⟩,⟨Z1799,Z6923,Z1799,Z1799⟩,⟨(R u117 Z2741 117),(R Z7549 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3860,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1125,(R Z5485 u91 91),Z1125,Z1125⟩,⟨(R Z2056 u56 56),(R (R Z7091 u74 74) u110 110),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2942 121),(R Z7756 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4212 u103 103),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1310,(R (R Z5650 u32 32) u96 96),Z1310,Z1310⟩,⟨(R Z2321 u47 47),(R Z7256 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3175⟩,⟨⟨Z710,(R (R Z4466 u32 32) u96 96),Z710,Z710⟩,⟨(R u78 Z1545 78),Z6807,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2635,(R Z7431 u47 47),Z2635,Z2635⟩,Z3417⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),Z6953,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7596 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3684,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R (R Z5115 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z6965,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2787 117),(R Z7622 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3868,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1135,(R (R Z5514 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u120 Z2072 120),(R Z7108 u74 74),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2948 57),(R (R Z7765 u64 64) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4236,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1319,(R Z5727 u103 103),Z1319,Z1319⟩,⟨(R Z2342 u110 110),(R Z7264 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z3180 u64 64)⟩,⟨⟨Z719,Z4491,Z719,Z719⟩,⟨Z1565,(R Z6828 u64 64),Z1565,Z1565⟩,⟨Z2658,Z7438,Z2658,Z2658⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R Z5211 u91 91) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1928,Z6995,Z1928,Z1928⟩,⟨(R u120 Z2890 120),(R Z7677 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u78 Z263 78),(R Z3914 u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1164,Z5564,Z1164,Z1164⟩,⟨(R u121 Z2128 121),(R (R Z7160 u47 47) u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3001 57),(R Z7807 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4324 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1397,(R Z6437 u47 47),Z1397,Z1397⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7290 u47 47),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3256⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4612,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1659,(R (R Z6875 u47 47) u108 108),Z1659,Z1659⟩,⟨(R Z2692 u56 56),Z7462,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5340 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,(R Z7024 u47 47),Z1966,Z1966⟩,⟨(R u120 Z2906 120),Z7699,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4092 u79 79),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z5606 u32 32) u96 96) u103 103),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2226,Z7196,Z2226,Z2226⟩,⟨Z3062,(R (R Z7836 u64 64) u108 108),Z3062,Z3062⟩⟩,⟨⟨Z612,Z4404,Z612,Z612⟩,⟨Z1469,(R Z6712 u64 64),Z1469,Z1469⟩,⟨Z2490,Z7347,Z2490,Z2490⟩,(R Z3313 u96 96)⟩,⟨⟨Z888,(R (R (R Z4924 u32 32) u79 79) u96 96),Z888,Z888⟩,⟨(R u106 Z1746 106),Z6907,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2725 53),Z7503,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3809,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1105,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1105,Z1105⟩,⟨Z2032,(R Z7062 u74 74),Z2032,Z2032⟩,⟨(R u57 Z2929 57),(R (R Z7724 u47 47) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4148 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R (R Z5633 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,Z7238,Z2261,Z2261⟩,(R Z3103 u108 108)⟩,⟨⟨(R u78 Z686 78),(R (R Z4445 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1500,(R Z6759 u108 108),Z1500,Z1500⟩,⟨Z2585,(R (R Z7396 u47 47) u64 64),Z2585,Z2585⟩,Z3359⟩,⟨⟨Z926,(R (R (R Z4990 u32 32) u79 79) u96 96),Z926,Z926⟩,⟨(R Z1816 u103 103),Z6935,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2750 117),(R (R Z7561 u47 47) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R (R Z5120 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),Z6971,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2817 53),(R (R Z7631 u47 47) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,(R (R Z5519 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2083,(R Z7119 u74 74),Z2083,Z2083⟩,⟨(R u57 Z2955 57),(R Z7781 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4261 u32 32) u96 96),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1337 u74 74),Z5837,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2347,(R Z7273 u108 108),Z2347,Z2347⟩,(R Z3205 u110 110)⟩,⟨⟨(R Z731 u47 47),(R Z4520 u103 103),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1569,Z6833,Z1569,Z1569⟩,⟨Z2662,Z7442,Z2662,Z2662⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R Z5238 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1939,Z7003,Z1939,Z1939⟩,⟨(R u120 Z2894 120),(R (R Z7684 u64 64) u110 110),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z277,Z3950,Z277,Z277⟩,⟨Z1172,(R (R Z5591 u32 32) u96 96),Z1172,Z1172⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R (R Z7171 u47 47) u64 64) u74 74),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u57 Z3011 57),(R Z7820 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4344 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1409,Z6497,Z1409,Z1409⟩,⟨(R (R Z2453 u79 79) u103 103),Z7296,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3260⟩,⟨⟨(R u65 Z843 65),Z4628,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z6884 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2698 120),(R Z7475 u110 110),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3784,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1076,(R (R Z5345 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1974 u110 110),(R (R Z7030 u64 64) u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 Z2910 120),Z7703,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4112 u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1218 120),(R (R Z5619 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2233,Z7200,Z2233,Z2233⟩,⟨(R Z3074 u64 64),(R Z7842 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4424 u32 32) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1473,Z6720,Z1473,Z1473⟩,⟨(R (R Z2503 u108 108) u110 110),Z7351,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3323⟩,⟨⟨Z899,(R Z4970 u79 79),Z899,Z899⟩,⟨Z1761,(R Z6912 u108 108),Z1761,Z1761⟩,⟨(R u53 Z2729 53),(R Z7518 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3835,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1116,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1116,Z1116⟩,⟨Z2041,(R Z7073 u74 74),Z2041,Z2041⟩,⟨(R u121 Z2933 121),(R (R Z7729 u64 64) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4168,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1282 u91 91),(R (R Z5638 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2295,(R Z7245 u47 47),Z2295,Z2295⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R Z4457 u32 32) u96 96),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1518,Z6781,Z1518,Z1518⟩,⟨Z2608,(R Z7408 u47 47),Z2608,Z2608⟩,Z3376⟩,⟨⟨Z938,(R Z5029 u79 79),Z938,Z938⟩,⟨(R u4 Z1825 4),Z6940,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),Z7578,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R (R Z5125 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1891 53),Z6985,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2821 53),(R Z7642 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z225,Z3880,Z225,Z225⟩,⟨Z1155,(R Z5534 u103 103),Z1155,Z1155⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z7127 u64 64) u74 74),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2977 121),(R Z7786 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z512,(R Z4272 u103 103),Z512,Z512⟩,⟨Z1347,(R Z6085 u110 110),Z1347,Z1347⟩,⟨Z2362,(R Z7279 u110 110),Z2362,Z2362⟩,Z3211⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4536 u103 103),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1573,Z6839,Z1573,Z1573⟩,⟨Z2670,(R Z7450 u47 47),Z2670,Z2670⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3745,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5244 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1945,(R Z7008 u64 64),Z1945,Z1945⟩,⟨(R u120 Z2898 120),Z7690,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z295,(R (R Z4064 u79 79) u91 91),Z295,Z295⟩,⟨Z1177,(R (R Z5596 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2197,Z7181,Z2197,Z2197⟩,⟨(R u57 Z3015 57),(R Z7825 u108 108),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4369 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1436,(R Z6649 u64 64),Z1436,Z1436⟩,⟨Z2469,(R Z7306 u64 64),Z2469,Z2469⟩,Z3293⟩,⟨⟨(R u65 Z854 65),Z4676,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z6895 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2705 120),(R Z7481 u108 108),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3791,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R (R Z5350 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1984,(R (R Z7035 u47 47) u64 64),Z1984,Z1984⟩,⟨(R u57 Z2917 57),(R Z7711 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4120 u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,(R (R Z5624 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2237 u108 108),Z7218,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,(R (R Z7849 u47 47) u110 110),Z3087,Z3087⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4433 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1479,(R Z6727 u110 110),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7369 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3337⟩,⟨⟨Z908,(R (R (R (R Z4980 u32 32) u79 79) u96 96) u103 103),Z908,Z908⟩,⟨Z1782,(R Z6916 u64 64),Z1782,Z1782⟩,⟨(R u53 Z2736 53),(R Z7528 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3854,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1122,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1122,Z1122⟩,⟨(R Z2053 u56 56),(R (R Z7079 u47 47) u74 74),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2938 121),(R Z7740 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4203 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1301,(R (R Z5644 u32 32) u96 96),Z1301,Z1301⟩,⟨(R Z2318 u47 47),(R Z7252 u108 108),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z706,(R (R Z4463 u32 32) u96 96),Z706,Z706⟩,⟨(R u78 Z1534 78),Z6795,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2620,(R Z7420 u47 47),Z2620,Z2620⟩,Z3412⟩,⟨⟨Z956,Z5065,Z956,Z956⟩,⟨(R u4 Z1833 4),Z6944,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2763 53),(R Z7587 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5147 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),(R Z6989 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7657 u47 47),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z250 u14 14),Z3884,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1160,Z5551,Z1160,Z1160⟩,⟨(R u121 Z2121 121),(R (R Z7136 u64 64) u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2981 121),(R (R Z7790 u64 64) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4296,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1364,(R Z6222 u47 47),Z1364,Z1364⟩,⟨Z2430,(R Z7285 u108 108),Z2430,Z2430⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z783 u32 32),Z4592,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z6862 u64 64),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2681,(R Z7457 u110 110),Z2681,Z2681⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3758,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R Z7019 u47 47),Z1954,Z1954⟩,⟨(R u120 Z2902 120),(R Z7694 u47 47),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z304,(R (R (R Z4072 u32 32) u79 79) u96 96),Z304,Z304⟩,⟨Z1181,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1181,Z1181⟩,⟨(R Z2210 u47 47),Z7191,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3036 121),(R (R Z7831 u47 47) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4380 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1444 u91 91),(R (R Z6685 u64 64) u108 108),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7342 u64 64),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,(R u120 Z3301 120)⟩,⟨⟨Z875,Z4704,Z875,Z875⟩,⟨(R Z1736 u42 42),Z6901,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2721 53),(R (R Z7487 u47 47) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1098,(R (R Z5420 u91 91) u103 103),Z1098,Z1098⟩,⟨(R Z1999 u47 47),(R Z7043 u74 74),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u57 Z2922 57),(R Z7719 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4139 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R (R Z5629 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,Z7227,Z2241,Z2241⟩,(R Z3099 u108 108)⟩,⟨⟨Z645,(R (R Z4439 u32 32) u96 96),Z645,Z645⟩,⟨Z1496,(R (R Z6745 u47 47) u74 74),Z1496,Z1496⟩,⟨Z2560,(R Z7387 u64 64),Z2560,Z2560⟩,Z3352⟩,⟨⟨Z915,(R (R (R Z4985 u32 32) u79 79) u96 96),Z915,Z915⟩,⟨Z1805,Z6925,Z1805,Z1805⟩,⟨(R u117 Z2744 117),(R Z7551 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3861,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1126,(R (R Z5509 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2067,(R (R Z7092 u47 47) u74 74),Z2067,Z2067⟩,⟨(R u121 Z2943 121),(R Z7758 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4220,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1311,(R (R Z5651 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2332,Z7259,Z2332,Z2332⟩,Z3176⟩,⟨⟨Z711,(R (R Z4467 u32 32) u96 96),Z711,Z711⟩,⟨(R u78 Z1546 78),(R Z6815 u47 47),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2639,(R Z7433 u64 64),Z2639,Z2639⟩,Z3418⟩,⟨⟨(R Z968 u91 91),(R (R Z5102 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),(R Z6955 u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7602 u47 47),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29929 ok29929)
