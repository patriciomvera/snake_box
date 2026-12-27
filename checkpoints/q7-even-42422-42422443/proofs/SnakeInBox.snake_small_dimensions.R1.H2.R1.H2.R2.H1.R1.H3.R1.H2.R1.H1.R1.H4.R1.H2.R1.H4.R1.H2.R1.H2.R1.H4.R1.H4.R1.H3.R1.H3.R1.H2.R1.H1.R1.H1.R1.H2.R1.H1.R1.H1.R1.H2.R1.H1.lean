import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s21473 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 114361960783934) (lf 155659) (lf 155659)) (node (lf 3288702993) (lf 7969786161343779700768) (lf 3288702993) (lf 3288702993)) (lf 1153045214564843680) (lf 3359035)) (node (node (lf 9731956877) (lf 1153049057351761932) (lf 9731956877) (lf 9731956877)) (node (lf 136901614280873) (lf 936853187238281254) (lf 136901614280873) (lf 136901614280873)) (lf 2056429) (lf 3187075)) (node (node (lf 158331889188880) (lf 972865486348091412) (lf 158331889188880) (lf 158331889188880)) (node (lf 1646665) (lf 127557308317788) (lf 1646665) (lf 1646665)) (lf 8121147447) (lf 9297996778346138517550)) (node (node (lf 15637749925) (lf 720658409925640214) (lf 15637749925) (lf 15637749925)) (lf 6376071191) (lf 141304224751841) (lf 139654620758136))) (node (node (node (lf 598057) (lf 114358604693516) (lf 598057) (lf 598057)) (node (lf 12282388627) (lf 855771896305139744) (lf 12282388627) (lf 12282388627)) (lf 128108474179749) (lf 3359055)) (node (node (lf 12013723795) (lf 936836692953006094) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 936856486444302384) (lf 105015911276699) (lf 105015911276699)) (lf 8389501029) (lf 112161729380396)) (node (node (lf 1351717) (lf 891809487940616212) (lf 1351717) (lf 1351717)) (lf 15638143177) (lf 13872496543863466033208) (lf 8486322028001467220020)) (node (node (lf 12550758539) (lf 1153022669743390742) (lf 12550758539) (lf 12550758539)) (lf 104576584825608357357961290) (lf 3244301) (lf 124804099375118))) (node (node (node (lf 13624254603) (lf 7305631306099873546252) (lf 13624254603) (lf 13624254603)) (node (lf 34638441930791) (lf 8560262115688654241824) (lf 34638441930791) (lf 34638441930791)) (lf 9076843046387410583718) (lf 3490145)) (node (node (lf 1677910037) (lf 8560172033800502018062) (lf 1677910037) (lf 1677910037)) (node (lf 105015911309487) (lf 1153043562209460272) (lf 105015911309487) (lf 105015911309487)) (lf 202317388120112) (lf 126457528238156)) (node (node (lf 1026919682631073957) (lf 1044939574134423572) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 130306155323589) (lf 1007675) (lf 9297996782744185028662)) (node (node (lf 15906250925) (lf 1153011674895384602) (lf 15906250925) (lf 15906250925)) (lf 1826911) (lf 3293463) (lf 15235416084))) (node (node (node (lf 13758505101) (lf 8560145011103226118156) (lf 13758505101) (lf 13758505101)) (node (lf 135801968320663) (lf 936856485638996004) (lf 135801968320663) (lf 135801968320663)) (lf 136904835915945) (lf 3375473)) (node (node (lf 972878685320454294) (lf 891795194289242132) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 55530505183301) (lf 140749837140024) (lf 55530505183301) (lf 55530505183301)) (lf 2056403) (lf 119858310889516)) (node (node (lf 2751782949) (lf 140751984590868) (lf 2751782949) (lf 2751782949)) (lf 123159329734800) (lf 141304358953199) (lf 119860458373196)) (node (node (lf 105015240155279) (lf 7010501426313609642016) (lf 105015240155279) (lf 105015240155279)) (lf 53332690051105) (lf 3309863) (lf 1022408385884373028)))) (node (node (node (node (lf 548883) (lf 124809469624414) (lf 548883) (lf 548883)) (node (lf 97318457376912) (lf 7010591498306157215776) (lf 97318457376912) (lf 97318457376912)) (lf 1876195) (lf 3506491)) (node (node (lf 10805715085) (lf 882783596853755918) (lf 10805715085) (lf 10805715085)) (node (lf 1116994424628740248) (lf 1044949473900167206) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 1958091) (lf 3416479)) (node (node (lf 15100813457) (lf 792723697592205332) (lf 15100813457) (lf 15100813457)) (node (lf 5973286981) (lf 140753059315816) (lf 5973286981) (lf 5973286981)) (lf 7986798647) (lf 125356003328046)) (node (node (lf 8560118009301034123428) (lf 936839992024809494) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12618104422856315781142) (lf 141304157634784) (lf 124803965157388))) (node (node (node (lf 1646737) (lf 140746883760140) (lf 1646737) (lf 1646737)) (node (lf 31339638579237) (lf 936856485370560544) (lf 31339638579237) (lf 31339638579237)) (lf 8707908163813707907236) (lf 3473751)) (node (node (lf 945853788618670227) (lf 8560027918612425900046) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1532077) (lf 7969885249331675054128) (lf 1532077) (lf 1532077)) (lf 7315497005) (lf 119858981978166)) (node (node (lf 10773348927599102173218) (lf 999895880608120852) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 745547) (lf 136905775325369) (lf 123157382692916)) (node (node (lf 26941055131661) (lf 972891878788366358) (lf 26941055131661) (lf 26941055131661)) (lf 122610245066907) (lf 3211535) (lf 124808529559566))) (node (node (node (lf 11476885643) (lf 1153009474932572172) (lf 11476885643) (lf 11476885643)) (node (lf 34638307581975) (lf 1153043561135718432) (lf 34638307581975) (lf 34638307581975)) (lf 66527500755045) (lf 3424613)) (node (node (lf 2214797333) (lf 114358739501070) (lf 2214797333) (lf 2214797333)) (node (lf 105015844192430) (lf 1153025970560024632) (lf 105015844192430) (lf 105015844192430)) (lf 958563) (lf 125359358771296)) (node (node (lf 10847144912192706764834) (lf 140750642249748) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 936861435992506508) (lf 2056379) (lf 138550679928886)) (node (node (lf 8707655931444491223180) (lf 1153018271965249562) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8523620447) (lf 3211553) (lf 17181728788))) (node (node (node (lf 96216999387275) (lf 8191237151226128269324) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076626847213796245654) (lf 114360215896100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1117020816129425576) (lf 3482023)) (node (node (lf 14698111123) (lf 140747554865172) (lf 14698111123) (lf 14698111123)) (node (lf 13758931139) (lf 1044949475510779966) (lf 13758931139) (lf 13758931139)) (lf 1728691) (lf 136350985551916)) (node (node (lf 3288670245) (lf 140753058463764) (lf 3288670245) (lf 3288670245)) (lf 745555) (lf 141304358887615) (lf 123159932829786)) (node (node (lf 105015105904783) (lf 8560027928508030550048) (lf 105015105904783) (lf 105015105904783)) (lf 123710025179345) (lf 3457325) (lf 140754334023716)))) (node (node (node (node (lf 1597579) (lf 17181925468) (lf 1597579) (lf 1597579)) (node (lf 3959857203) (lf 7969822190140798730272) (lf 3959857203) (lf 3959857203)) (lf 1876069) (lf 3195205)) (node (node (lf 14027071633) (lf 140747017977870) (lf 14027071633) (lf 14027071633)) (node (lf 11585104751532957909034) (lf 7305739412282139934768) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 2056395) (lf 3359103)) (node (node (lf 2885984291) (lf 140748494503956) (lf 2885984291) (lf 2885984291)) (lf 14027399367) (lf 16712130743) (lf 139649654702126)) (node (node (lf 3959775267) (lf 7969786155846221561878) (lf 3959775267) (lf 3959775267)) (lf 15101272265) (lf 3383707) (lf 1022407284762116108))) (node (node (node (lf 109962438312080) (lf 936831195260567564) (lf 109962438312080) (lf 109962438312080)) (node (lf 11363716796102272647188) (lf 7969885240535582031904) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 57731273252903) (lf 3342681)) (node (node (lf 151736094490645) (lf 7010555459613533536270) (lf 151736094490645) (lf 151736094490645)) (node (lf 2072757) (lf 114361021202480) (lf 2072757) (lf 2072757)) (lf 16980484301) (lf 1785946)) (node (node (lf 125905692565667) (lf 882806686598234132) (lf 125905692565667) (lf 125905692565667)) (lf 14698504387) (lf 136904835801273) (lf 138550545711156)) (node (node (lf 11068532857727317475340) (lf 8560262110191096102934) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1126021967331803290) (lf 3227925) (lf 124804904730644))) (node (node (node (lf 1206988890464952330) (lf 6789194529629104635916) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 101717107957911) (lf 936845490522554404) (lf 101717107957911) (lf 101717107957911)) (lf 7047274537) (lf 3408231)) (node (node (lf 5972959257) (lf 1044913185855602702) (lf 5972959257) (lf 5972959257)) (node (lf 1597507) (lf 936857586492817464) (lf 1597507) (lf 1597507)) (lf 974931) (lf 9150368781461153497132)) (node (node (lf 127005875298467) (lf 1044943972181000212) (lf 127005875298467) (lf 127005875298467)) (lf 6375923727) (lf 1711436586065756252) (lf 123157785346106)) (node (node (lf 26941189316623) (lf 8560145018799807512602) (lf 26941189316623) (lf 26941189316623)) (lf 1040479) (lf 3195173) (lf 1022425977399590938))) (node (node (node (lf 11678113930) (lf 972891878117277708) (lf 11678113930) (lf 11678113930)) (node (lf 66524279136309) (lf 1153043561404153892) (lf 66524279136309) (lf 66524279136309)) (lf 1117020815994978472) (lf 3424627)) (node (node (lf 120409073868947) (lf 738678302235164692) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369609413) (lf 140751448604740) (lf 15369609413) (lf 15369609413)) (lf 8121131061) (lf 8486421102795223040044)) (node (node (lf 7046832169) (lf 6125039690877872898070) (lf 7046832169) (lf 7046832169)) (lf 14698569923) (lf 9445881521099734106334) (lf 125359358771296)) (node (node (lf 8781505959783715651750) (lf 7305658338692754096160) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 123710025113761) (lf 3424565) (lf 124808529838128)))) (node (node (node (node (lf 204817) (lf 720652908340871180) (lf 204817) (lf 204817)) (node (lf 12148170915) (lf 7231979448788838760480) (lf 12148170915) (lf 12148170915)) (lf 107598678076773038304280612) (lf 3375437)) (node (node (lf 1543675923) (lf 936833394418073614) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124557991190806554) (lf 1153022671488221232) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 893029) (lf 3473791)) (node (node (lf 11476983971) (lf 140748628738068) (lf 11476983971) (lf 11476983971)) (lf 14564270277) (lf 2039929) (lf 9298194936729743179822)) (node (node (lf 11745452195) (lf 7231952421693516349462) (lf 11745452195) (lf 11745452195)) (lf 16711884953) (lf 3293449) (lf 1022425976460066828))) (node (node (node (lf 1812062219) (lf 6493974566855176880140) (lf 1812062219) (lf 1812062219)) (node (lf 12416622757) (lf 114359947460640) (lf 12416622757) (lf 12416622757)) (lf 135805324288199) (lf 3490139)) (node (node (lf 10201784466) (lf 8560117990604973473806) (lf 10201784466) (lf 10201784466)) (node (lf 34638576148527) (lf 8560262124484747264048) (lf 34638576148527) (lf 34638576148527)) (lf 17114718439) (lf 2031736)) (node (node (lf 810742502202319010) (lf 999900278654697492) (lf 810742502202319010) (lf 810742502202319010)) (lf 12249124504285601153092) (lf 1121531562716496056) (lf 9150611980239078457396)) (node (node (lf 11611234445) (lf 936836693758312474) (lf 11611234445) (lf 11611234445)) (lf 68725987057755) (lf 3162391) (lf 124805710135316))) (node (node (node (lf 9731940491) (lf 7305739392490930634764) (lf 9731940491) (lf 9731940491)) (node (lf 101717107859607) (lf 1153018272636338212) (lf 101717107859607) (lf 101717107859607)) (lf 8121032777) (lf 3359083)) (node (node (lf 14563877015) (lf 720658405899026452) (lf 14563877015) (lf 14563877015)) (node (lf 13624729795) (lf 1044949475108126776) (lf 13624729795) (lf 13624729795)) (lf 111830139851395718072385586) (lf 102266124582956)) (node (node (lf 1035927981128999074) (lf 122059750096916) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 123709085556881) (lf 140754468946156) (lf 138550948364346)) (node (node (lf 105015240155307) (lf 1153049058291286042) (lf 105015240155307) (lf 105015240155307)) (lf 139653010940122) (lf 3162407) (lf 1130507970812559392))) (node (node (node (lf 3288473615) (lf 8560262104693537964044) (lf 3288473615) (lf 3288473615)) (node (lf 11511308765289616048152) (lf 8560081975002093977638) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 614443) (lf 3408249)) (node (node (lf 1269901) (lf 855771894291628052) (lf 1269901) (lf 1269901)) (node (lf 13423403202) (lf 140751448621126) (lf 13423403202) (lf 13423403202)) (lf 2023543) (lf 100067235512366)) (node (node (lf 12416524455) (lf 7231844335302459260950) (lf 12416524455) (lf 12416524455)) (lf 1769682) (lf 9408965512754617893054) (lf 138553766936676)) (node (node (lf 8781505959233624260750) (lf 7010555469509138186272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 141302345441441) (lf 3211577) (lf 1044959920468590648))))) (node (node (node (node (node (lf 286731) (lf 124808529952830) (lf 286731) (lf 286731)) (node (lf 11215841098488869093392) (lf 8191147090228696973344) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1153045214162190496) (lf 3391803)) (node (node (lf 10805715087) (lf 738668406630416398) (lf 10805715087) (lf 10805715087)) (node (lf 136901614280857) (lf 8560145025396877279270) (lf 136901614280857) (lf 136901614280857)) (lf 1941707) (lf 3219847)) (node (node (lf 1297089471455625232) (lf 87967104499732) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4899528773) (lf 17181573212) (lf 4899528773) (lf 4899528773)) (lf 1040503) (lf 112161863598126)) (node (node (lf 12416589993) (lf 8560009908611962896406) (lf 12416589993) (lf 12416589993)) (lf 5973270551) (lf 141304291885304) (lf 9371954915616207143002))) (node (node (node (lf 1188989886728962064) (lf 972854491231715340) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 12550824099) (lf 8560145022098342395936) (lf 12550824099) (lf 12550824099)) (lf 130307497435301) (lf 3440975)) (node (node (lf 14161207443) (lf 8560009904213916385294) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 8560172052492199690288) (lf 105015911211163) (lf 105015911211163)) (lf 7315693613) (lf 1425454)) (node (node (lf 55528894341157) (lf 114361020842004) (lf 55528894341157) (lf 55528894341157)) (lf 1663051) (lf 141303956299993) (lf 9297978767246163886132)) (node (node (lf 6862972516324592599178) (lf 936853186164539414) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 104576584825608357357961242) (lf 3260685) (lf 1022405085873045518))) (node (node (node (lf 10403045515) (lf 936836692818788364) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930775) (lf 1153040262600785952) (lf 34638441930775) (lf 34638441930775)) (lf 9076870067985174806694) (lf 3514795)) (node (node (lf 2214797335) (lf 8560181040999756775438) (lf 2214797335) (lf 2214797335)) (node (lf 140200551866551) (lf 1153049059767681072) (lf 140200551866551) (lf 140200551866551)) (lf 24696946736) (lf 136353133035596)) (node (node (lf 56628540203047) (lf 140750239547412) (lf 56628540203047) (lf 56628540203047)) (lf 114912724033677) (lf 2072827) (lf 119858981978166)) (node (node (lf 11611185293) (lf 8560036932408750424090) (lf 11611185293) (lf 11611185293)) (lf 6510338139) (lf 3162395) (lf 16846028820))) (node (node (node (lf 13758734477) (lf 7305793435686459179020) (lf 13758734477) (lf 13758734477)) (node (lf 7010591510958326464662) (lf 936857585150640164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 136904835899593) (lf 3408241)) (node (node (lf 1269787) (lf 114359275798548) (lf 1269787) (lf 1269787)) (node (lf 1459208065542299714) (lf 8560289150480558047288) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 2056371) (lf 123156845821996)) (node (node (lf 3288670247) (lf 127550328897556) (lf 3288670247) (lf 3288670247)) (lf 123159329702032) (lf 141304358953183) (lf 123158993305676)) (node (node (lf 131403519221903) (lf 7231862355198526914592) (lf 131403519221903) (lf 131403519221903)) (lf 53332555800609) (lf 3375405) (lf 124808529739812)))) (node (node (node (node (lf 1161964990027153418) (lf 127558584238184) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 97318323159184) (lf 7231952427191074488352) (lf 97318323159184) (lf 97318323159184)) (lf 1892579) (lf 3522875)) (node (node (lf 11879456909) (lf 891790796242714638) (lf 11879456909) (lf 11879456909)) (node (lf 9150418326558640242840) (lf 1044926379995136038) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1958059) (lf 3441021)) (node (node (lf 123156108083344) (lf 828752495148040212) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047028805) (lf 140753058463836) (lf 7047028805) (lf 7047028805)) (lf 974903) (lf 126455514972206)) (node (node (lf 3154485291) (lf 6789194535126662774806) (lf 3154485291) (lf 3154485291)) (lf 1777753) (lf 3162371) (lf 1022399588180606988))) (node (node (node (lf 1384601) (lf 5903633720499123699724) (lf 1384601) (lf 1384601)) (node (lf 31339638464533) (lf 8560172043696106668064) (lf 31339638464533) (lf 31339638464533)) (lf 1044961022799544484) (lf 3227993)) (node (node (lf 151734215417874) (lf 1153011674090078222) (lf 151734215417874) (lf 151734215417874)) (node (lf 16980074669) (lf 8560181059691454447664) (lf 16980074669) (lf 16980074669)) (lf 16980484325) (lf 1523770)) (node (node (lf 10773348927599370608674) (lf 1044931877552914452) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 13758980291) (lf 141303956185305) (lf 125356405981236)) (node (node (lf 26941055082509) (lf 114359276371990) (lf 26941055082509) (lf 26941055082509)) (lf 122610245001371) (lf 3244303) (lf 1044959917650018318))) (node (node (node (lf 13624369291) (lf 936838891842076684) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855654) (lf 1153049058693939232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 57731273498697) (lf 3457381)) (node (node (lf 3825410069) (lf 999913476015767566) (lf 3825410069) (lf 3825410069)) (node (lf 1144019321196298414) (lf 936856486981173304) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 958547) (lf 136354743648356)) (node (node (lf 127005338443943) (lf 114362497417236) (lf 127005338443943) (lf 127005338443943)) (lf 1062963875027697804) (lf 2072701) (lf 8486529194683838267446)) (node (node (lf 1433647) (lf 936849887898042394) (lf 1433647) (lf 1433647)) (lf 778331) (lf 3244321) (lf 17181925396))) (node (node (node (lf 95667176464522) (lf 8560172032700990390284) (lf 95667176464522) (lf 95667176464522)) (node (lf 9076653869361651826838) (lf 1044949473765949476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1049465172316979368) (lf 3539313)) (node (node (lf 12550627467) (lf 114359544266772) (lf 12550627467) (lf 12550627467)) (node (lf 15369543875) (lf 936857587298123844) (lf 15369543875) (lf 15369543875)) (lf 1126035161941164210) (lf 138550008840236)) (node (node (lf 3825541157) (lf 5903651740395191353366) (lf 3825541157) (lf 3825541157)) (lf 1794259) (lf 141304358756543) (lf 125358956118106)) (node (node (lf 105015105872015) (lf 1153011675298037792) (lf 105015105872015) (lf 105015105872015)) (lf 141302345490649) (lf 3522861) (lf 124808529756198)))) (node (node (node (node (lf 1597587) (lf 6493893502061884063756) (lf 1597587) (lf 1597587)) (node (lf 3959873587) (lf 828750298540867616) (lf 3959873587) (lf 3959873587)) (lf 64328477483045) (lf 3227973)) (node (node (lf 14027202705) (lf 6493929531958414721038) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909018) (lf 936849889374437424) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1663147) (lf 3383707)) (node (node (lf 11208532131) (lf 792724797103849492) (lf 11208532131) (lf 11208532131)) (lf 14564270279) (lf 17114783975) (lf 8265060175009817395246)) (node (node (lf 11745468587) (lf 792716003963699222) (lf 11745468587) (lf 11745468587)) (lf 16711950553) (lf 3211529) (lf 1022408384273760268))) (node (node (node (lf 1138699) (lf 8559964867118130970636) (lf 1138699) (lf 1138699)) (node (lf 12416622771) (lf 8560181050895361425440) (lf 12416622771) (lf 12416622771)) (lf 13208400238713586335814) (lf 3359067)) (node (node (lf 1237015) (lf 936845489046159374) (lf 1237015) (lf 1237015)) (node (lf 2072749) (lf 999913478297468976) (lf 2072749) (lf 2072749)) (lf 16980484269) (lf 1835104)) (node (node (lf 125906229436579) (lf 114361557778452) (lf 125906229436579) (lf 125906229436579)) (lf 14698504331) (lf 1153058410315186392) (lf 139650057355316)) (node (node (lf 11068532859376786243596) (lf 1153040261929697302) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1126020317460381850) (lf 3277077) (lf 124805307432980))) (node (node (node (lf 1207006482650996746) (lf 936845488911941644) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 105015777091751) (lf 7969786163542802956324) (lf 105015777091751) (lf 105015777091751)) (lf 8121032805) (lf 3424615)) (node (node (lf 5973155865) (lf 140747018567694) (lf 5973155865) (lf 5973155865)) (node (lf 4765294659) (lf 972891881070067768) (lf 4765294659) (lf 4765294659)) (lf 974899) (lf 98967589650476)) (node (node (lf 127005875364007) (lf 140750776483860) (lf 127005875364007) (lf 127005875364007)) (lf 183624750678086) (lf 1711436586065690716) (lf 125356808634426)) (node (node (lf 34637904994319) (lf 1153030366593335322) (lf 34637904994319) (lf 34637904994319)) (lf 140202833862875) (lf 3227941) (lf 124808529657882))) (node (node (node (lf 1187857) (lf 114358605283340) (lf 1187857) (lf 1187857)) (node (lf 11511025036863824265240) (lf 1153049058962374692) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 893003) (lf 3473779)) (node (node (lf 120409073868939) (lf 747685501624123412) (lf 120409073868939) (lf 120409073868939)) (node (lf 1026932878649893058) (lf 1153043563551637572) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8389566565) (lf 8486484153190006341676)) (node (node (lf 7046897705) (lf 6493974572352735019030) (lf 7046897705) (lf 7046897705)) (lf 14698569875) (lf 9445881521099734106302) (lf 136354475212896)) (node (node (lf 8781442908838841073806) (lf 936839992695898144) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 141302345490593) (lf 3473717) (lf 140754334122032)))) (node (node (node (node (lf 335889) (lf 738667307118788620) (lf 335889) (lf 335889)) (node (lf 12148170899) (lf 7305766425083811184672) (lf 12148170899) (lf 12148170899)) (lf 107598678076771388835266596) (lf 3391821)) (node (node (lf 1812111379) (lf 6493974567954688507918) (lf 1812111379) (lf 1812111379)) (node (lf 12819325107) (lf 936853187909369904) (lf 12819325107) (lf 12819325107)) (lf 1024109) (lf 3506559)) (node (node (lf 12013854883) (lf 828759092217905172) (lf 12013854883) (lf 12013854883)) (lf 15638012101) (lf 66527500640313) (lf 9372080992216517935150)) (node (node (lf 12550791339) (lf 936849887629606934) (lf 12550791339) (lf 12550791339)) (lf 1117015867454455960) (lf 3326217) (lf 1044912086344032268))) (node (node (node (lf 9597722763) (lf 6789122472035066576908) (lf 9597722763) (lf 9597722763)) (node (lf 101167217918116) (lf 999913477223727136) (lf 101167217918116) (lf 101167217918116)) (lf 128108608413863) (lf 3342685)) (node (node (lf 12215058583) (lf 1153022669206519822) (lf 12215058583) (lf 12215058583)) (node (lf 69823216705591) (lf 1153040263674527792) (lf 69823216705591) (lf 69823216705591)) (lf 16040911023) (lf 2064508)) (node (node (lf 1026915284316102818) (lf 1044936275599491092) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 12249124496039062568972) (lf 1024123) (lf 9150620987438333214772)) (node (node (lf 11879686309) (lf 8560009910810986151962) (lf 11879686309) (lf 11879686309)) (lf 68725718605901) (lf 3211543) (lf 124806381305876))) (node (node (node (lf 13758472331) (lf 936849886958518284) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669463) (lf 936849888569131044) (lf 135802102669463) (lf 135802102669463)) (lf 8121032745) (lf 3391851)) (node (node (lf 12416458905) (lf 738672804676943892) (lf 12416458905) (lf 12416458905)) (node (lf 14161600707) (lf 140751448506424) (lf 14161600707) (lf 14161600707)) (lf 2023651) (lf 8043618180232095678508)) (node (node (lf 1035927981531660455) (lf 127557308317716) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 123159329734856) (lf 1720444884832141406) (lf 139650460008506)) (node (node (lf 97318524510351) (lf 6125057710773940551712) (lf 97318524510351) (lf 97318524510351)) (lf 17047486687) (lf 3211559) (lf 124808529707040))) (node (node (node (lf 2214731789) (lf 1153040261258608652) (lf 2214731789) (lf 2214731789)) (node (lf 101717107974313) (lf 1153018272770555942) (lf 101717107974313) (lf 101717107974313)) (lf 13355992207900459745322) (lf 3424633)) (node (node (lf 1319053) (lf 882793492458504212) (lf 1319053) (lf 1319053)) (node (lf 126457260597442) (lf 1153043563685855302) (lf 126457260597442) (lf 126457260597442)) (lf 8523817079) (lf 9297978763947629002798)) (node (node (lf 15637749927) (lf 7305631311597431685142) (lf 15637749927) (lf 15637749927)) (lf 14497235140) (lf 141304359002361) (lf 136354877866086)) (node (node (lf 1450033) (lf 7231916398394055458848) (lf 1450033) (lf 1450033)) (lf 141302345375905) (lf 3227961) (lf 1130531062167699512))))) (node (node (node (node (node (lf 548875) (lf 999903577525436478) (lf 548875) (lf 548875)) (node (lf 97318457409704) (lf 8560081971703559094304) (lf 97318457409704) (lf 97318457409704)) (lf 827491) (lf 3440955)) (node (node (lf 11879456911) (lf 792711602964168718) (lf 11879456911) (lf 11879456911)) (node (lf 833265998702641304) (lf 936856485773213734) (lf 833265998702641304) (lf 833265998702641304)) (lf 1941675) (lf 3375485)) (node (node (lf 1297089471455625232) (lf 1044923081459761172) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286983) (lf 1044957173300133982) (lf 5973286983) (lf 5973286983)) (lf 8523800631) (lf 119858445107246)) (node (node (lf 15637815465) (lf 1153009475603660822) (lf 15637815465) (lf 15637815465)) (lf 6375923735) (lf 141304291885280) (lf 9150621013826612281444))) (node (node (node (lf 1253521) (lf 76971988123660) (lf 1253521) (lf 1253521)) (node (lf 6863008549520194945170) (lf 1153025968949411872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1062977070778040516) (lf 3457359)) (node (node (lf 12013756563) (lf 1153009475066789902) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 1153029268558086192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8389501005) (lf 1474612)) (node (node (lf 10773132750418941878306) (lf 972874282441244692) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 630859) (lf 136905775456473) (lf 112162266251316)) (node (node (lf 1417261) (lf 936856484699471894) (lf 1417261) (lf 1417261)) (lf 104576584825608357357895706) (lf 3293453) (lf 1022407284896333838))) (node (node (node (lf 11476787339) (lf 7969714092754625363980) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 1044923081460252704) (lf 31339772698647) (lf 31339772698647)) (lf 1908841) (lf 3375461)) (node (node (lf 3825410071) (lf 1153030365788028942) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866543) (lf 936853188446240824) (lf 140200551866543) (lf 140200551866543)) (lf 24696913968) (lf 138552156323916)) (node (node (lf 10846928735012546469922) (lf 114362363183124) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 130305886822541) (lf 2089211) (lf 125356540198966)) (node (node (lf 15906218149) (lf 7010555466210603302938) (lf 15906218149) (lf 15906218149)) (lf 6510338139) (lf 3195163) (lf 127558583386132))) (node (node (node (lf 918828891648401546) (lf 936856484028383244) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651925158) (lf 1153030367264423972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 136904835899561) (lf 3441009)) (node (node (lf 1270046982567772170) (lf 972859988789870612) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1459221259681833026) (lf 1153043562746331192) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 1859795) (lf 125355869110316)) (node (node (lf 3825541159) (lf 17180622868) (lf 3825541159) (lf 3825541159)) (lf 1008921229187940496) (lf 141304358953151) (lf 136353133035596)) (node (node (lf 105015105904807) (lf 7305649331493499338784) (lf 105015105904807) (lf 105015105904807)) (lf 1585320401457348696) (lf 3391789) (lf 1044959919126413348)))) (node (node (node (node (lf 1204363) (lf 999917871176597592) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 7305739403486046912544) (lf 1466419) (lf 1466419)) (lf 1859779) (lf 3350935)) (node (node (lf 14026940557) (lf 114358738911246) (lf 14026940557) (lf 14026940557)) (node (lf 1116994424628641944) (lf 8560289140584953397286) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 1859787) (lf 3473789)) (node (node (lf 1335331) (lf 114360215437332) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 1153049062854688862) (lf 7047159881) (lf 7047159881)) (lf 17114800375) (lf 136351119769646)) (node (node (lf 3959791659) (lf 7231916392896497319958) (lf 3959791659) (lf 3959791659)) (lf 8120967257) (lf 3416479) (lf 1022401787203895308))) (node (node (node (lf 1646745) (lf 6493929530858903093260) (lf 1646745) (lf 1646745)) (node (lf 11363716797751741530148) (lf 1153029267484344352) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 1062975421309026468) (lf 3277145)) (node (node (lf 1243022086067363858) (lf 936839991487938574) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 2072763) (lf 1153030368069730352) (lf 2072763) (lf 2072763)) (lf 15906676941) (lf 125356808634426)) (node (node (lf 10773348927599370633253) (lf 140749299908628) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 14698520779) (lf 141303956185273) (lf 126455917625396)) (node (node (lf 11068262641749675245580) (lf 1044949472826425366) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1126021967331868874) (lf 3178773) (lf 140752723230734))) (node (node (node (lf 7453250302387237781643) (lf 8560027917512914272268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 8560036937906308562980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8121032807) (lf 3506533)) (node (node (lf 5972893717) (lf 1044949472289554446) (lf 5972893717) (lf 5972893717)) (node (lf 139650796044470) (lf 8560172056890246201400) (lf 139650796044470) (lf 139650796044470)) (lf 958515) (lf 95669054717996)) (node (node (lf 100617059360931) (lf 972886377069330452) (lf 100617059360931) (lf 100617059360931)) (lf 1062962225558880396) (lf 14020088513050675347548) (lf 9298185933928534933558)) (node (node (lf 26941189349391) (lf 8560117997202043240474) (lf 26941189349391) (lf 26941189349391)) (lf 8523604059) (lf 3277089) (lf 1022405086409916438))) (node (node (node (lf 9664848010) (lf 8560181039900245147660) (lf 9664848010) (lf 9664848010)) (node (lf 9076653868811560468630) (lf 140751448342564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9150634525732254580904) (lf 3359091)) (node (node (lf 14698111115) (lf 1044919782924828692) (lf 14698111115) (lf 14698111115)) (node (lf 13758963909) (lf 114362363379780) (lf 13758963909) (lf 13758963909)) (lf 8389599349) (lf 139649520484396)) (node (node (lf 7046766629) (lf 936833394954944534) (lf 7046766629) (lf 7046766629)) (lf 1728707) (lf 140204310257855) (lf 136354072559706)) (node (node (lf 131403384938639) (lf 7010510433512864399392) (lf 131403384938639) (lf 131403384938639)) (lf 123710025179297) (lf 3457327) (lf 1044959919260631078)))) (node (node (node (node (lf 1597603) (lf 936826797213990924) (lf 1597603) (lf 1597603)) (node (lf 12282405043) (lf 8560118000500578123808) (lf 12282405043) (lf 12282405043)) (lf 57731139018789) (lf 3260741)) (node (node (lf 7674638256168252850316) (lf 936831195394785294) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104751532957843482) (lf 7969822198936891752496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 9224444023323630321834) (lf 3408255)) (node (node (lf 11476967587) (lf 114360349671444) (lf 11476967587) (lf 11476967587)) (lf 15638012103) (lf 17114783927) (lf 8265123225404600696878)) (node (node (lf 11611234467) (lf 8560081966206000955414) (lf 11611234467) (lf 11611234467)) (lf 15101272217) (lf 3227913) (lf 1022413881831981068))) (node (node (node (lf 1006739467) (lf 1153003977374351372) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 1153030366995988512) (lf 101716973740197) (lf 101716973740197)) (lf 131407277777095) (lf 3391835)) (node (node (lf 1252030384833749010) (lf 1153018271159943182) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 138550948823212) (lf 1044949474571255856) (lf 138550948823212) (lf 138550948823212)) (lf 15906480301) (lf 1867876)) (node (node (lf 125906229469349) (lf 972878680487821332) (lf 125906229469349) (lf 125906229469349)) (lf 1679437) (lf 1153058410315186360) (lf 8486511179185817124916)) (node (node (lf 11879686315) (lf 1153043560464629782) (lf 11879686315) (lf 11879686315)) (lf 9224371956382669815962) (lf 3293461) (lf 137999446966292))) (node (node (node (lf 9887797121270329483274) (lf 1153018271025725452) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 105015777091735) (lf 792723700545093668) (lf 105015777091735) (lf 105015777091735)) (lf 7047258185) (lf 3457383)) (node (node (lf 10805780631) (lf 1153043559927758862) (lf 10805780631) (lf 10805780631)) (node (lf 13356277955) (lf 114361558073400) (lf 13356277955) (lf 13356277955)) (lf 811091) (lf 100067101294636)) (node (node (lf 819750800968704162) (lf 118761215164436) (lf 819750800968704162) (lf 819750800968704162)) (lf 183624750678030) (lf 14020088513050675347548) (lf 126456320278586)) (node (node (lf 34637770711055) (lf 1044949473094860826) (lf 34637770711055) (lf 34637770711055)) (lf 139653010940122) (lf 3260709) (lf 1044959918455324698))) (node (node (node (lf 1140973581) (lf 1044949472155336716) (lf 1140973581) (lf 1140973581)) (node (lf 94300641405253634983526424) (lf 6789194543922755797030) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 892971) (lf 3252619)) (node (node (lf 981886983751221386) (lf 792721498568917012) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1630279) (lf 972891882009591878) (lf 1630279) (lf 1630279)) (lf 8389566517) (lf 9150620983040286703660)) (node (node (lf 11342766245) (lf 6789122477532624715798) (lf 11342766245) (lf 11342766245)) (lf 14564352197) (lf 9445881521099733975230) (lf 126459138850916)) (node (node (lf 8781505959783715651726) (lf 8560036935707285307424) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 141302345441489) (lf 3424567) (lf 124808529903672)))) (node (node (node (node (lf 598033) (lf 792710503452540940) (lf 598033) (lf 598033)) (node (lf 12550856883) (lf 936853186835628064) (lf 12550856883) (lf 12550856883)) (lf 130307766132933) (lf 3457357)) (node (node (lf 1812127763) (lf 6789122473134578204686) (lf 1812127763) (lf 1812127763)) (node (lf 12819325083) (lf 1153025970023153712) (lf 12819325083) (lf 12819325083)) (lf 893005) (lf 3539327)) (node (node (lf 12013887651) (lf 855780690384781332) (lf 12013887651) (lf 12013887651)) (lf 14564335817) (lf 13872496543863466164312) (lf 100067638165556)) (node (node (lf 11745452171) (lf 828744800982728726) (lf 11745452171) (lf 11745452171)) (lf 52233044189211) (lf 3178765) (lf 1044959917515800588))) (node (node (node (lf 10403029131) (lf 7010483400919983849484) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 1044949473497514016) (lf 1499191) (lf 1499191)) (lf 9076870068535266394310) (lf 3318163)) (node (node (lf 12215050386) (lf 936853185627668494) (lf 12215050386) (lf 12215050386)) (node (lf 69823216705583) (lf 1044931877553274928) (lf 69823216705583) (lf 69823216705583)) (lf 17114718383) (lf 2080894)) (node (node (lf 1026919682362613922) (lf 140749836845076) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 12249124504285601153036) (lf 1040507) (lf 9298194940028278063156)) (node (node (lf 97318390243469) (lf 1153009475872096282) (lf 97318390243469) (lf 97318390243469)) (lf 68725987057741) (lf 3227927) (lf 124806918242324))) (node (node (node (lf 112711552835723) (lf 8560117989505461846028) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015642841255) (lf 8560118002699601379364) (lf 105015642841255) (lf 105015642841255)) (lf 108807751456828358694338600) (lf 3457387)) (node (node (lf 14563942553) (lf 792716001010696212) (lf 14563942553) (lf 14563942553)) (node (lf 1613893) (lf 1153040264211398712) (lf 1613893) (lf 1613893)) (lf 2023635) (lf 9297996777246626889772)) (node (node (lf 1035927981531652258) (lf 17181573140) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1008921229187940496) (lf 1720444884832141374) (lf 9150611983537613340730)) (node (node (lf 105015240155303) (lf 6493992592248802672672) (lf 105015240155303) (lf 105015240155303)) (lf 17047478490) (lf 3227943) (lf 140752723378208))) (node (node (node (lf 3288473613) (lf 140746884349964) (lf 3288473613) (lf 3288473613)) (node (lf 101717107974297) (lf 936849888703348774) (lf 101717107974297) (lf 101717107974297)) (lf 1958125) (lf 3449251)) (node (node (lf 10738679948) (lf 891800691847462932) (lf 10738679948) (lf 10738679948)) (node (lf 126457260597442) (lf 1044953874765250648) (lf 126457260597442) (lf 126457260597442)) (lf 8121147495) (lf 102266258800686)) (node (node (lf 11879653541) (lf 936836693489877014) (lf 11879653541) (lf 11879653541)) (lf 1720516) (lf 141304359002337) (lf 138553901154406)) (node (node (lf 3288719405) (lf 7305703374689027883040) (lf 3288719405) (lf 3288719405)) (lf 1013431976446263456) (lf 3277113) (lf 140752723574840))))) (node (node (node (node (node (lf 286739) (lf 124808530018374) (lf 286739) (lf 286739)) (node (lf 97318457409680) (lf 1153018272367902752) (lf 97318457409680) (lf 97318457409680)) (lf 843875) (lf 3473723)) (node (node (lf 14026940559) (lf 828740400520003598) (lf 14026940559) (lf 14026940559)) (node (lf 1116994424628740264) (lf 936857585284857894) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1958115) (lf 3391869)) (node (node (lf 15100813465) (lf 140748226035732) (lf 15100813465) (lf 15100813465)) (node (lf 7047028807) (lf 140752388227166) (lf 7047028807) (lf 7047028807)) (lf 974951) (lf 123156980039726)) (node (node (lf 15637881001) (lf 936838892513165334) (lf 15637881001) (lf 15637881001)) (lf 12618104422856315781190) (lf 141304291852512) (lf 1022395190134030348))) (node (node (node (lf 1384593) (lf 1044912086343385100) (lf 1384593) (lf 1384593)) (node (lf 1482805) (lf 7305793446681575456800) (lf 1482805) (lf 1482805)) (lf 1062977070778040484) (lf 3424599)) (node (node (lf 14161240211) (lf 7231862345302922264590) (lf 14161240211) (lf 14161240211)) (node (lf 1532085) (lf 936857585955946544) (lf 1532085) (lf 1532085)) (lf 8389500973) (lf 1490998)) (node (node (lf 10773348923201055662114) (lf 96763197653012) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 6107537483) (lf 136905775456441) (lf 119858847760436)) (node (node (lf 26941055131685) (lf 936857584211116054) (lf 26941055131685) (lf 26941055131685)) (lf 104576584825607806998102042) (lf 3162383) (lf 1022425976594284558))) (node (node (node (lf 13624270987) (lf 8560009903114404757516) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508503) (lf 140748226527264) (lf 65424767508503) (lf 65424767508503)) (lf 7047274597) (lf 3391845)) (node (node (lf 5972893719) (lf 972891878251495438) (lf 5972893719) (lf 5972893719)) (node (lf 140200551833775) (lf 8560145035292481929272) (lf 140200551833775) (lf 140200551833775)) (lf 974965) (lf 125358956118106)) (node (node (lf 10847144907794660253730) (lf 1044942872669356052) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1062963875027697860) (lf 2056411) (lf 136351656640566)) (node (node (lf 15906218125) (lf 936845489851465754) (lf 15906218125) (lf 15906218125)) (lf 794719) (lf 3178785) (lf 138004279394324))) (node (node (node (lf 1215997189231337482) (lf 882782498953134092) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 9076653869361651925142) (lf 972891879727890468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1117020816129425608) (lf 3457393)) (node (node (lf 1270064574753816586) (lf 1044917583901540372) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1459221259950268482) (lf 1153049060304551992) (lf 1459221259950268482) (lf 1459221259950268482)) (lf 1859763) (lf 126455380754476)) (node (node (lf 7046766631) (lf 140752387293204) (lf 7046766631) (lf 7046766631)) (lf 1728595) (lf 141304358887647) (lf 139651667968076)) (node (node (lf 96218744414351) (lf 936838893184253984) (lf 96218744414351) (lf 96218744414351)) (lf 1585320401457315872) (lf 3440941) (lf 140752723410980)))) (node (node (node (node (lf 1335435) (lf 140754334449752) (lf 1335435) (lf 1335435)) (node (lf 3691421747) (lf 936849888300695584) (lf 3691421747) (lf 3691421747)) (lf 1859747) (lf 3547567)) (node (node (lf 11879587985) (lf 1044913185855012878) (lf 11879587985) (lf 11879587985)) (node (lf 1116994424494424216) (lf 1153049059096592422) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1859755) (lf 3506557)) (node (node (lf 2617548835) (lf 1044925280483049492) (lf 2617548835) (lf 2617548835)) (lf 13490512069) (lf 16712130791) (lf 138550143057966)) (node (node (lf 3959808043) (lf 936845489583030294) (lf 3959808043) (lf 3959808043)) (lf 12691900407449987383320) (lf 3514795) (lf 1022405085738827788))) (node (node (node (lf 1646761) (lf 6789077436038792790028) (lf 1646761) (lf 1646761)) (node (lf 11363716797751741530132) (lf 936857584882204704) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1892455) (lf 3293529)) (node (node (lf 151736094466066) (lf 6789194530728616263694) (lf 151736094466066) (lf 151736094466066)) (node (lf 1482925) (lf 972891880533196848) (lf 1482925) (lf 1482925)) (lf 15906676909) (lf 1671244)) (node (node (lf 99517145063587) (lf 855785088431357972) (lf 99517145063587) (lf 99517145063587)) (lf 13758980235) (lf 141303956054201) (lf 136351522422836)) (node (node (lf 11068532859376786292772) (lf 140751448227862) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1126021967331868826) (lf 3195157) (lf 124804636262420))) (node (node (node (lf 1155085) (lf 8560036924712169029644) (lf 1155085) (lf 1155085)) (node (lf 105015777091763) (lf 6789194542823244169252) (lf 105015777091763) (lf 105015777091763)) (lf 7047274569) (lf 3359079)) (node (node (lf 3825475609) (lf 140751448162318) (lf 3825475609) (lf 3825475609)) (node (lf 139650796044462) (lf 1153029269094957112) (lf 139650796044462) (lf 139650796044462)) (lf 974947) (lf 8043564137036567134252)) (node (node (lf 127005338427555) (lf 999907975236206612) (lf 127005338427555) (lf 127005338427555)) (lf 1062963875027648652) (lf 1711436586065756268) (lf 119859250413626)) (node (node (lf 34637904994343) (lf 1153022670011826202) (lf 34637904994343) (lf 34637904994343)) (lf 8523604059) (lf 3178789) (lf 124808529625110))) (node (node (node (lf 11678122127) (lf 1153030365653811212) (lf 11678122127) (lf 11678122127)) (node (lf 1515577) (lf 8560289139485441769508) (lf 1515577) (lf 1515577)) (lf 1117020816129196200) (lf 3391859)) (node (node (lf 14698373275) (lf 140747823333396) (lf 14698373275) (lf 14698373275)) (node (lf 15369576645) (lf 1044949475913433156) (lf 15369576645) (lf 15369576645)) (lf 8121131109) (lf 8043699245025388494892)) (node (node (lf 3825606697) (lf 6051252714582900473878) (lf 3825606697) (lf 3825606697)) (lf 1728659) (lf 140203773386943) (lf 138553095848026)) (node (node (lf 7010555477762724118670) (lf 7231871362397781671968) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 141302345490641) (lf 3211569) (lf 140754334040102)))) (node (node (node (node (lf 106663500726410) (lf 675616911396077580) (lf 106663500726410) (lf 106663500726410)) (node (lf 12550840499) (lf 1153022670414479392) (lf 12550840499) (lf 12550840499)) (lf 107598678076773038304280644) (lf 3342661)) (node (node (lf 1204243) (lf 1153003977508569102) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 8560118009296671146032) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1941613) (lf 3441023)) (node (node (lf 12013838499) (lf 1044926379994693652) (lf 12013838499) (lf 12013838499)) (lf 14027399365) (lf 16577781943) (lf 9298140893534214635566)) (node (node (lf 11611234443) (lf 1153018271696814102) (lf 11611234443) (lf 11611234443)) (lf 16711885001) (lf 3260681) (lf 1022418279878557708))) (node (node (node (lf 1812045835) (lf 936833394283855884) (lf 1812045835) (lf 1812045835)) (node (lf 12148170917) (lf 972891879459455008) (lf 12148170917) (lf 12148170917)) (lf 131407277777063) (lf 3473755)) (node (node (lf 100065759912082) (lf 936849887092736014) (lf 100065759912082) (lf 100065759912082)) (node (lf 1564735) (lf 140751448440880) (lf 1564735) (lf 1564735)) (lf 1135037413527748780) (lf 1884262)) (node (node (lf 125906229502117) (lf 101161244229652) (lf 125906229502117) (lf 125906229502117)) (lf 51132458639373) (lf 1153058410315055288) (lf 8486529193584326639668)) (node (node (lf 11611234469) (lf 1153049058022850582) (lf 11611234469) (lf 11611234469)) (lf 53332555817037) (lf 3326229) (lf 124805575901204))) (node (node (node (lf 1207006484530069517) (lf 7231952416195958210572) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 135802505339063) (lf 8560081973902582349860) (lf 135802505339063) (lf 135802505339063)) (lf 7047258153) (lf 3211625)) (node (node (lf 12416393367) (lf 1153049057485979662) (lf 12416393367) (lf 12416393367)) (node (lf 13624713411) (lf 999913478834339896) (lf 13624713411) (lf 13624713411)) (lf 811059) (lf 8043600165833586163756)) (node (node (lf 1035923583082487970) (lf 13959397396) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 123709085556937) (lf 17249050861) (lf 136351925076026)) (node (node (lf 11142112670088899674150) (lf 140751448260634) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 15034212570) (lf 3309861) (lf 1022421579755667488))) (node (node (node (lf 2214731791) (lf 140751448145932) (lf 2214731791) (lf 2214731791)) (node (lf 11511308765289750265880) (lf 936845490656772134) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 811051) (lf 3375481)) (node (node (lf 1319067) (lf 828750296124751892) (lf 1319067) (lf 1319067)) (node (lf 843847) (lf 1044949476047650886) (lf 843847) (lf 843847)) (lf 7852564533) (lf 98967723868206)) (node (node (lf 11879653543) (lf 7010483406417541988374) (lf 11879653543) (lf 11879653543)) (lf 14497235140) (lf 9445881521099197104318) (lf 136354743648356)) (node (node (lf 8781505959783715618958) (lf 6789194540624220913696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 123709622460577) (lf 3178809) (lf 138002669436984)))) (node (node (node (node (lf 598041) (lf 828739301008375820) (lf 598041) (lf 598041)) (node (lf 12282388643) (lf 7969849211738563002400) (lf 12282388643) (lf 12282388643)) (lf 130307766132901) (lf 3490125)) (node (node (lf 10403111059) (lf 7010483402019495477262) (lf 10403111059) (lf 10403111059)) (node (lf 12550824091) (lf 7305793455477668479024) (lf 12550824091) (lf 12550824091)) (lf 892973) (lf 1409068)) (node (node (lf 8338730055520019054755) (lf 882802288551657492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15638077641) (lf 13872496543863466164280) (lf 8412535051706494795828)) (node (node (lf 12550758563) (lf 8560117995003019984918) (lf 12550758563) (lf 12550758563)) (lf 51133398212635) (lf 3195149) (lf 140754333827084))) (node (node (node (lf 11476770955) (lf 7231844329804901122060) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796951) (lf 140751448309792) (lf 31339772796951) (lf 31339772796951)) (lf 9076870068535266394278) (lf 3375457)) (node (node (lf 1253401) (lf 936856484162600974) (lf 1253401) (lf 1253401)) (node (lf 69823216672815) (lf 140749300269104) (lf 69823216672815) (lf 69823216672815)) (lf 24696946792) (lf 125358016593996)) (node (node (lf 1026919682631049378) (lf 114361960480788) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 112713566560397) (lf 1007707) (lf 102266795671606)) (node (node (lf 11879686285) (lf 8560027925209495666714) (lf 11879686285) (lf 11879686285)) (lf 1567305453124927564) (lf 3277079) (lf 124807857881108))) (node (node (node (lf 11611021453) (lf 1153022669072302092) (lf 11611021453) (lf 11611021453)) (node (lf 135802505322647) (lf 8560145024297365651492) (lf 135802505322647) (lf 135802505322647)) (lf 136904835916005) (lf 3285391)) (node (node (lf 14564139161) (lf 828744798566531092) (lf 14564139161) (lf 14564139161)) (node (lf 55530236715075) (lf 1044936275599786040) (lf 55530236715075) (lf 55530236715075)) (lf 2023603) (lf 112161729380396)) (node (node (lf 1384489) (lf 1044953867785797652) (lf 1384489) (lf 1384489)) (lf 114912656949392) (lf 1720444884831944766) (lf 9372080998813587701818)) (node (node (lf 97318524477583) (lf 6789140497428692369440) (lf 97318524477583) (lf 97318524477583)) (lf 1843297) (lf 3260711) (lf 140754333990944))) (node (node (node (lf 3288604689) (lf 1153043559793541132) (lf 3288604689) (lf 3288604689)) (node (lf 136901614297269) (lf 8560118003799113007142) (lf 136901614297269) (lf 136901614297269)) (lf 1941731) (lf 3473785)) (node (node (lf 1318945) (lf 114359946969108) (lf 1318945) (lf 1318945)) (node (lf 15436677319) (lf 140751985573976) (lf 15436677319) (lf 15436677319)) (lf 991351) (lf 8412553062806469427246)) (node (node (lf 12416524453) (lf 7969714098252183502870) (lf 12416524453) (lf 12416524453)) (lf 1769668) (lf 141304358969569) (lf 138555109113976)) (node (node (lf 3288719377) (lf 936845490254118944) (lf 3288719377) (lf 3288719377)) (lf 1153045214564909216) (lf 3309881) (lf 140754334187576))))))
set_option maxRecDepth 524288 in
private def p21473 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f633e867a8be319f42f8463b8cfa1922306c60d0c75185e30686168c63183431845e18c7a17822ebc63d0bad184634186108b8b1a0c2e2400b8d02002a2ecc6810bb1136633984d88b3719b426c40238b36008a2ccc5990045164e2c980228523150414842938a820a4a14bc541052d155629d85548aa714ec2a94b178a762c5a1d3c53f074d0e8629f83a08833101420c441b880a106a2bbc4bd0aed2d7e0ba8b5e96eb10245ba4b4982ea2d2208cc049023111ce0bc84728aeb15142ba45738a8a15ca2b8c5450ae115e62a285789623151458843b18a8e0ec21d7c547075d0a962a482a4876b151c1da43ad8a8e0eb21d9c547076519662a38658823f103c08f44438816110a213c409084d10ae204842a8883102c220443f881610fa21ec40b087910a62048428885b10242164b878a8e2e1a2c5c5471725002e2c5800a97ef01fc5074047808e12525fac51b15fd2fce5618abb0a362a625f8c70f03fa1baa17ec2fd081a0b6c275404d89d602a4247848d009a2dba16cc2d905f52fbe023806c97db128c09181ae97d7137c299853501be0a125f4c36b09d5164629d859097cf2c543224be581962d725f1c4f30942153e29d854e97c314345bc45e98cd217a22a8c53b0aa12c660c78b188c4b19a43124601879a156a2c8c5910c012f7e11284ea8c9715040c782b9052117ce116864b0cd217ca2f3c6490cfa179a2f6c5ed0c0d19c633e83670ce12f7610a827f04751fb60b087ec97932f240114bdb80462f2402b4bd986d60df2329c6530cfa188a5ebc6690c951e7e3f987e903561e7a5eac0d904d1165633a859500452f4e35182bd0d552d6e0118b5b02492f4627984a1080a08ec09084190a9e2f3e324867d0d152f3606b8030979707740ab45b98d0216e2337c6890cde13622cbc597004516be34185ae9793167c2c94bc78b9604123c1c3c707a21e0a5e2c0d9016d17d633e85f4978713dc5e0c67d0ce319c426c462b8cea18aa5dfc5c70b4f1a042d34bbd8eb20aec3a446198a0e0e1c30c84328b3f1a0c2cf4bbb81ba023c0184bb9812200c25adc5d10b25165e2cb80ab0cbe16ca316c38f00462d6c3164bb7806a01d403381290b56174e33a85d2976b021c0184bb381be00c25d8c2db05f12ebe1368265175b027c5d5c0d701712ea616d82d506ed2e9e048810b005a0d8a5bcc545097a2de25d2c5450a2612e42b945598a8e15620c8c18d032204925d1c5430ab11a46047810a8c4f19f4313465986d60eb223dc47b097e1a4432c4289879a140c1444ba1812600c2305c60f0c1511e62a082bb08f12e7e5918684973b13040fd81f097370da41e183a0973300bc1054b9796de1252310c6850d2618825cac08500d92e4e24684e507652e4617b8432971f0ba400b4b8d8da22e2e0c1828e97130c6c0184b87865a0dac1d945c38d02170a5c2c5cd17072d6c0114b818b9617ee33a85fa8d0f0604237462f8c5e17fe31e85fe87130da41c445778a920b142bb465d8cba11ea2c6c58d0d0d16462c886850a9d2dfe2a4819b058a12f42bc84df05492df617883468c830e2c1bc46338d2618ca2afc53d0abd163e2c7864096f7027c05e420786da0dbc00b4205840e009c102455d8a7a141415f855c96f30b142b94b77858e15ca5bac17b02ea109a5b9c40b081e055a144c2890ab52dc62c8865908f518e623d86850d261962265c58f0c71131e1e783290a7a131c265855b06c20e8231ac6890c690cae197832b002d0d861b0863496df1034207801696db140c1e8855a96d71a3430ec6690c392da634386890cc51a4634986608a9b0c9c29e86950b1a18d434885910d0a0eec2a684cb07412d9e29e855c96c7102425584268cab2d8c34846298cfa194a30cc6550cd218a223cc2130521073623a8479098607341aa4299831e084c14c455b8a7a156a19ec3a1067a18cc349861896cb18cc5b1c6930d0917b633485ec96c3055425d815896bf055425d8b2696bb09dc2fec0230bfa2d6e32f859696b3088427580a304cd2d5e16a82fa96ab05d4089813c96a716bc34185c896a301ec0804b4f842a099a589c51716252d365a689f702e628125a6c16f02e228525a5ca37061a28f25a4c11302752d1e50d830714452d1659e8a3c968728bc1818a2896832d04519830314552d06183830b144d2cfe16c82f882330794151811903452cf61858a289663064c59849db93b627d40b089e893b7059c0b689da9677058c0b889f493bb05c40b689dc967305e40184b37859212f41664b3582de09ca599c193096a0cb424a431186220d8a598c4bb03e52cbe18a8030965b06fc1054b2b8816151428984ea8ba31a0c2e84b2782ea2c9a594c0db02152c9e08981588c1328f42968a3e88e705d40bd8a5c874b0d5c01843a38a76180430485910b1e1a1431c83a3074a132c2398554964b0c7c0184b238d2618021b0c58d0d290d6e1ad802906c1109620484249643151c19683b289a314f4194855b09a20e8258fcb150c7d2c7620482f108590a5614984cd05292c6e34a86038d12180a58cc21105210a5614a84750a9d196e18d846e851311ec34a86890cb50a1e144802b050d2c5e27684a50a9d088e10e822302b12c5634986909627102c25d815308852c4628a8578961f0f1c19282f706a51b46012802b041511a60c7818d0da1119e233802f08d1) (ReplayFast.packedGroup 6 0x2ec60468362944b00ac62a4a21816a001c0a24a1f865a196250ec4dd06f1286e23e84890695286625a8c4694130e7463b46178c2e16da4f6c0dd07352786017802706c525de298846e91f30c1c2ca489f842a31c241ec5170976054c21f426b82d603145c1426384d6137c1314309830e0c8429884708033043c00c801b0bc217fc2eb814904ea112409442e18736143c275405586ea13aa004c00913f201540498a1c80ab00244fc8c79060201540c2803080130c2450d8a1d001220f41818a190686023402a8c79060223e417082f3082210844f08b8902f6061c4f68a09021e3202170c30914360c0c50c88f9143a002441e8343011a015463c8011171201940c081a505c22782354c39d0d510c261848a1c8fb317640a347d7810231b2184c009107a015463c808d165e0c2450f830105fe1184512839a887316c42d542e7814a13aa004c00900a9002e04c80aa8013002c4f0818111f20c2450f801f00420c043eb87d90012286c1818a1906ea108417384eb022e04f41138235016228242da85ff18fe09e2173c52508e1002600484dd0872319c1be400986021f5c3ec8009176213ac005823713c1002600589e103020c2450f87d70fb2002450c8375084213ac086c1170279002600589e1030231e459788f9143a021c44f810d027a04e40d28411006a007c00e80510b4216c430780ab001225dc173410d806a002c4f0801d00420c0400a810d022627b40e88a2105f60cdc2178053190a051a63fc3010a3211645118181168f10842384977866e2882005c00b11f1169600f801d004204942eb85b50b4a112e056800100a10b7e00f801d0006001c645400b80160b7c63c81ab05c20c0401842e1803e00840bd818713da2824087822b016231fc09242df801606ac00f801d00420c045118b470616286416a88f905be168402880570002000c19a80ab05e616cc20885d5024d0b7e47c8c79003e008418085b10bba02ac05880970002001c04c822b192225dc504844b167202dc4f6823d0291002e005805594462d1c1858c831431002e50e8087113e00d40d5801d191e009c6468a19143a021c44f800b000e0c0c50d81ab00420c0409382e105fe10bc21d805513d9002e01a8303143606ac00e8021060201442d0859d0ba6002c093810f13da10ec17f400b8606286c180841105be002c08789ed192b10ec2354c8d991a00d444f80871439323601381ab0612287c63c801f003a1f5c3ec8375191a23e404c805112ee16842d880b1044e08ac50485310516324e12d825109d5324600e8021191a001c0938c8f8ba616840284c8d803e007447c8c8b80a2315c0554c89822a04ea643c09b0155015600e802103a200d40a38055190b167c2ed4c7998f2287c184c30914320c1450d8c838602305a640c22b190116ee2dd85af0155320600f8021025202c463fc5d70b6931f6122810f029131ee2cf85a898f300941808a1d072a0d8a512c3f5144931de01b805101ce170c2ce4c758076020403644cf899e135c58dcb6716360a42639c17d027931c6288826498df043c0948149082210bc2364c6d807601925e7cbcf082d31ae03c807713fd31a612a80ba98cf0c3c5ab4c658c7a1a5a631c10f024931860de813a858308741604c5f81aa02ea62ec08300dd316e05685af0b7531660b68b8296f30b140cd8b7909be0a9262bc5a30b653156012820885830b04629c19b0549314604f80b8989f122c1524c4d843a13aa625c12309ee1062333c515097a199a624c21f02ad311e0c98494988b01ec02b4c438a1a0e4c2994c41897a0b142bc4c3f8a1a15d261ec50f088504de09b8426970b2e140804b9784260a4a1d1c3a305250a8e06c80ba81e705e40ad40f181e603c41518b96987700a40854c3981b60a3261bc2e906ed30d601283649867071424a4c318b5e164a617c137095e10b210bc32d1845068610b84ea80e30bc41bf4045808a01c20cfc19f0342081a616c0db006130ae19683ac9853021c1b24c2788be2cb2612c513097215c2611c4b500c60d2a610c1e70929307e22282f50879307632a854e9837045c09c4c19810e07d260bc2d505f130561b58c1385e20df25c7c219171e0df2608c54f173e0a4a607c4b90a26110c21e8c0d82f611c2605c17b02a9302631a83a080470b8c30b8022980f185433b4c0589561092601c04300d5300606b80b697ff037c1cd4bfd89de112428f4bfb830e11ba5fcc35b16052fa60c1828497a307d40fb819902b12e6e021807096fb12b45be4b93808601b25c8c4bd16ef14342b8464f876e0c9c3274b65877a15562528554965b12b41788424963312ac5d1469389da1a2625283bb0cfa2d942aa46838c4a18da340c4b1174519f61b483bb064e0e8233dc18508d519d619483a08c47027c05b43878c46189c1c34673810a01ba336c53b17a10a2629e8288867b14fc19e4619880e186214ac53b052915362838b9089a3126c2a643cf879e1342334c54717d1199e2a28b768cbf150458c464f8a7e2e6a14cc2b90531191e0458b2c882f101420b4433880e10ca2f2c6890bc9186e344861a8c871a24323459b8d26166a30ac6930c9d184e32f86148bbf197c2ef45d58cbe17522d1c65f0b45183e33a86128bbb19d42ee45bd8cea16f22d8c6750b6117ae30785ea8c3f190c30f465d8cd21972324c6690ccd)) (q (ReplayFast.packedGroup 6 0x24c1054b7596ea109c32d842c9b1f02141054cdb885a336c09c4c0999920da41e68c090d290ec60a98517107a0994222826f0a3d0dce1b88ce9075e0ec41b98d8d8666005a6c5c151023d0dc61b8833107590e961ac83a49b1312642298cca99fb150467e4d87830e11c26c2c57f0a1a15ca5cec4bb107a054c2228b9c9b072c4c6a0883c983b30745b3465f994e2e7c32f4cb7842232da6bcc2710a02147a637c16118dd18be0648bc68a93034c31742e188160b82078c54901e1343e24d8d78944b0c0c512414982ce0522662c0c91a1d33061ba8cc499330f14660460b8196326219ec32706791416282860a9ab313ec6ac461180f618426c0c3e104ad346e01c8d1a9aff030c0814c818186320263bc32118ed302e25c8c0a8b4b0c342d24d6b819635aa6bec409197510de0bd8436991b03240554c79830e31e25fec167191925de0c3897689fb13f45fe4c438afe310a0dec08b0379320e18f8c829ac30c5c6b04d2d81ba34b211ac17f046916660c085989a3f0c6c68f4c6382c2318a656c4991959227e13f889e98c305f46304c6981ae31a25e5c17717950a662a082988c8f060c3234d7b8b021a02659c17519651f6628987d896bf044c5af460b8576182c23c4c0b8a26302a6b2c21b1ac935e660e8cd288eb11d458d4d778a2e110a5d9c183176535d6179801100c906f60be81bd041535ce0c284709ae3096405b4d6f82ce1054087812683db06740f680469adb021c5c945a581a6146c1c742df85be16926b5c22b016135a660784668043007c00e80209acf03740488b8885cf02341734b25830a2c92025c04b009212526b2c219002d358e0d585a49ac30d0421182f29abf005409d4d5d894a0c9c1dd8338977303545dc41a18a9206820fbc4dd0a6d07be0fb848b03dd2e5e34a8603172d2c7e2ad8b1f07cd356e24d8ca69ab313b466845bb813216ea005c0c100150b9e1a18064814f029c1734d53806a354a6abc467163b12b458e4d55804e042a6a9c07500a5354618980309a9f030c5c24d4d83ca12526a5c5cd020535261858b849a8f148c64f4d45810e01b26a1c5ff04f110de21b846e9a5f037c697413d8272338409e4d41862a0be2679ccf3020102b669a80ac9a7f00dc02942578192095a69ec36b076534ee06e8d058106042a2e0c5ff0b8116ee06085bb1a0934e664f80b89a6f02640558d358b5e17240804d3381be2ce2695c31305f1095e04c8d0e849f095c12784ea8c23167c3088d2a9a630dac1d74d2f830e0a3a696c31d07ee0e6a695c33705c600140294d29822e0892648cc910161349e19b80529a4b0094014839a9a470094013824f04660a12690c2d705e5289616980228ba71b440c98a24804300840d582df024e174c2ea85a10b66014400080aa846b08d409e4c878192321a020c03f00821252317c38f0c5e09e268fc42105e533760ba8cdc9a3b172c0804d1b83a2019a628c0d918a134660448030968f076c0f184948fdb026c64741b382ca1fb20d6c1ad08ea06ca2ccc31b168d052618384310b3217840a44d17818e0c3462c4d15814602e2689c09f178930ee06e8c3b13d934460b0810f0251343e0818b53015534361878c16964b024c5924d0b8072019a684c04316dd341e35e86ab05761a9a3d4c0770f51341604c80b48fdb090413947e5889a1dd239cc40908161cdc22687388fc31f843f687e49a0302046804d03806e0142639c409081e31ca39dc4470e751f860b681670fc12d6e0878b5a889716542c985a10b5e112a680c03b00d533fe18982fa99fb1974303829699f7009c012828e99f300b4017828e99ef111c3bd4cf580ea2e0a679c5c70b7202d217dc40b081a0bea678c59f00a133be18e8c47988e0d8a642c317011a3212676c0df0062060c0bf81c886bb02341ae4ceb81260d8a674c0ed01d2005a673c4fb16cd339623e848503e9338e5aa8cdd19c312bc2124cdf993e02f266ec1130271302e2218c0b0879336e2168181084932b62778cac99b302241a54cd7865a0ec266ac2c31621334e2828b6699a330742ad454d880e1532667c0d501713336107850b0b35187e30f84be9997192425f4cc98a0618025e3c595178d313622284be8d3b114c28e46438a923132305c60b0d3a2d9a2f7c6430831080e03e820300a2167c2f74c078c861472326c51d180e10ca30fc63d0cc9136632e84d8882f105c19c861f0c99331e1e98570998b13741b6853306360bca661c2f716da0f4434c862506a533061dc8675197f132c3478552997b151428a8cbb842a13aa65cc49d097d32de0c6829085130c9c1444cb58afa2e8a659c11302a932c6196833105e532be22984190c86147a656c453082d190e32186788cd70374048810a8bd717ac3354cab895a0d1c1a68425011a118e2328463006132a61b58378969f144413f8b4e994f13d42a74ca581de2e1a09bc4af026d328e29284ea9943007c0108275192202b264fc0a3014213aa64ec0d9017130f604c80ac869f11ac61e847086930d3c24183489937086410f8284993302b464bc273192317fc2da4c8f86060b4c055861705c532362188146991712bc2134c8586860d72145c0d702f209641454c83883a0d041794c8180f631fe04c859698f3036c0418b888fb312e42bc45cf8fb2173a63bc46f18db00ac1cd4c5581260d92623c0250735) (ReplayFast.packedGroup 6 0x37c23d6c09b0b2d1e8e0c38b88891f121c247840b081e05e40ab81591672094c0498c188f2b01fc03d87948e772efc68547398e72114c39d478f8f1e1eb46e984e50f461ece1fc83788f471e8c2728dfe8f47042c204840d00521eca3c7cdd30f5a1e3c3d187db062e021c2728deb06f11f360f08d008f5b1e3c3d687dc8f670bcc246847f012233623d6c7ad1ba51cee205873b0e711eb627283790cd6123423f8dc3069631d43d6478f9ba61e3c6e98e0109ca0de42058c671bee202423f8409081a0c64179848d06960fb4044c0891b551e3e3ed8409081a0c5c17983351baa1e3c6a985a10b6213943d9837901fa002c62887cc9c0313940488dfb06f131fe0608c7e9bff03741bc4dfd8812102c33d4dfb87ee36aa6e1c4e5081210346e182f29bf3102c6334dd58812103418b8dd4807b027c01e4df786a2201a63dcc7b00a135fe1f08d7e807b103c206803c96e705dc0ef8b729beb00dc03e80509be707cc16446798cf214726f8c1e1180511b60c3853108d937be0b385929bdb000c0284deb87ea0d8a6f4c165048a05126f3c76b02461b826f2c4c116d217b26d8c4db0812102c6d885349bc702c4618c30718610e8e1dc83a29bc3019c2d385c70201377e06f852f051937760c18d909bb714bc1434dd989ca0de26dbc6d31b6e32da6e3c409081e371a335c3f70cd5375e04680309bab0d0c1794dd389ca0df26e8c321069d1ff603f8c6e8fcf020401847c98fce1ff411587c89b9f10242058dcd8052009c2354dcb8e2207f43764dc98812103c0dd8dc782fa04ea6e2c2b10b05370e18c8378991b00046464db18a6e0c8433d4d09813e3422669c537064211aa5f2c31d06c5179e0c585e688db0c7c2364bb580f62d5e064810094db0c745da49eb93d621240d58a0691171c140fe86e0911301cc0294689956e17c653681ab10ed162e1f18afe89471d2415c870e88f3222c5ab8888883714443344231877a2c0a116c6950c061a5c2f886990bd22f5c251818d042213dc09186d308f206bc11681b10462106c185817117c915561dd855489af13d434443338a8e123419984d68767162c2a383af07660cc419983db044214542754509897205460a88d76842714241094639880a36c2250c405094218e45f145918b220a5a236c40b081211b25c0cb81020917d615d8cd28bdb126c2a744cd899a0a5a0ebc2b30b11050e15c85f5028617b40eb4dbf830204ea39fc2eb06f900f601e801688930f5c2b841a7984a36fa092c4ff05ee1122088c169034e0444092464d888a0bd432542bf857a0afc39f4449889219322aecb150ab906c60d8807d035d37066e083f507ee29226e0cb0707f228ea637c0cf020a2e041394c6589f62c6c632824a8bc317fc13a45d78bc2175c6374dbf88ce2c326dec18108e130261948c089b531db4229876a9b2b012c6ca408f811e082a6c5cc57001535e602180f48ab70f24281855a96b715f43404a2182c22d6a2dec5bd0bba288268dc03500cd335618c8085176505260878148998f022c105467586d20f2c33a4c4b87961a224bbcb530161049e09386bc82530584094473180f2346a377c21f1b151b4e2518c4a8d3b0c844bb46058afa1a7211ac1170469084e10986050be91a765d183d308fa120c66384dd0759192e2898da88aeb15c459b85748c8315f458c461f88a6187c12545f58426192a2e7c49d0985140616a82f289fb0ee41de86ee867712fc66a833a899f0de41be839105e511de179837c88eb12241a6424d995a092c16e838b06ed092e277869c828f0c641be4127828e11d42828127045f11dc39841278576084c28084cf0c7a17d42f8841904e213c46bc822f045a09341258167024e16d40054127821e049a1f2c38d07c911de15786ea88eb140427684748253043c2e78128828f0ac4282847709e2051a23bc2bb04261404267863d08ee0d9c27e82710c8113f628282b1028f0acc36941278bc2175c0a384fd024d1906320852088eb084c15d8474865f016c197834a88eb11d460e40f1875603c26ddc47d14360d346dac31706c5339e6da8ce68a0b06342824605828618142fa824a983f0c9425f8c1f06a536e60bd81ee980f167c02b4bed88a6301c65644a9864a12a258dc4fb0ab50d861b08cc88bcf12640fe8c4b0a3f179c5f64419857a063c58d4229883208a428f4db7964619126dac6950c0632da6d9c3d70ae905360a682649b1b0dc46c683ac876b03b419983b496cf2d9c11d4db1893219726d7c5891749088610f82209b5b08dc2754bc1854a137c2bc4b67826a04cc0ab44778a7a11dc5e084cf8d2e2d9a23bc477099d286650c82b49667151425e8b3298b702640608c5a9b5703740854da9897210f26d3c4ab08593696196834a89af3594275429188ee135c1484d9f8a2209fc29c4cd5888a0b7421245df892607222dfc1450bbe16fa657c199023d2efe5df810298b7316c05a4c4f96a6040a10ec21d0586313c66a4bdf880e367a2f9c013002a2f7a110c221002d17ae28b8440835b17ac0d644d3893e048c2298caf0832134c2f94da38932368622984be9b3f141c5e04d9d8972144c21f4d9b8332053c08f4d99897a0b1c5884d97802603d26cac0a701e912a6254865c868b009c012828c867f0cfc1a2849498a70b146294caf893232ba6c9cb4903e207e40be8d8e9b23))) (q (q (ReplayFast.packedGroup 6 0x964600405d895e0bc458e813106fa0bc41b78207065601741a640a384da09940518baa8c6b2c6c5f38cac8c3303046474433963214ac60243e587a61ac41e083e50d72113417b850706d210cc30c8651071618d458c86bb0cfa01c435743e585ee141c1e986b106520f04621844507c9195e3278683161d13360c684cd0a9d194e09386b88c9b090437c463f99f6042a31cc08706c5187e1838c588b9f06ac34f454b80ee200a287c0770e75135624c849b0e990b96169830305c913261fb89e088bb00a4013846e885313fc17b844d07cb10cc329835283ef137429981f7030e30b2133c2631892099a1d9c6d116490cee08380fc85570c7462a41cd81b20e6a0d0c49909fe0e3430f41378d5e0c9424e81370d7a14f41e88cc316da1adc34c86950c3a1894324863507ca0d542e784bf060e01e40b881a10a32143c326847d09761a8c26481cd03fa18e432e86b508ba1354155865706761ac42cf8d03074d068635c8583055a1abc24e86bd16da1a6432484bf088a0c9466186b70d561324093883d0d4d04de24e81a10c9210a425f86b3088a15f42bf86bb0d7213b46d0844d18961ad435b86b1026e36741e9814f06e5068634681a10afa15fc35d8b170d710686346867f0d66068435a878b0d7615ec35c84ff071a092a0d0c6370d66193c358840907661aac0d08521855a16221d9c6b30c6e193c358836b0cfe181c2a586b90b1213fc1c682b305621a7c352818d09e20844290829704e2038c1d986a68a9712742bf857b0d661aec1de84290d1a154a214c3c7093a10a2264c6a30d56063c2a086af093a0c9435e82cf07a22db415e86990cba200440283ef06b50aae24e83250812068435e853d07a22db434c86950c4a19242c685cf039a07f432e869f09920aac2f686ba83431274286857f0af61acc35d83c706d6068435284f516ca1a34214c6250c7e2c3c35b41378d46126c2a5851909da160c2c4879d0d620f4c60a86af0b9e12fc0fe8445089a1a7c09b86b7095e1a943ec8d9d0c960adc686865f08521aac1618cb28f3b126c62586af189a2cb2326c6490c4a307a31fc6250c9212fc32683e5864a0d4a0d7c64f078618cc31f83e48317127c0c581fd035d065e25a819700ba07223ccc0311766061429a479784ce2f2c1344795973e2c5a3c9c57308fa2e8a3c8c24f09d608cc5f5478f924e0f8c49243c98a060f24668420f841e1e223c6cccb0d311e2e2798b648f1310145e147878936154a39cc36b01e91cd65ec80f48bbb13a41be45bf89ba0df22cec16d0a3f0c2c6404501806a01d463d8d1a891f147c369431582f60c5464a448d861e1402207c0c319e502ae1c884011bae03f2054c5bf016900f66e9878f015200f43ca8dd5081d00f601e878f16ae02aa01ec5c91ba602ac3c785af190e370c19a846d001612346ea803c891b37643c68c510f1511b62cf85af191a014a01ec7d3007a1f3a207c0a90f1e01fc3f842fb80fe0412055cdd30816319c3df87c10f1e02a46e98dd90f7601fc6e183350812103c6ea878901561f1423687bd019e0bec08285c90b3e015c0d281ab1b7e1eda17dcdd31bb2373c18c83df06c502ae6e98dd91baa1e243c780a90f7601fc6e1833506320bec3de80df091e02ac3dc80870f42354c0e8859d0b4e346a17dc0a91ba61eec0b88dd50f121e3c03f8dc3066a033c47c85a11aa634fc3d08d6d0f6102ae18380a91ba637643dd81711baa1e243c7807f1b860cd407f80df01561e84536817f0f6e06ac5ed80fd018634243d740ab9ba6376418c80df16721ee43c480a90f76370c19a8d5303a216842ee803117fa05fc08787b68153374c6ec8dc30632123423f80a90696024c6fe82fb0f8a1ea43df80ab02e6059c3de8d330f7102ae3c782fb1ba6376439a87bd019e02a43c4807b063237f43e280ab060e2f1a39ac0a91ba6376418c847f1b8612341a5809317650bee0558dd31bb20c640548dfd0f1e139c20582fb00f601dc3ce878718ce2dcc66a87990f26372411d879708621e44115873507261ce217dc2fb0b4216c43c780c90162089c639847f1ba637646e1848d01520d2c049831906c60fd41ca839317161f2217dcdd30152102c3d587a505f6319c3cc42fb8f561e943c78dd308fe370c24680a906960cd417d8d531bb2374c20587a718ce35b43e847a799fe1e9a3d5cdd31bb20c6423f8dc3091a02a41a58dfd066a1e3c3ce82fb1aa61f546b687aa8f4b1e3c064847f1ba637646e1848d01520d2c049833506320c1c3d285930b2e16bc00080b100a6089c6398791176635ac3cb47a588fe374c6ec8dc3091a02a41a58093063205cc0b681670f4a1e5c69987928f4b374c6ec83191b8637f419a878f1aa631140d28dc70fc22dcc3d247a99bf2374a17dc07b190e315c69f40ab87be11fc6e98dd91b861234054834b01260c641b140a99ba637543e0878f1ba6375405487a9019203e4207840918c2376418c87e30fa633fc6fe8807101605b418387ac81531e3c06480f90116374c6ea8dd906321394273803b16de025c05480d905f600c4403815f030a02ac2cb8307101502ae3c780c91ba6376401d8b6f012e02ac2da85ff19aa103c2048c611baa1f343f1822b0fe9200e04d8cc48fd70c1c5c147cd9ba637543c7801b0f521fd45b982730fd609043e688028fbb313c05847db810a) (ReplayFast.packedGroup 6 0x35411e80f7018a05bc53c827311da17dc04e85b90169035605982a7000e0ac407d80f7044e03540e7800b0b6a17fc2d985a3056e0abc062816f14f209e4123823f0b561b641178541093613b4608854f1bea1a2c3cd86710b5116ae113816f016603141538007056203ec07b80d5039e002c2da85ff04f214641008c7f060216ac13085a9035629cc593823716560b322d5c4e909ba0db411d8b5f164e0be421e45a98a3203ec158888104c31ecc2c441cf82de209c47681cf12c5080e04e8a08839f00dc03e81cf03fa06ac4878cb303d6223c34185a90b3e171402985ab07761aea0e7c037133e080a06ac261001616d42ff85b30b4616b42e180c502de29e413c824301aa21840e781ab14be2c9c57485c107f62e922e0ca7904f214646d780d484c3250447680e5813a1702059c16f000e089c059823d14f203920e7c8611bea2742072c03d0f8e239c13087d4816705bc15880b30196089c05885b50bfe09e428c80e518be26da072c589020e0fec05d89ac81ab146409385831102276401b809b01c902ce62f88e6800f035400380b31276089c11e8c5a816703540038a7f1276089c0598ac715ce0a9c166856b15c603dc4e68adf1a620512059c24918b5001e06a8007013207ec0b182a7044e182c1218245150602cc547856b151a03dc4e18d31151605161ce86b0816708f416640078166245c06a81fb02c6089c0e78007128102ce06a80b3042a09a428885150ff1001e12280c5044e09cc2fb85d90b720a9c05a8007028a267e0e582c8839f091406282730bee17640e78de9000e170206ac0d511ce317c06a88e70f8e1f1410a8bb318e22e843fccdc512d1035606a823d0ff2317c4cf47f981aa08f40fd8163044e032c05885b50bfe09e428c8c5f136e1fe43fdc2b10b111fe61fd89ac81ab07ec0b18227173e29e43fc87fb158e267c06a80bb1767097c3ea4b9f83f6058c11382b714f2267c5cf8c5f1743145410a8264973f2e8428c8b9e97430adc06a80bb113e1ae25cfcdc515cd29e60658c97016129d64828c7f13050cae1958caa8f5b03243d641678a8a150c2c240398072039a0b1ca7902ce05c40b18a7e82cf29e453a8167152d29e60b2817302de29e25cbc4230bc52e0624a83ab1b29185e058861705c92dce2298db683a32c4c6c18d0d002a336a000c1d1000101160f4804496df1f443514b6d8186030447a4b659652042c06e85369537362c0284501953629dc0ea850088ff269c4cd88e3134a20c44b689ab01960cdc3f642858af614345b28ba308fa15c41f685370a66061c06d847f0a860fc46c284b3163235ec158810901f60a141058667049e33045788ab70d4310243504af195e221dc19b8b0296cb15ec28680f7174611f42418571166b34f41eb4b2582d605bc52c46219122254c1a8896686a70ca41dc83530c421542587c2eb0855202e18b836488c7137c23185348f2b1e5414b480985922e9214cc75905321d2228bc40b0a2e32ea2facb150be9201e2948054825705f40dd820a80371d342d985a30baa04b4095801b1bd9201606680d101a623da400c6bd079a1ac23fac83f0356278a3f8c043009207d23f1c4211abe347a3f0cba905f11f5664f8cce83ef07dc1bc47d3823605623e8c8a113e607444ff47cf8196033c46c47cd931e269c4d288e300fe0c0c3d647c98236110a2acc559090634f23e0c08500611e36410807d12451e0e410807b11fd1c460bd80308e1f045c09f46f382e6033c5c082788de3233c34188768daf153437846cf87961e0a009c013002a0892109c6f30d9e084c36b4703935e317c51f46f7972e17d22aac35b1ada2e1a254c15502f205ec29a44a58a1a2e946698534885300b461a44178302061c11d43a1894a32fc3274147828e0de219ec0751a05093603e8b828353114c24c81a90e2213ec12687050f1a1802126c1a90e2213ec1b58da30cca18ec31e824c83530cf42be860503521c1219ec1a10e0d06a620881a90d021c0a0d4c70908a6126429f8405064e06a41dd870f05620acc15686f70d9a1bf4369818d16e219120d4c70909de06a438785551b121a320d4c1a9066a2fe20d4c70908a612642778ba309661b341028429078206a4193841705ba0ddc1b383a10c6e2f5c15886d30ded06a61e08327093214fc20283e906d20e8431b84a9156206a419e44298e120c9c2de8711184a1c2c1e584288b7b33246c48698857f0afc37c82bb0df916ae04e80e6881307f438140a98b022c62001c40909d500060b185bd0b56019c000800301511efe03a8bbf0d051ef62be8cb508fa15c23ddc6b30afa1aea3dcc1fd0571178e02080648abb062c2ae85e28f6f0e4c2bf850d0a6d1ec641a887b070621ba3d7c31706bd1eae1c98ca88f530dc419947a7802a045419f82f28b83031412180b50b822cd23d2c4ab174614b46024507848a316a1c3cbc91be90bde28382f707960ca41b4838706a51e864298ab1066e2a823cec16302de29f23c5c1ab144118fe27284dd09c2337a0abc4bd0972055a266c31d174102d606280b4894f129c266453b81b618fa236c07b08d9103e04e840e894301ec6bf448f8a761282092c4ef024906be1db81ae8573063424742138572084a3a6c0c118791cee03b8d0a8d0701d468d467f891236ea269c4f109a519f62778bec8cbb0c840c28bba8ca3)) (q (ReplayFast.packedGroup 6 0x16d42ff85b3000e05c413c851908b202241588589049a21da11fc37b0406034c0658227016216d42ff800702e2091c11f437b840603940488be504060394171c09104bf36d41bf4203807a039406980cb044e02c42db86310b66168c1bd800703f60f7c08381090b4a080c171825f160621dc57f807d07220e4c1f68dc101ee275c6988d03073a1a246d481350061097e0658227016216dc31883df0b4a05c43d983f909c2137443887d500fa097c4d442e381f60392101c0cb044e02c42db863107be169401e817107f60fdc4078a1d0faa26cc07d887b00fa097a072c0d30196089c05885b50bfe0dec003817101ca080c1718a3e86bb0dd46d642e385620b8a123ca1d0a721fea101c0e501a6032c11380b10b6a17fc1bd800702e20ac410180fd048e01f413c88490a321622123c227019602c42da85ff06ba091a1dfc30b18fd0d76113817106ba032c53c825f047a344c4c2435d8196089c05885b50bfe05c4171c5890a3209e2169c4550259091e0b88a1d0a721624521851b04f1080e642808d17ca0dfa072c0d30196089c05885b70c1a18c42d985ad0b860dec003817107be16940728a37147e28e41c9839507d6370415880390b0603f4421820306ea2cf4126420380fa00f4065822702e232f4311820280730abc07c89b901360e741df83350fae00e4450420384be25f2072c0d30196089c05885b70c62001c1ef85a506f605c407280fd04060de4422807d019629e412f823d0c7e25fa101c171072a0fd4424807d019629e412f823d0c462612072c3df044e02c42db860d0b5a170c0b882af01f203940738a47148626f41f4837501363704516839d06160efc19a87d7114a01e42cb40e7811a0fd41bf83430f5d03961bc837d07ea0fa41738a49148e26f4019839d0136039a06ac091048d034e2a485c101a601f4100822705620abc07d80f7045e1b8c41283b9077a1b845c386de81a717042a4803d000e0ac407d80f701a6255c4ae882111d616242c280370a1a14e41cb80d506da0dd44a2830b066e349c2d0860f05c60b4c17c894a81ab143447587c3044e32f46d684eb121a086c0d580d511c60394101856b12b1034e2e080f701f60abc2a4800701220d7441488ef006e17ec27484dd047614d4696837f12c2202c069830d066a2cb40298b490b3e37bc48c435d8b82024415885490b121614286835d0a7117ee0a3809106c517062a4837b11fe241c15885890b0a143429c83970b8217de03983628bb30ee437045c18a920dec0038907056216142c4850d0a7214640b882270b820dd447d830b0b52236406285fd04f117062a4837b000e241c47f82b10b0a16242868519055e1ed4481803d02e2089c65e8dad09d60df4478821b190a035440c88d9035603142e045c584360df401e834100962e3a2e0c279045e1b8c2fc83bd180d15261bd8007044e0f7c2a485b98b5624044b083fb12a915260b8830d0a3615222d5c5ab07ee0fe44ae45ab91fe0fd4483424786ca202c12340e591d6039449f437b800e05c403f8227019e0dec08045a9807a16242c2850d0a720e642a28d3886f7172c2fd827908b216521aec39706c509ce414882107ea208a12fc0b118fe16d422c8d42847f2fd413c41eb8ad2012a04fc0cf0de611645e34007800e027c50a807f127602ce0648227015b34d4058409f813e03140b782b1000e089c05980ad120a002c2da85ff04f214642c48a4a815b01fc06280ad00fe03140b781010b9617ec13c851906b902b604c80ac836700d40e98de08167027c062816f055e0ac400382a7044e0f7c1bd80b3120a29e4005823d048608fc2d685b51446169c2ff8279036626ec16481cb03d6228c03c8d0a836708f407180f9108e097c6598bf1036627a212fca23039607ac34188a28167089c003809f07be0dec062816f055e0ac4153807f05f631bc2e385c90b9608f4121823f0b4e16bc2fd80b104f2250405988ed0592072c0f5873b111d02ce4a080e301f2209c0598cb317e2243c0d9c49b09da06ac60886d88167072c0f587bf111d027e0b78007044e16a404f80cb14f202c411e85b50bfe09e415885190b12153c4db409f800e16a415882270f8a1f1c473890500fe02cc04f891703662504139825f193e02e406c8d9f06bb16244b4427384e6258a0d9c0cf08e606ca139c6b307c60a8c4af40b389d2086c10a80b2813f001c48280cf00fe16a40b782270476027c1ae823d04e611ce2fd8d1c86bb23b41578b49165a2414067807f02de32cc0e58473120a258c07e83e312be256c18e835c88e7143c5e3888f060230a44ad409f920a01fc473816f044e258c04f823d18de0f8c628895e813f258c473809f055e2d245968905044e11cc05b83e301b2257a2d4c3df02de089c2d480cb14f202c411e85af0b920bec2a789828b530f7c0b7822711ce241403f8c6f047a153e31f82a306f111ce0b788e7120a01fc0678c6f047a32cc0e58b7b01fa23b43eb850f111d0dee062816f06f629e400582450b5e27d42e482fa86f705bc48b8905048a1ff2123c31d06f5073e1208a7881ab14e41cc80b6816b03d41648043009207ca059cbc506f1027603f80791145001e1138007013a24ec07d80f710ba273456f807d013600dc05785b30b46340c69f8d2703560cd4566847315b2024418b8031020e0d9204ec2270166) (q (ReplayFast.packedGroup 6 0xa0c06b858318ea159c2b587e1087a2f44079895b0a5216b42d3835d02d2027400e807f0a91027622585fa80af02740488dfb013a02441bf831706c602741bc8a1d06fe024400380db062e2ce4686836f0f3603dc07d80ff046608e4157822707f60fc4299835700ae1bd42d985a3088201f43d8444182e20c5c59c8d0d08820dbc3cd85b90c1e19c237ac0b10e9a03344d946718f5e2cb433881ab0dca114c22386f48ce322ac538835114c916e641a87f710dd015e18b8b3906de1e6c11385290b66175402b807d04022134631884e80af089c1b783170f3614a42d985a3167234341b680570b72183e1af87c3066a00cc02945b9906621e41c1886c80af14a42d985d50b5a169c02b833506ba0bcc0b48411025a34440d5884e8a5302c43a680cd1361015e2d685b30b4e168c1ae805702d21f1202bc1ab00ad0d7645489bf0e6229321abc3050bfa16e4474891110522464063807d0f150c16473895f104e243c48b8951018e01f40d5830514410bee423807d05bd02ae642837e813b001c1198239056207ec04e835b13c20cd4055831d01be29b41b18073011a03f4383835705f60d744c289eb109218fc452435d85b6089c06480b10b5e17242d9870700e600f430780df07360d7429486688c1f05c43f58b8314ca21bc2e7c45500410d761eb89b711022c2c2508b0c85f71c1c16d82fb120d0d5e06f862304fe349217dc07301be00f417d8171073614bc29488e912a61f2c02a80c3144a252217dc0df11ce1f1c4a8890f018605a4512839b100e251a055c09d06b60cd40038239044e0de41bf836f062e32146868363004a01cc05c80ab015a182c16f80b106ae16ca055c00706f20dbc01280b900e608e405588f111b2240440c890502da06ac18680c717b502ae1bc836f06fe343401280b900e617040b8860e813b001c11c82af044e0f7c04e80ab05f60c741fa82db06be01cc046835d08960b7c0b887f885bf27a44c1884702d206ac16f8c7e86bb20a42e7891085f702ac04e83df000e08e4113837906fe0db418b8d0d0f5e0bcc039808d08220bec225860b016216cc1ab89e91306211c0d5801a86af182c0b887eb146219c44bd42fb87be17043d982fb07de23a44b0838312a50bee06885fd02e20bec1ab8823049a352a1abc3830702253a17dc8db11c2187c6a540ab813a001c11980d705f60c741fa839307d20d7c1a2802704b2096c12a8baf01550bee06b8d1506f102761ef80070472089c1ac8357013a03f41ae82fb07160fd406f8b3905b61ed422587dd00fa21223eec9db0fba1fe651a89850fef0c1c63f47dd93b629d44f4884713ea043c6b147b58f6a241a16dcd0d05f20b6c1be47b580fe25a44a988e9122209cc48c830701861e2a17dc00706b20d5c04e80fd06ba0f7c11c82a7044e32a41bc87e106de0bec3da807f00fa2114415838310811ed63da81710896182c05885b30fd628c44bd8d1713c91ed622589e9130628cc52081690f691f1643c886d10661ed61828c7e85f70bec03f807d10310bee2e083350f66034417d47b38b721bce46c838311f90bee1ef80f500660bec2e485cd0b3e014c139881b1a2e205a2e0c8e712be0e0c4a8435d81ae0d7204ec35706b20f7c00382330472089c02d834306fe0df41fa80df07d20db41b78b3905f21e6c3d987c3013a1bcc03f85c08de705c42258b410de5027604e87b48f8701ac65782068f6b0f7c5258257136d1ece4a988e9070a259a3cdcbcd04f602da39dc6e503fa1c22383c52f0b111bce63f89848ce30c3463f463f806a2a6a307c0d10bfa2e12305c0cd018225fa068c0c301a223922fec30d060e25322fdcb3b148228cc1828a748b8301e44524549914601e453a435d979a09ec31140d38a8a32f46a380b6811303244bb8bb4800f0224113803d01a6001c56a8adb0fee24cc1238549056203ec07b85850b12216c4e5850d00fa026c01b80af0b66168c0288d2703562b2c1ae8a5a8a9302240038933044e283c5fb80ac800f034c0448227000e02442a4893d15c203ec07b885f139e01f404d8037015e16cc2d180531a4e0cd44058ace8a93001c04880d317ca091a0d9c6e303fa1c1a003c089000e24f41138a17019202c42d785c900fe0402072c3e30895001e06982af056202240038247063a2ec407e82030b120e640b8822701ca06cc0568549042a08dc31189df12ea06ac63f84550035152601e85850a8a162428685488b4b00f42a2850d014e0dac33480ed171e0d6a2a4c0550b52146e50583bf12e9112e06480b116a60bea0d9c83b015b032405640e58406161449b88f7103e03941f0893918a235b42b588df110e24bc06181b281cb24dc01e85850a8a162428681710dc606ac485823700aa16a449888df06161844061859281a700f404480d315b61fdc07287b307f20fcc26e8ad315ae1f541c0899a81cb022449983df044e283c5fb837a81a700f404480d307f60fdc1f887ff143a2b7457287d507022682069c3df0112089c069820301ca285c49e837b81921f72072c089000e034c10183df044e0fd4072423f819a0c34225420380fe01f441d40e582e2039410180c9019a2842101c0b10b6616bc2e4810514220c345c140e582e224d447b8805061a2f1a069c3df01f2039c50b893d139e152c63a88ba811308fc1bd820301ca034c06582270162) (ReplayFast.packedGroup 6 0x3f205acc1300b611c407e817b01da02d21d0c37d09ce0abc1d083870aa603f42a4803b1b71154e02187f1086e07ba1d0cc1300b6119c07e84bb0fe10b8600383a10475000e2928321082e0b84001846a8a9f1af437487570a0a1d1a010c599004208ea268cd4d069d0cee3e5843d0ffd0086010833b08cd008625d8020845f1af4281855f0d2e18f4268851d09da08bc3a485050eb113463bf876d09a21d922a4c4e308e211bc17584bb0a5301046b244a187b21b3c572843d12cd123e1ad8adb12ba1e74126444b87ae15d2220c93310b622dc31f899a887b05bc12643a18b320df219dc2eb1ac9008626f831b1aca0b541758c0d0885007600381fb00420074296818705620a9c11987fb0b060cec190869d01be0fe41fa8b2b006203f404a836f06d635e219dc007003a14b43fd803d0562160c1538187004232a41bf8a1d0636196c6c384b9083a0e8419d839f01f90e862a28d94873f042401843458a8a12e40c7c04b002d00760108007088a0ac4157811f064214ac2c4858307f20fac2a2803d01fa0e7c00e84e90476105c01c846f083e04cc25c804b040d007615782b1000e047c190852b0b120fac01083f901fa0e7c5f880e30b060a9c00e823b041a0d141d086d90dbe1b34374818f0f290e860fe84090dfa1c340c68794868b0d141be439f856200f42c18545054e12f41cf84e909ba0dac11d84171b2a107c238439f8562160c25e803d0a8a0abc153801d06fa08ec26f8219068a0e1c1b98d94870f107425b434598260ba417c8d68861f1b7c1d086e0860b107c0998047002d0b1e25e854502262d2400b845f083e06740f68b27058e07d2169cbf10936154c346861d05a61b7c6ae86e085a707f42048d5d0e0909360658c9104f1011e0ce804703e5047e15782b1000e11141bc837f09d20c6c11d841708422d242358039097634341a74021800e00842968187056208e411987fb0b0600f42a2823f06420c2434e80df1bbe0fac28984b9165600c4588805500b2094c2168207090a047a11fc545007a0abc0c3837906fe0c6c32d8d87097201c420e85e300820d141038d0d02a1044603c88a0814731fc4be896d01921f3202bc21b09d2016c5c74021800e0ac4157803d004208ec20b801d09c2015c1bf83210a56160c238846f097204cc20f8041040d015e20b823b088a108418d813b08d61e9c25d803997e219b439d4021800e008407d80f9044e13a410d821506f2051c29587fb07be0fac1ca8d31016e035c22589b91476051451c4021804213a41b6823b00720dfc29583f50ff500e61a18d1e80430de41be83f5190900761bc837d0a561662003c1fb044e001c02b80a3003a275c11f895d10ee026c03e80af0b66168c68182390d11007611f82d3003a001c0518057044e0ac41578239061e0dac182843d02e200e41c38111061a1154438802114cd044600585b30baa030463f824d040220dc439884b045e1b840968111073e123a1c3c17103f61e34475882112aa243418680c703560e1a01cc17111c620c44c3807d035600e221ec3f90e0d0c3e1bc852f04c10c161b78cce85bf0c3c01842d38146015c003822713aa256c04d80af0b66168c11f887500fa340c0d5823914d508fe07d801c814703dc00e4039935208fc418401d80ae00e451f801d044e2c244ae830515f20c4c16d403985a603f400e80070a5e015c05182df11fe25f400585ad0b6e170c30687fb11fe0f7c1f58dc1007228e21cec8e3128a030c6a442df814600740038057044e0ac438383df07220fac22580d791c625641c280d681470074003852f007a0ac411985830a8a028a12dc8eb12ae0e744ac42598a8a02e42b28c9e8147153c634825904b6028c64942d3803a015c00380f918a20b4c113823905be05c442188ff12fa279c03e85cf18fd0b4e0038057003a03e4628843d044e0ac411c870707be0fac225817100fe20844ab88e312b2243406181ab094217242e585d105a61652044c95b011221d221ec07f003a015c00382b10e0e0fac628835d92b62c045828d8113590d5e189839a81cb187c4a540d785b6252a00ec057044e00740728a3e803b0d5c003823905620dfc00e8057044e162428c8d0d01ae28bc4be8383146d0b7e22082df12b5035e03f80d702e20d740648305016216cc4d38af51a2e298a1aec95712aa03441f1830d0c590d5e1bc836f1756001a072c95d15fe0394581430582e201fc0648de281af256c225809d96020f8c57e401d80ae001c00e837906de0dfc1ef82391756027406b897d146e0e0c6868a2e81af089c225409d91fe255448680d111c601fc68b8d4a803b0de41b7837f00ae100c1fe8a1d07be32a400381fb044e110400e80fd05620a9c11c8bad1af2025406b835701e6343404e830486af089c187844b0b8103ce59c8179004a09f414185830ace15ac3f08b93087a2f44079401d800e08e402b844106f20dbc270837f007a100c1fe83df000e0ac4157801d005200b4017830f05de0bb405c84b700ca256c2f1800f013a159c1ae8b60803b0de407c82b100ae11041b7837f08060ff450e83df000e00741ab80b91a1a02744ad444180fe28f204ec22701390d7613f858286af001c02b8a1d07fa100c1bc82b101f200741b783df044e2ce40408d7112b6112c06bcb4b13d205a42a4401d87be07ec113802b04fa))))) (q (q (q (ReplayFast.packedGroup 6 0x6141d08b370169035645a8a07125a152c4e440b589c60ac41be803d008e154c1c340398b3208ec2718021003a0c8401e847108de107425d854901a900761bc837f09d20db418d8599082e11c4237823b083a047c6c18c38800f0abc1098039000e02d42988ca9050609fc0c3801d0562089c1bc837f06de0c6c63c80b7058e2fc40fb8d19021202440d9823111160ee443e88d312ca354c62b86f4858f00e405a80070a62084c1bf831b1952149c00e82c705a60f5c5c8432b865608c41dc876086571d8c1dd876885a72d94048833a858f04240fb4213855e00e400380b50a620dfc16e832b05a60db427284e11952149c141827f030e09bc00e82b1088a0a9c1f28bf10936084c16381b284270c6c16e84450806375c1ea83a501fa12e4071849b097e199433186290c06186c2c683ff0dae357410986da87ff07f425386fc87cb0a9c01c8007016a14c41bf832b05a60db427284e11952149c1418187003a12f45c883d508060f5a1eac31b1906375c6ca80fc86570abc1588039016a0cac003853106fe0b74654844507aa06cc5f8849b058f08bc39d8071058d0f5600e8039016a0cac003853105a60dfc18d82831952061c0fd823907aa0f94235807106b60cea1f2c31b06da13a46cd811f0062081c641806901290f562988ca901560cee1ea86cf160d0cae0038039016a14c4654801d07ba0ffa169c039000e02d42988378816b001c01c818705a60c8406f839b073e02d41698375000e00e41848c2f01be0c841cd869d06d60db40c3801d056207ec11c828d085a00c424284970dde081c02c80fd008602541f48c251b06372c5f8833b0d710b4e05a836b06da001c01c8187003a0ac41bf82dd0636196c1578d8700e20b4c06d8c3917120424048832b17e2157c0d9432b85f22c4a169c37f000e00e418d8d87083a01c415382af030e196c2cc82dd016a0dac00e82b1022a047c5f881b3058f0b4c1de84e6823f13a46cd8372822b0dfc1b584e509ba13841ff84030f5e023407e83dd0972365205ac039022a036c0038187003a0ac40fd837906fa0c2434e859905e202d407d82af18722fc428b87a30a8e1e7c408810909fa06ca08ac00706f200e4184841101be1a7408a8187003a0ac4113837d0b320bc4157828d17e2145c2a387cb0fbe1fa440880c902d202c42d985d5025a07f420483bb0e0904561bc837d016b001c01c830905d61a7406f81870083360c1464039803a001c08f8321016a138427484dd09ca0db41b7836b06ea08ec20b82af00820e4c1cc803901f60454018809115e20d2435041158a3207ec1138b650106128425e82c703e60c146444039823e01041cc83930a3202d427482af000e08ec1ba836f003a0ac42228227022a00e422f813316ce0cac2474115823e01041cc8393016a13a41578007082e08ec1ba836b06de0c8415381fb07ca03f408a803087cb03e407a8043001e00c404a8dbf06560d6a08ac0590102081c08a8133022607cc25d8dcc808302d42748007082e047c190804103d303741cf89ec808302d4274823b000e105c08f832108e204cc20f846f055e139426e84e1054e0074158822706e6081c1f280fd0082016421b84b900622f540f443e5864231440258437097209a40f4437389ca138425d8207057f010406ac04b01f902d608f801d0562001c22282af016a0df416e80d507260afc5f881b3093608bc39d84651826359c1f242bf823e001c06a8525003a0e4c28c80b506fa03dc06e80fb055e0a9c1138b65004e02440418003042a086415f8b9106670e4c59a83d705ae0cca15fc1fb059a07bc5b081f5092634f425040038476000c3f1848109220d2a117cbe309e62f3a06ac0b506fa047c06e82af000e0a9c00e82b10b3208ec10a80d5045e0afc08582c9174a117215fcbf10936372c2a784ed09f60afc60e422f803a0ac415780d517e202d41be80070b3208ec10a84df01ee047c15383ed1a6215d46e583730a9d035605a837d000e166408f80dd01f60abc190801d045e10f406a85f10d3d10f66098d5508e108be05a80fb01ee001c1be8021033a166411d821509be047c06e82af06420e2c153801d056211140fd822702120fb41fb87111a6215d416681f11436153c35e8373177a0f44117437389360cee4008d58816b0abc08f82a7003a001c11380b506e614641c983990a4a0cec0018215043212a421e848f0432085410d8b8f00ae004407e8ce9089510f66e582cb057e2b2421e894286e7007415882af016a001c08f82a7044e0df42cc823b042a07a41b982c9174a31da2afc2d30462139e20484fc87cb08c43504373844e007415882a7055e001c2cc823b042a07a410c811f06420b6c6b48c0b163a11743d7840107ca1ada0f4cbf11b960b2c15f854f1592250c276816f1a1e29e205ac0b5003a0dcc5c884bd000e047c1c98399044e0ac428c833b0006139c157832103f60df42a9838703d203f429482d7166907a608f80070a4a007425e85731722089c28c839306760e6419082a701f22e046ca81e90b4a07ec04a803102be2b6c126895c8aa7086c02b8b8f01fa067402185c503e602543884373844e007405a8519023e0e4c00383990676000c250821905c30f6c1b940b5800e047c19081fb05c2085410d84e709c60abc15382b106fa008400883a1166e02d41c3804b0a52) (ReplayFast.packedGroup 6 0xc6c153801d1b220cea00ec3df080637746eb806b0071000e0068007044e007429583930a4a000c01082370a3200dc0138b64806f023c54c892d164a0932010c00301ee03ec006801d0a4a0e64295803d000e089c20b808f0fe62a644968abf10aa272402a80cb006e2a9405883370fda16cc55685a311123542001c00d003a0e642958519000e089c001815f02f6105c0c2821b042a2a64503892d14f602dc06780b1132e16d412285e080070084006801d0a561464003822700060df4274823b169204541028a99125a29ec0b2824c822b003400e83210042000c1be84e904762d2423585250976036e16d844280070074190802108d610bc0068399072614ac01e8007044e0dd4001821b042a086411b80b701b605541028a7b1532281c4968a59132e059463e80cf016216bc2ed40db801a001c01e801d07260e641ba8003042a086410684e30642008423585250a560ac41538445097600c406d8575174a04542a984b71a4212342684115856e0f0425d82dd03b2022c0ee80fd0886038c5c082d5092e33a408a87590526181c32484c0822b08bc36486c707461ab206dc2cd01b6341c54e40db9b220b8419d40038a56328c11d87f3037a36440014021801a0074292852b000e117c2328021040a1044190803d044e1fcc54c892d019602c42d985d50c26036c1be8aa509d20b9417e8aac81b71fcc208822706ea108402a8d7d14b21f4c034cd1114f50086006845f0822007429283930a560c84153803d044e00841be84e109d20db41b7836b05fa08ec20f80690cce12f45938d9501fa06f418240698d9e0f64572896715f62bcc06586168043003400e8399072614ac153803d05d61074210823b09c6008425e852901fa012c6b2402188422f7411d845f08ca1f4c10c8d6508c6016403482cd01fa07bc67483b306750076158800d06f20dfc50e853709d20c6c20b823b08422d242358021003a013e083839e80430de4274823b06fe108418d841708d62d2450e800d0a6e0ac4010801d8b0a12e400e402186f213a411d837f08420c6c20b846b16920db468f836f143a32a41538021040a013c01883a500c20254035cd7901f9013e00682a706fe28741bc84e9047610845a4831b082e11ac01087b7009e0b3c44f404f804a0034153837f143a0de4274823b08422d2418d841708d636fc0078021040a1edc1ef812105ba0ac42228007059601ac06d80fd009e054c08a818b094606b648e89f90a9622c20c5c4a31389054e24d822f098206b437240db81c6131433186610c0616342f280db022a0a6438d85f50df504563af86dd0e0215743a040db893608bc37284a703161bfa010c4bb003b3434221400d855e001c113800d003a061c102811501b630e411e8153004224b405a837f15760c6c2cc80cd14b202c42da85d714f62adc0488b38816b0c841cd4021803a04540c380db00421374270800d040a042405a87a306fd054e0c380db0ff604241fc8b8906fd0456010836f001a081400e8007044e08e40a98115039e0c845ff41cf839e061c1bf81d50636104423841d5940e24b452c8abb019202c42d985d51a2229ec21d8651155a0e0c4cb411582a6007411c81cf004200341028007044e045418483750822281c4968a59019202c42d985d50c262a9468882e514f610ec5564115854e073c1b6818706fe100c18d8c8308e201c408a4153803a073c0a987fa839f061c34e865b06fd054e1588583003a061c25c81530642377c1f58b1104a60b6c6bb41538562160c25c82a700420dac26e84e1003a061c01e837f047e0c6c07e8471083a3652010c00d040a00740c3803d000e0de434e80df05620a3465e85170b061fca00ec00d007a001c11382b1040a007427084e909ba0db41b78417047616641bf832108e211bc208841f026600844f680b5807a001c1ca810907da0fe43ea80b48043050c2c18a99125a2a9406580b10b66184c1728aad086a00820a1c4b900430afc00b401d801a081400e80210562162400389e1156d008600e817b00560df42cc823b042a086c0068205054e001c11380b700420b2454c892d14f6265c54e824118b500861be8599047608541ef8379001a0ac41538445000e160c1f580210083160c35180410f76126c2768de48253244c0ea888480831d1c3ab846902861dea010c37d0b3208ec10a82a705921f6200ec37d0b3208ec10c8215028e003415882a7000e11bc0aa801d0b1208ec10a8205044e00841658a99125a29ec54e8b25039d008610a8808803b0df40a3847105d6107423785990476086410a821b06f200341028007072a02dc00e8041004204241f680b5965e047a020c2db181500861ef8205000e089c01080fd1aca010c01cc8b5140e24b403b837a8043138c01e80f90a52375c24484011a7a0f7200ec37d028e11c4175841d08de0ac401e858304c200c400b834500b203f2006c01d06420034274836d082e11c423780210476037c020402189d2105c190841f026607a41b9400d803a0c840e5803d044e0df42cc800d030e361c5fd80df08220ac4217828d197a145c0a985830fde04a43f4400d86fa166400e8007004208ec158800d042a00e406e82610cba2f1405a802702160fb4686811f955a265c1c28ac0816b19746b38ab680730df42cc823b042a0ac401082a7003a0c8401c802b02f6)) (q (ReplayFast.packedGroup 6 0x3c05640418a8a0e5c1cc8d4704b2034c01880b706da016444f8bdd0226005a01dc00d07220e543f383df198e001c11380f901aa0fd41ef8037801e248c1bd89fe804b151405d80b904b214545ac400f98d622ca006c003000e089c6548379143a0dbc00685391b3e0a0414180b7054e08e401b806901fa35e4113800700060de41b7800d0a32287429c8d9f05020a0c05b8239006e01a41bf800f009200ec0208024807701241138025007636d403980c9016216cc0408ab914a600b46868aa881030f8c4c98a551a2e2af2024ca01113620e447a8973140a2774186807518fd0096070892b124a207448480d1061a01ec024400f844e001c001837906de003450e85391b3e0a0414180b7047200dc03482051b22082c0e58073001e0094040860b016216cc51b860912fa345c4f340818192027405885ad0b66169c04088c70d0621c2040c3e31356345c534402591fe25541f18956801f0de41b78a1d0a720a0c6cf80b70a32089c007802500d7089c1bd400f86f20dbc50e85390506367c05b8519001e2d2c46c88f1120a24040638048801f0de41b78a1d0a720a0c6cf80b70a320dfc686800e80d30dfc035864700d21acc01d898f16da1d342d980411696226c50289dd18d62e0a020caaf07c62ac201dc78f11e900de50e853905020a0c153837906de367c05b85331952089c6218041006e03f46bc803b07be02dc1f7810f02a500de1bf806b01f200dc034c0810fae0bb4018403787be0b344e38037035a248c62d86ab05761af2024c16d0c5901066548d9100770f741fe40259696182c05885b70c620e3c51b400f81a2040c2e5862b12b617f41c78954801b0de42748003000e089c00682b10042003c2c48a07157624b455f8ac301920f8c05887730b662fcc22985d5047205e40348a58801f0de4274800d00420dfc003822707be0094201800f01fa35b401c400f81f2003a012c379001a0a9c1b78ca9000e009407e8d79000e000c1bc84e9001a0084158802500560dbc05c82a7044e057c01d83fd004e00bc09d835e80770f7c1f7892301c22d2c44d897318d631fa012cc7506f213a407c802100560dbc1bf80b9004a039c1fe402587be0fbc68689c7006e010405e854b116500860be8183047500361bc836f0006001c113800d0042009401d8a07157624b455f8ac301920f8c05887730b662fcc22985d504720a3452c823d1a2229ec3288c5b132d00ee012800d000600841bc8a1d195208146c8820b0116012401d8b030b1628fa024c4bd089100ee3b98ca91a2a0f643678b0d12ce26d443f8a4908b611646404025804200341bc836f06fe32a4003822707be100c03582a701fa36440124021801a0de41b78ca9000e089c01080fd054e1b445038abb157e0f8c012cd79007100861bf800701f21b4400780ab156d003e1ef840305ce00ec06a400d86f20dbc1bf8ca90006001c11382b1054e1fec2c1800d004a03cc07e8d79044e001c001837f06f20dbc3fd82b10b06003401280f301fa0a9c1b684e909c22874654803d017203d4024800f07fa02542b38b8100620bbc17684b6801f003c07183df0b060fbc18b83a505e6008411c828d084e11f424b8b1109860adc33186030b1a1aec2f6829509da1d5a010c227047635846ca81570ad212f41348021021f038450089730702280a070c0c901622d4c07040f387be03e403583fd0ad602e46868c75138e06b401b804118b608f4121828d15220e0c54a406b862e375a012c3df054e0dfc16e837906de13a42708a1d195200f411382051b22082c04281cb097a0ff40148073011602e42b580fd0fc2365407a864b090a003c01981f902b208f43cb8239004a0dec06881030b8e17342d38067111e220c30f8478804b009462d898312de25ec305802d8162187c2d940258de62402006c0030ff60ac42c182a706f20dbc1b68a1d06fe32a4003802d004a02fc368800d01fa01ac11c813b05e6104407a804302aa0f7c11383ef01e615ac08a89131212247440e88850252043c0b08bb682ab1ebc1fe4153925224941c088dc827703f40718003000e04ce59686bb0936130c33186030b1a2f8c2f686e509da129c3ae4115816216cc2d785c9022a2d2c44d883913b633d208ac10500ee22ca070c10300f601dc40940bd940225cc1c189fc80d7000c00680fd005a0ac42c182a706f20dbc1b684e909c228741bf8ca9007a08ec070806b05e6108c09980170096055c2b48baf017901ae596813b001e03d2010c91312362474094864c801b1fec1ef82b10b060a9c1bf82dd1952000c006827d00421eec35786b90d622c5c5b58d5c808324941c18920804300b41ef858306fe0de42708003007a001c596834300b60ff41038567067e1f840cc864b004100de46e89730a96224a010c041003b1ae422986b4801b00941bc836f09d213841bf803d01ce08ec07083fd0ad6159c05e8ba116922cb45cb4003855e003400380030a5a061c13f82830a620074047837906de02dc1bf8abb132e0e0c6868aac803b003400182830a620dfc2968007044e0084102800d0006089c003852d050614c41bf83790042138465482b10a4e111401e82a70c8e007407e84bd1b2a125c20e86bb05ba08bc35a40219576281c55f83e300721e8c0438ab6803b089c003800d000614b40c382830a6232a41bf837906de) (q (ReplayFast.packedGroup 6 0x137c2748215087e0de41be869118ce0fe41f68dc10e060e1457c402d801a00b4047803700762ee418b831d06fd00ee048866b06fe0b8c08383fb07e20b7c003811e807301d44594037801a00b4047803d000e00e40838109006e0de41bf8a1d09c20b7c3ea898f155e0e0c5534039801a00e4016808f00760de42708a1d000600f400382270faa2adc1238239165201cc4918041001602c40668990808316cc4c78ab5155e345c528403b81ba03dc1588003000e042c014885300762adc38385a880770ac40018007156e1fec11387070b0a059c01d83750f4222cc6a985a10b620104491403b8a4601344598923043200f465e837d044e010402181630075010e02181588077343401d402d801a00b402c802f007a001c03283fb07ee0fc41bc8a1d09c20db43ea82f9023d01964f0802c80b3008427484c906f100ee2d980750075010600580b10196262a016c039001a000c00382b1054e03dc016837906fe2874274836d004201640328ab70042214c017822707e6160c49189c7013602bc2d985a300820cd41798135084e08ec23e848502f209ec6f9857880cb0a0429c405986f213a40108003000e2adc3fd8281048d00b600680f70072000c003805907f20fb40168ab68077263c06080aa805b00f4113820502fa060c01081cb09c6137c27487d506fa34343108877005a026c05785ad0b4e1a0c44b88c5070a2352016c9c1139e274c4ec803b00590166015802702160032021c2db0c9501066a988b2805b032c016403b80ea226201cc0fb001900de1c88030801b00e407e80371ada000c01d8039056200dc07e80430082001c006806b007f27fc03d8852801b000c01d8039056200dc07e8043008200340038ab70562010401e85850e0e059c01f84e90436085410c8237171e35941be8189161e0b5c16a84b70c96057425e8c20808300f4102817d0042138c274821b171e35941be8b0f05ae12dc5a340378072003401b8c5101f900de01c803b001a001c113803700b201944f083df00810196006803b007200dc02c80fd01c60a9c1588027005e000c00381830042137c29a813306bd01661fa89e0806f00e400380d30076001c113805907be01940c1803680cb003402c8039000e01943c18923013a072c1024065800e089c032800f0165019601c800d00b20fac15380fd0076089c10280210396137c10d80bd00ca03d202cc007044e034401c82b1001a1c1c10281cb00b21e0c06340598072089c05b805901590196019806700af016402b884280b301ec03b881480af01d4450403998ea00e201fc2b10ff61c1c0b38523047613ac0978206807300fc003822700ae01641ef803880b3001c01d80f9007e015c55b802b005e003402c82810735015e01d802f001a015c1fa8bb080af001c01f8923001e089c059403f80760034010821b042a2f1401d802f001a00ac013802109be01a43cc817700ae019401f8205000605f4274837d1aea109c23e81f901f208540e58183054e089c04f839b07d20f7c07089070102223428788ea81c328fc1bd8077115a22dc2838894813f15c416640698076008402b813680770034003803b01fa01a404f80e11ada363c55b40e18562001c3fd87070b0a0e641cb8a6d006202144ff8227000e0e5c1cc8a6d006202144918523019202c42d9808500e600f42a280fd014e010c1538003000e03d416d836b0cd2192c65e87d302c602ae55a87eb154d027e01d8007013e02ac069cab712ba28fc10281cb044e032405885ad0b4e1bc2055c09f00d200ec6c880070156281c0038227019202c42d985a3116a21546a9833506b502ae003892c813f001c113809f015603460078923016702b44ff40ab813e000c01d82b100d2003438385a9040a082c03980b280cf02dc06480b10b5a169c03380aa8167072c11380c7016602da063c8ff0396020405dc88d104200d46f0409f800600ec07e82b100d2003438387fb0b0a16a41cb8519000e089c6c885a5013e02ec2b5836300e602b444d8a0306a2031a05dc36300e602b44b98b4d13ee27e404c8c7f0486328204fc5851256249c40e88f5123601ec0408173013e15ac49483e10206172c47c80ba813f05cc46e8227169e2474121809f0e920ee43a1406980760ac407e800d000e01a41c88395006202140398a6d00d70f7c491806b13fd031e16d89fc817b0dac3d483ac81770b6c4904069872a0e4403480bb012a00c205dc39507260f7c1138205041601cc05d8c51017a0f7c1bd8a3e817b08140e58891120e20a447480c30f7d02ee0e583df07d6160c6cc8ddf0c4602741bd80b79142210c4be868308721d32055c89511923604465409d871616ac04083df0206171c2d3809d111a00d4139409d80ce2232040c0cf0186237a034c3df044e0fd46c88041925a0384503403b98ea001c001800d00760104663822700d2037c11c8ab7011a3544503892d158622d452c8aad019201dc0164069800e000c006803b0082331c07c8ab700b300340018007190a023418e837d06ca13a4596823b1692281c4968ac3154a272445a8163061601dc3d64041998e0ac43fd87070b0a0e5c5d880410d6627fc024cab107c22aca020c399072e1f9c07c803d00821514291803100b20124274833306f90126491800f007a089c11d84eb00aa081c0898163009225cc5a28c7e8093) (ReplayFast.packedGroup 6 0xe4c2958545000600f407e8055053e029c15a81a5018e02ec0098203010e032c1758c8b095e04c40a18c670181032e24680c186b6266c56c893315a2030c00581711861021e47b883b141e25d454d880b006a021c44e4013800603f414f851902de004c694823d06b60304065897d11fe28f463f830705b628ba065c07300fa202c421401381fa0a7c2bd8003056a05bc28c8c8b05e6004c11e835b00f6030603f80cf08e609da05dc0030a560e4c297802d015a03f42918545007a015414f80a70af60ad406381a501760304428891b13162a4c54d880b006a021c45740c7807a151459682e9096a031c08b8d2916aa098c0f58016818f12d40cb81c9032a005a060c52b0726148c01680ad01fa151401e8055053e15ec00182b5041a029c0608d29047a0d6c49185bb131d03060d280e30af6000c645848d0c960d6c00dc0af12462ad44c788530036294205dc073101600fa05bc15f19c6058a057c16b02e6295a056c02d0af60e642978397072614ac28c80af016e02b405d8bb1126502ee05d807f02de2ec405ec39d12b502ee5d88922815b02b405d807f17622b2c4cd8ad9061605c463f40bb97622a4a056c0ad06fa2ec41b5836d09d2016403f816f000603e405d81c3056a02f417c8c53054a028c5f881b3111615ac1dc835d06162bb205dc98714d60efc53040ad9762263c00680f9001e02b43f38a510b7605d41228a76816f02bc016857b0a5e0e5c1c9852b169a02dc50789f711ee2854046851b06fa284c1b2820106d6018c37185d90dd502de057802d0af614bc1cb83930a56146405b8bb111fd02de05b8b4d01762ec404740bd8006067c15a40bb86fa13a4001807303fe080402c80bb01f2070c3668c53056902ee021807b13c625bc1b2809905b60cd464789e4816f2ec44ff40af805a148c2978397072614ac28c8545190a00f402a80af1526283c4cd893317ee02ce0618d36815f000c0578117038604fc5968136815f321403d80af14a2261c535890d02de01fc63f83071a1a298a057c0f9015b016449188eb11c601fc2078243127e15ac06b407b969a23fc05689e680b305ac056403b8726322c21382b508fa120c242829b166a2f02016c57b07320e5c001803b00b200b403d852b072e0e642bd80590a5e0e4c0578ceb0163266c4998ad91596296c2ce885a815f0e5c1cc80590726305c6758ad1133624cc56c8a5b10b60c1c0b68c8080f715ec0324059837a05f43e0805901f901d6067807a80d318442c9402d8076033c2bd83990a460e5c1c9852b00d201d41be836d06d633ac016807b930e24344258a6114d6026403d830b02e6165a016c16b019e02bc0d2802d135626944d6883106160cdc03d8bda805b05ac06780b102ee1f04010802d1042255c4a2833717b60c2c4ad402d845600b2058c2f901622c044ad887515de2bdc04c83370c3102c60588783122a252c1228148816305ac1158d6b0b6617540968c63082a2a12057c003040a0ad41eb8c40815b08ac126409f80ae02ea03ac523007a151403480fd014e15ec2978397072614ac0018055053e0ad464581b5038233ac03a806b8a8a3484179806b092a00540bb815680eb000c15a81c101fa085c19780f480d7151469082f3092a004c2b4826280d315ec001806580ca013a01dc00300d615ec1cc839701fa00ec0be87c100b100ee1c9839700ea14ac034803a80eb14bc6758a0e807700f42bd83990a4614bc1cb83930a56146403a837d085613a41b6803b02ee019c2668073013b23fc047cb4518fe25f201dcd9d04d20be401d407581c60e5c1c9854500aa083414f82b5034a33ac47f8a3d13ce210c60b897d0c96006e115800b003616cc24c8413088e175439e875503221642035c399072e14ac2a2808b037a019c6ce83970732022c033852b0a5e014429183930a3200641be842b09d209a417e803b141e25d447b8a0b141a0aac021809900e900ee01d898311b225bc4bc897112f6105411584310e6d00ee062806b007623c44f389e501320aac03ac335191d00ee01d890511e623f420a824508621d2a01dc0c50456002c2d985b50c2617fc01d89f513e21054172406b91f628ac4f189ef144e08ac12284310e4100666868c85145e25f447f8a0f147a279c4f98307001631fc1158245003216d2034c16b02e627a2033c1770061019601e854501f206fc10287d7056a12f40ed8c53067e177202cc17d037604e410282b519ba066425e829d03f101460af8030809f06fc1028cc7056a12f40bb819b058a07e201cc03910a5013618d848d069d010e06580c9018225d2020c30b04d500364918ab515422a4c006898e806f116c22b84510f0900b606780b10b66168c0168051006a233445f889502e6147a016c87510ca0034418402180e600c2006c173077d000e1578002800f0c741af4003800600340168083007a001c010837906fe2874270836d062e0be401b804107e2013c3ea8059023d0106010800d005a020c12f8002806f0dfc18b83fb06c50086001800d005a020c6fd4003800e008455b80370042003400183f3007a0de42708a1d0faa0dfc0038d0d0081000e01b800d005a020c0018b29048d00de006803707f2001c0108ab68083263c5538385156500ee1228274806f003406e8d0500590086006802d010603fc00182050da2082c0ef81e30042)))) (q (q (ReplayFast.packedGroup 6 0x1b2a060c45508b2113c3c240bd817a2b144d18245150102f605e899b0482262205ec243049229f2059c93f0b76268a056c8b7117a226446488951196090c35440a38a2a099a016c40d0be50066016801901370fac1be836b07ad00b607c802c80b7114c67b402d805a037c002800319f633e459c8d2f1b3a006404d858907ea31d417f83df051e05fc0af8b8b00b60694051800f015a032406188e28147000c63a80df051e057c67d8cf9167234bc6ce82ff0165016e0028003005a33e402d809b81be15f41cd405b800a000c0168287043a0ad2016c0f918ea04dc50f806300b60f7c1fa857d0136000c15a804f01022dfc007802d0206222c2e485af04b6321c060409b9b8228e40a289b880b704dc0318019000a000c2c484b1055a0df4065809b00b6028c190831d00b200b2051c37d0136018c065805b06020c8418e8313001e028c05e405b80c20d8c1be805b040e000c03180cb013613a42df8347005a003c2498489167e1ae42bc80cf059209a42848cdd18ee2dd41ae84530e75033e03180cb001e000c0f98cdd029e2c7463b80af803a0d7204dc06301960db42df8003015e0e6c04d802b169a31dc23884b9163a337417c8442815f0c8418e80af0175026e03180cb00c20d8c1a380af11fe2cfc5a180430135032e66386d1005e0e6a063ccdd19c22d5205dc0bb11fd0306005896c8137165c63f809b12d502ee5a6808e816f11bc23381811b4d02b6081835d0b92172c47c85d115d62a1c6b78a62812f1b0c36081250d7d0196072890c803f01fc55a4019826e00642b1800505e2151416e803d06ea13ac174805b0716088435c86b50d4e142c33e400f80fe003a00cc1370032001400f8c750afa0bc41a1806305ba000c07c8065056a00b45bf86b917e21cec24d8453045d014e3ec84bd1b322f4200fc13705e20b74002838b015a1ae40d086b48033151401e8375003e158c27581370ace0cfc08e856b07d60ba402d834300c2018c1788319000a000c2c482ad0346006406f80528033151401e83750ac613ac08e870f07d60c641cd802b017e174c2388017012e23fc5a680b703ce006205bc0af0b2e1ae422c8a3c80a70a1c59c8515044209b200fc13705e20014001837500a6007c3ec846718ce15f41ca834300c20c640288c750167000c02780af0025007e031801e80a704dc178831906ea00141cd802b01be11c403182f1000600ac0a08052815f044400740ad8ee613fc034c7730cfa1b22029c02b00b60d0c03185890da22d3415680530fb231d40348561097a099c0ad801880d31f645888bd102b62dba029cb4d007a15142b48565067e13ac08e81a303ca0062016c00f0059007e01e801e805b01244918803138d008e01e81c3038e06e42138d210929007e2be82b5002b15142b2829b09d5004e517897d11fe1fdc51e40098ac20152002c0030a3214ac1c983970a5e148c1cc857b005a02b40098069015e016400a8349000a00240298023003e0c2c42e80d30c7222e2011c3350046353c4ce80cb010303240404023905e030c0118a2505a20be442c4053965a000c56688571332030c02980d30165014e63f893080130cd40018059019e00245128b850616014c06783490006034c31c8b2d0a8a230c59f834d096a02dc454870f16aa367417e40b791a206ac37186eb07720ad465286e080a7033c41981010b9216bc005882680132cb4001800900a6033c1a480d3016618e446040b38692113c22a87751b3a192c5aa8b3f069a12d4372873b0356052c53688a680a70d24596886b10ce113c183845510c61dc43bc8775167e0f841dc84b9069a21a43b58485096a15ac39d855503e900260678b84800b02bc0028a150a3623da002c349165a0cd405780b3000a2d041858b3f1306211c522834d096a00242fc859f00a6354c0198d451145002600f8b2d04f209dc122824313ea00245aa856b13d2287c0d58de70dc60ee43754005800a20ac4c087cf019500160628a250046165416880050b42014c17c884081670cd44bc8a2b01662d042278455167e0d3425a86e50fea1dd45aa8d9c8167031441f8bdb034a1fd466e80bb16b90056001852b0a5e00b4009806900b20e4c1cb80ad015e0054060405982e205a40b780b714b9005629783930a56034400f80b306160c0c1ad83970a32000c56c887515ee034c46680c7004e0054535805912b5005609e801505f1031e43a839707262c0419b876307c22c1459f8b93166902ce063835b01662512069c03516a237842e481fd19e103460688d4f06b620c44cd80cf019626aa068cd4f018f0d6c4d240c18726004c29580c106b62d12060c52b072614bc056801300d20e5c057802d0182031c066835b12f903365a680cd018a0d6c50740cd81960d6c51c40cb8b2a168419b8d27000a008a063c35b108503061ad8a28817709144f740af80e601fc03e8363108501a600980ad005a14bc1cb83930a56000c0578335019601a448d898b152e03040b680c680d3021c05d80cf019a24ac493881d123e0c2c03440cd818220b44ca898d08da0c2c2c940c198fe0b6c06040cb8bee0d22063c0b7149d02be1c98397005a02b405780130a5e14ac1ad800c818303045518303155503061858307153d02ee47a89fb12e60efc50240af80e60d9401f4087816e02ba009c0ad005a15ec291852f072e) (ReplayFast.packedGroup 6 0x15423f801b018a01d4030806880eb165463f85a1104223ac19e888c80a7014c03a407b965a308c1a48039021a015203ac72d05ee1c9a029c00900f601d2004c0091ab613d4347858f00a61c54625871280a70f1c1f3401f834a007c1eb836b164204da00fcd3100a6028c0ad80ad003e02f405981d30df101ee24d8d5b0cbe1a3c3a8874f0b1e0f0c1f340398906177a006c039001900b61ba802d05e501d63be82f70edd01be223822e80cb126c24c8778804b1dd417b876a803f22cc2808852800b007c0128005000614bc67c81cc803f000c01280050a5e0a2c06c8b8b0a8a0f7c1fa839107d633ec1438d2f051e094428a82551b322c446ce815f02fe121c17f8055085601ac03780c300ca007c317895a80cb27cc51e87d1145e10c4385406186160c1c575405f8a5602d202dc0fd00be0ad2025cb5716a6321a024c1bf01f900960028019807a0364012401592462a4c1158a5080170d341a3806106c5002638c82f70e2d001600180050012002c06f817f051d002e0018545000a0064004800b07d615ac2b180150b12159c2b183eb056601d466e8c0500920c8406d401586ea00f407e84eb014e0a7c694826303ae3372005c0030016002400280150fb2012c063801900b60f7c1fa83910b7e15e423e84bd05fe1094035807b02c600fc0328081178d01ee0dd820480b70024002800300b6162403ac2b3028200be0178c6c80b7002c0048005002a1f640258c050b11012e19086868093301419080b6802b15a40058009003200142a28003002a0f7c1fa83910afa00f407e829d056a071402580491b7a000c07e829d056a071401e8545009601245aa8d9d000603f414e82b5037600fc05d808116aa00f40db81c5092a0b640b1806b178d0126098820706f90056002800b0aca15a400c8545007a03f414e85890aae0df4053804b0e71002e0048019000a000c2cc800b002a1f64633804916aa058c02d803f0192046a02dc31907ea311a024c2f1026d005600c80fd007a0c641ba80090a8a000c2b48565002a0154024870f01a607146ca40498012006407e803d0a8a15940538055022e15a41758423031d002e01e8545025606ec0be808519ba04e41028c1b033212f402a856503f10026002800907d60124005403f807e016a035c0c100d32bdc1818aee80b3349418840438086236406288f680a30f5c5f78d3c806f256c0448ad9045629aa015c32108e235a401583568017006400483eb000a15ac2b185670b12155c156800b01360022005c2b30a8a000c1ba8319007a03f427580a71a4a0e6c01580bf0da234341b1800b08e231dc17587c90285002e2a2803d1a1a2d8c3258051007e004c01e82f31a4200b424a823d04ce098c0e581e7013e002c2dd89ac801700dc0608c7f0b26266c2d7800a802736946ca4009800600140048019002601241fa805880cb016c04e40498006010606f8cf90735004e06f854506ea0c6401e8ddb19f6145412785790c8611f4245839b19da01a2004c0650012033c00280130fb2119c02483f507be0064035803f008101ae233805080cb0024067800500261f64233804907ea0f7c00c8c6700a2020401f81050b9a119c1ae803700ca02aa034c57d0569002600c804907ea002402cc349026d0026067800500261f64233804907ea006407e8059001203ac5ca8057015d002602c80cf00920e4400c80130fb20014233857d07ea000c15a81c1036a00241978b950195016602480130fb2033c002846707ea0342004c03d0a8a348403580090929006e02c808680271594024857d07220fd40678019000a000c07e829d056a06940348013003611c42338d69062a009c68685dd04d201d2005c00b1ad6261a03acb9316620b2200dc03f07220f7c00d8041810202c41ae8075020a17242e685af1ad6238c0208944803703f4071829d007a1514001837501a60154053820d01ca319c6bc803f01020d74220801b00ca040a01fc07f007d004e07e83910006004c0288471004e2e4a02dc115007d01464ff8b4d11fe016c4218a0f12fa01f403d845918fd004e1c88395012a014400984671ad20c545988d0d0bba09a4164401380ae00f42a2808f00260dd463380a701c901a6024857d0006006407e829d056a00f42b2856907220fd406780050a8a1f6c0e081b5092a35cc03480cd167e303a066cd730fb6032e02b80c981860d72034c069011f015c47f8a3d141e05cc047406981fa00f42a28375020d01260028cef0091016e4f48a15140a241411582fa8093033c06b8101000a1f64233801901960acc0888049069201a415987d908ce16fc2bc84bd01ce06cc39d805b021d01a65a289ff1452210c4be807d0199012615981110fb2119c1c582dd06ea0c64633839b055a034c08e80bf023e286c2bc84f900d20124064810e823f044c17941118da2044208ec467169a046e4ff8013022b01f442141138022365a088cd2517320e6a087cb0507c22c0206bc0cb055a035a083c0d31b29040600c80fc81e71a8c0fe869e81cf0d243d080490ec503966ce8b2b01c3046c12e822481af032c2b28569019e00642a2803d01fa155c053804b0e6a03f401e85450096029c1ba831901ea034e65883ac81a3030c51e40cf963a04da065c0050b11032603f810100cb17340b880650b9216bc2e5800b11f2269a061c05b0fca)) (q (ReplayFast.packedGroup 6 0x860028015000200841a48d0d0c96030c5844021965a000600a800f004200041e981131a56009c3208029005b0c846b44029801e005403c800107a6008408980270c820014695864b02260e2c1c882f315e2025a013c0010006009a000c021002a01e40028d25005e000c01482b31b5601040888b19007e050401a8015007a003c2a2856d014e01e40028d251b5600ac628804100860f5c5c983a909d60df40a380e501c200b4061823d119e26b455a8001151100d658c802b147e2e940618036806312bc6ca40298052005400280031a4a008403c800f18a20ad40d28b9300ae00d2014c0151875008601082ad054e009e00a83d300a10086039800e802b0e4c00a831d1762009c0108015063a143400780050a8a00a42b7803107ae0ea41be835b13c200f416d83411ba203c408c8b808063005400783d70752304c1ad4029974a15cc1ad836300460bc46e64027804e00540028021001e0a7400182b50d020d6a013c015000a143429a8399001e15146d985730752121c275835b13c2008c64d82e919d100860108531002a0c74002802718aa024c0c2805b0411009e002800f002a0c7401085310a1a15141eb83a907560df41ad89e1174e00f41a082f105d2029c252846b0ade014c0188142804300f4002800f0a1a005418e8535004215141eb83a913c2012a010c5451b6615cc1d4847d0916121c275837d06b633ac0e482f10469005600780f9009e003c0028003053a0054032868100520ad200ac545001e00540278027053a000c628856f06421434002803d014e0f5c1d4866906fa0b6c0708443004200b46e88dcd0cf6199c0c08c030d1200fc01a40218a1a005419083d7009e15bc0078545007a0a7400183a906fa0e6462880051632119420e82b500422e040d280450069009e027850d0a8a009c032803b16fa003c150850d002a151401e80a70ade0c846d58dcd0006038406d4027802a009c230845f0a1a003c2a2804f007a029c2b7800307ae0ea433480ef06fa038402640278a1a003c2a2804f007a029c1cc86910ade00140318be10cce34ec6d5802700060f5c03d866880c70054007804f07ae14342a2803d014e19a41508dab05923734076821f002d013e28680050ae611f425e8ba3000a003c62880f700e62e6c02b8003009d005600780f90029012e3c88534802b001428685350732012c0078545053a000c01e80a707ae0ea4334824f1a4603841648be9044a2e4c00a404b800a143429a800f1b6615cc2438669009612f45cd805708fa2e8c628829f0466013e15a81a5006b233c43b80350071012e07b800e80930c8423781811aad003e007804b07be0fb40338c7500c6001434080030092013c5bc80f301a9019e02583ed01f9019619683d680b736c41058b3307ad012e0078b8707ad012607e8063056900c625a81950391008e23e8474801f003c0118079000a00f403e804b07be0e541c8804916322e8c03482db1ad211f42598c0f00fe000c07e8b8d011635d4018806702be01ac02180c300b601945e3407f972a19cc0f080110ae6137426740498046003c03e800301fa01243eb804e8097008c007807d005e03f40248cc6801f008c002804b163201f403f803d00f200141ef839105b601a46078d6901fa31d4061800f12d202644db407f809600142ac83d680fb0fb461d404b8046012c03cc31d07d210a41cd404b80960f4c001802300a31a9435886b90d761abc2788c4a801f119c51f800f018633144b4404b804634940028dab00a22adc467895d147e275c03c804a80b725f447f8a0f13e609142dd405198ea03f40418050804700141c983d70ab2008c2868003166a00f424486690ae60a6c15a4039935e257454d8876801b0cac00686c48047000c1cc8397072614342a283d706d60df459a803d00aa0cc401186910091008e2868005091215cc69082b30552151401c805b01fa008c2988462807303ec6d580391a46347c29a407b844a1f4c0cc81f280e703bc1eb402580e619f401240158332005201dc03d007501d61b8811280d3036403440738ee60f0c3b6406f86d60dc450f847680d3151405c82a30a2a327a032c0771199005e103801680c313c4337867880870204021405f86260bfa029c1b7186500ee02a8348804706e419f8022805312d41a5401f831a33f200dc49909de17bc125401983521c22004c36b18560dc42674005800600141fc80090a5e14ea00bc73f002d005625e81f2801b1acc1de83b70edd002600280dd07f2017c00f801b000a03741fc810b010602440138029007a1a4407b80fb003203fc2a280031a4a148c14282db056a192c004801500aa19a46298349001a222c39687250cae1ca200ac64b056a306c01d829b0bba088c05e82dd09aa1c8c390806f0e3d002632582b5007a15141c58015165a014c60d80550cd2314c0068009111606cc5f881fd07720c3a00ac64b056a00f42a2814100ca005403084eb0cd2314c1b3888b036632645f840618536088c0f780bd0df207f436a40538a8a10ac01d8054803f006c00280dd07f2042c00c8003004e00a407b8d25050a0b6c15a864b05820b0c051401b800a03741fc810b010602440398027005200f434880f701f6006407f85450716000c0d282b30552162429182db0c96007c15b856b0ad234c4220807b00a636640c981f30fa6) (q (ReplayFast.packedGroup 6 0x8c3558645031a010a003c0050d7200443588007035e1aba003c00507be1ae4159869f00061a942a186810962161c29086ab000e1ad400e8b7309a61ee415c82b704de00d435181fb0a2a12f401c8379009e081a003c3df0d721a9400886b105e22cb40268377088a0f14032803706ce13fc406802a800b0acc34f80030d4a146400286811af60ab42bd86b30d561af428286a70a22156c34a822d0c061ad465b82f1163a2cb423287a5056e001a002c0050d6602a42c0803e800b004435886af064e0acc34f849f00060edc32786370996187434d83390ab60b7435e801f0af600943c982ad1632111400240118036004200ac64b0d6d004600a80030d66004435d849b0d7a1a9427a83c8802b004435d849b0d7a1eac35c83d11ab100461b58011002a0e4c1bc4015802a004415686ab0d7a0dac07180490d4e00ec052821f07b63632008c36b00221abc340858700160de2008c6bd0d720ab4355853d093a0c94159869f031a004435a8b190082161a002c2b7000900f61e083d30d261ac201cc19d007a00e40fa404f843e0532026cb2d05e212b45be834d063e2ec2025c4431a8210fa024c2bb0ded00a631d80288057150401540478d661ac41dc86ba808b1a04178800b0866161a021c53f06522dc2020c00b195100fe1bc8cc106fd00b65e986bc804b14342bd853280370004654401980ee0d52008c40508a611ea005c03f00160fac159839107260e2c008806f00321b84374802d0dc900661c8800b07d600440378003007e0e4c00c872f0eee1db4664822d055a1d5a00cc39100160fac008806f007e15f41c5801900362004632401b855a1d4a00cc03f09f60044001800b0afa0e4c1c581270036010434b863d04961cac67384f10a3a1114061883d057a006200dc74500361c72008c00b0afa0e4c156801309560ab4001803f00160fac1fa82b307220e4c01280430dd21cbc3b287570422140c20c870d0022101c0e8877a8023063424f82890eda196469883230021010e1c9839100160fd401282ad000600fc1fc83eb05660f7c021844508b2116c2268b630242337416d83d116361a642f485eb0dce1d5424f818d036225643178a3a808700fc27d80030716010434c86970c9218f428e84f119721c92020c03f07a22c6a01fc00b0afa1af2012c2b105662cb45be82f1004a02dc16d848902a1002e159839316321a045d182ad0906002c1b586590c0a0f041be82dd092e00fc35c86b50a82101431a8cad0ece1bb4322818d064a2dc201fc7530eae18d43ad400b855a2c641c9800100161d3c3a987570b7a1d6a005c39305661a040008ba3092e0ac458c854100161e04374872f0eca1db43bb818d04220c9c2818369080a00fa005c00105622c6400587330e4e16f4395400b96321ad4159800100161b842de86ec80170acc229821100022e8c242847d16320e441ca802316e6063409185e70572191415b81a903f62c8c6c98ce503e20a5c00580e301fa0fb408488010e2229ba00dc123003500fe27b84d8807b00f4023403b807a106a01cc03d03d9005e1e68016806f1ae41c686b2806313b401840358d4a1ae413886a680670f141a94031889a15445b4800c802f0da400b402f8a16083a00cc0190e19006e229801a805b0f34632402b84220182014c63d09e2126422982290f1100962568024804f0db461b402585e2336a011c4530da5008635d86b10d5e135c352401f89ba0dda00bc361074d00561b583db075d004e35386530d55003e1dc800e8023038c00f400f898e15443428633162a0f3a006c49b097d002e34082b30fad002627685ec800f337460d8264800b1aac34f86a51b6e1ad2000c005000200241c5800701f2309466b800e800f001400080090026003400580070021004e0088009011a0c741c9836280230014000800918ea0082007c6b105ee1ada006c0fb0011002e692808d0801002600080050a8a002400582a3193a145405080150ae1002e0088009001a0004002840106b2002c612804901fa2e4c59683df001d00460028001184a002c0048d250cfe15c42df82dd09f201245968a1f07160042006c009001600140008c251a5a30ec1a4800d18ce15c45ad84db0a8a0424001801718ba2fbc2bb8a18802330940618025034d00260058023063a00440028001184a0d6c1af845d000603f4013805106d603a400480ef076a004c15a402796321ef415684dd00ea133a011c0050022002c00084011a4a008c5c980fc804700140008021984a017c00b40118002002c6968005184a008458c8ba308fa15c426e85bf028e319c17989ed0022042403680168043000407b8d310006002c028401795f22c1c1a888ce801b0fdc50d400b800a0004612850d187e2ddc1c98397001a151400a848908fa002c33f82f11a46373429a4015890e0154011400d80060054000800516ee11f40068c3f18a22e8c5c8850d090e1514053839309122e6c14e82b50cb203d40d2803306b6015c01c401581ee0036000800516ee11f45d18d3107260d6c0068b02801f030c46b8a4b136e25a403b82568003003c07c80008027322c09880168003000400a800f000a1514010804908162e9425c8513053a004c1f480590056110c0018c150062337458e40138092144c25c840b0a8a0d240098d0d0059004e25680128043005401083e919dd) (ReplayFast.packedGroup 4 0x70d66004435883c5065200141c5853f06d2000435e8cc9001e140c58f8c09002e1a6434b86bb076e189431386af00320e240018045081e1a9401786b4800f001400886b100160e4c00086b909fe1af400386550c01001600286bb093600243428003194e1a92004c00500121ae4006801300221ac435d83bb0d5e000c35284f5004e185458a853f06d2332435e8c430a1a1edc2bf84450a9a1adc25c8c27174a012c35a8253080a333435340138c66004433a86b0801b001400886b1008e003434286330ce9003600880470f0e1aea004c0050d760044003868d0d0a192400e80090d66011c27680110d6200cc006803105ea111400a4009800600243558005000e1a1400e8b230d161aec27680110d6214fc352821106d213fc5ef80290b361adc35a8291056e0ad43ec805d007a1aba004c0050006002400886b107960082004c0030d4a0014003868d17ae0aa434f802300e21ad2003c0090d75001600f80050d72001c359801b0d7a13ec00186a509e20acc34f849f0cc219dc15686ab0026339c15b802d004a1adc5ce8b13076206745d48220804b127c22684be803f001435c80070d66006c00ec6bd09f600443588b150c01006e159869f093e000c35280110d62190435a82ad080a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21473 : (runProg 6 (evenMask 217) (s21473,get4 s21473 0) p21473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h40 h64 h74 h78 h79 h94 h96 h103 h106 h107 h110 h120 h122
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4069 u15 15) u32 32) u79 79) u96 96)
  have u66 := (R (R (R (R Z4070 u15 15) u32 32) u79 79) u96 96)
  have u3 := (R (R (R (R Z4071 u15 15) u32 32) u79 79) u96 96)
  have u67 := (R (R (R (R Z4072 u15 15) u32 32) u79 79) u96 96)
  have u39 := (R (R (R (R (R Z4980 u15 15) u32 32) u79 79) u96 96) u103 103)
  have u43 := (R (R (R (R (R Z4982 u15 15) u32 32) u79 79) u96 96) u107 107)
  have u56 := (R (R (R (R (R Z4987 u15 15) u32 32) u79 79) u96 96) u120 120)
  have u55 := (R u56 (R u53 (R u39 Z2809 39) 53) 56)
  have good : Claims4 f s21473 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6577 u40 40),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u56 Z1198 56),Z7429,(R u56 Z1198 56),(R u56 Z1198 56)⟩,(R Z2504 u110 110),Z3589⟩,⟨⟨(R u68 Z361 68),(R Z6883 u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1435,(R Z7599 u40 40),Z1435,Z1435⟩,(R u117 Z2739 117),Z3866⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z7077 u74 74),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1818,(R (R Z7838 u40 40) u110 110),Z1818,Z1818⟩,(R u57 Z3003 57),Z5233⟩,⟨⟨(R u68 Z1012 68),(R Z7198 u110 110),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u43 Z2196 43),Z3302,(R (R Z5651 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z6742 u40 40) u74 74),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1277 121),(R Z7457 u110 110),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2602,Z3680⟩,⟨⟨(R u65 Z427 65),(R Z6940 u40 40),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1485,(R Z7661 u40 40),Z1485,Z1485⟩,(R u53 Z2758 53),(R (R Z4909 u15 15) u79 79)⟩,⟨⟨Z864,(R Z7111 u74 74),Z864,Z864⟩,(R u68 Z1864 68),(R Z3075 u64 64),Z5322⟩,⟨⟨(R u117 Z1069 117),(R Z7247 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2316,Z3375,(R Z6030 u74 74)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6786,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1346,Z7481,Z1346,Z1346⟩,Z2663,Z3762⟩,⟨⟨(R u4 Z548 4),Z7014,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1590,(R Z7686 u64 64),Z1590,Z1590⟩,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R (R Z4997 u15 15) u79 79)⟩,⟨⟨(R Z916 u66 66),(R Z7143 u74 74),(R Z916 u66 66),(R Z916 u66 66)⟩,Z1962,(R u57 (R u53 Z3123 53) 57),Z5429⟩,⟨⟨(R u94 Z1117 94),(R Z7319 u64 64),(R u94 Z1117 94),(R u94 Z1117 94)⟩,Z2401,Z3428,(R (R Z6146 u40 40) u74 74)⟩⟩,⟨⟨⟨(R u78 Z269 78),Z6854,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1387,(R Z7540 u40 40),Z1387,Z1387⟩,Z2701,Z3826⟩,⟨⟨(R Z595 u74 74),(R Z7046 u74 74),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1724,(R (R Z7729 u64 64) u110 110),Z1724,Z1724⟩,(R u121 Z2940 121),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨(R u4 Z973 4),(R (R Z7166 u64 64) u74 74),(R u4 Z973 4),(R u4 Z973 4)⟩,(R (R Z2080 u103 103) u120 120),Z3242,(R (R Z5590 u32 32) u96 96)⟩,⟨⟨Z1163,Z7402,Z1163,Z1163⟩,Z2458,Z3505,Z6350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6662 u40 40),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1233 u96 96) u120 120),Z7435,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R u121 (R u117 Z2538 117) 121),Z3595⟩,⟨⟨(R u68 Z371 68),(R Z6893 u74 74),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1443 u96 96),(R Z7621 u40 40),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u117 Z2744 117),Z3875⟩,⟨⟨(R u78 Z799 78),(R Z7083 u74 74),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1833 4),(R (R Z7842 u40 40) u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z3014 57),(R (R Z5241 u32 32) u96 96)⟩,⟨⟨Z1018,(R Z7221 u40 40),Z1018,Z1018⟩,(R u43 Z2212 43),(R (R Z3316 u96 96) u120 120),(R Z5958 u74 74)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z6747 u64 64) u74 74),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1290,(R Z7462 u40 40),Z1290,Z1290⟩,Z2609,Z3721⟩,⟨⟨(R Z436 u74 74),Z6957,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u94 (R u78 Z1534 78) 94),Z7668,(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,(R u53 Z2763 53),(R (R Z4958 u15 15) u79 79)⟩,⟨⟨(R Z888 u2 2),(R Z7115 u74 74),(R Z888 u2 2),(R Z888 u2 2)⟩,(R u53 (R u39 Z1885 39) 53),Z3088,(R (R Z5345 u32 32) u96 96)⟩,⟨⟨Z1079,(R Z7278 u40 40),Z1079,Z1079⟩,Z2334,Z3384,(R Z6078 u40 40)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z6792 u64 64),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1358,(R Z7487 u64 64),Z1358,Z1358⟩,Z2668,Z3778⟩,⟨⟨(R u4 Z557 4),(R (R Z7023 u40 40) u110 110),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z7704 u64 64),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u57 Z2916 57),(R (R Z5036 u15 15) u79 79)⟩,⟨⟨(R Z941 u3 3),(R (R Z7151 u64 64) u74 74),(R Z941 u3 3),(R Z941 u3 3)⟩,(R Z1972 u110 110),(R u121 (R u117 Z3149 117) 121),(R (R Z5441 u32 32) u96 96)⟩,⟨⟨Z1125,(R Z7342 u64 64),Z1125,Z1125⟩,(R u43 Z2407 43),Z3470,(R (R Z6166 u64 64) u74 74)⟩⟩,⟨⟨⟨Z310,Z6860,Z310,Z310⟩,⟨Z1391,(R (R Z7553 u40 40) u110 110),Z1391,Z1391⟩,(R Z2714 u120 120),Z3830⟩,⟨⟨(R u78 Z632 78),(R (R Z7052 u64 64) u74 74),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u106 Z1743 106),(R Z7785 u40 40),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u121 Z2944 121),(R (R Z5124 u32 32) u96 96)⟩,⟨⟨(R u4 Z982 4),(R (R Z7172 u64 64) u74 74),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u57 (R u43 Z2095 43) 57),Z3246,(R (R Z5625 u32 32) u96 96)⟩,⟨⟨Z1169,Z7409,Z1169,Z1169⟩,Z2485,Z3531,(R Z6400 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6700 u64 64) u110 110),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1242 57),Z7439,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2560,Z3633⟩,⟨⟨(R u68 Z378 68),(R (R Z6900 u64 64) u74 74),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1469 u30 30),Z7636,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u117 Z2749 117),Z3880⟩,⟨⟨(R u1 Z817 1),(R (R Z7094 u64 64) u74 74),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u68 Z1851 68),(R u121 Z3029 121),(R (R Z5246 u32 32) u96 96)⟩,⟨⟨(R u53 Z1041 53),Z7233,(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R u106 Z2279 106),Z3341,Z5974⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z6758 u40 40),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R Z1313 u30 30),Z7469,(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2623,Z3732⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),Z6973,(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨(R u94 (R u78 Z1545 78) 94),(R (R Z7674 u40 40) u110 110),(R u94 (R u78 Z1545 78) 94),(R u94 (R u78 Z1545 78) 94)⟩,(R u117 Z2787 117),(R (R (R (R Z4983 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨Z897,(R Z7120 u74 74),Z897,Z897⟩,(R u117 Z1914 117),Z3098,(R (R Z5350 u32 32) u96 96)⟩,⟨⟨(R Z1101 u30 30),Z7285,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2345 u110 110),Z3415,(R Z6106 u74 74)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z6818,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1370,(R Z7506 u40 40),Z1370,Z1370⟩,(R u56 Z2673 56),Z3786⟩,⟨⟨(R u4 Z564 4),(R Z7032 u110 110),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1659,(R Z7712 u40 40),Z1659,Z1659⟩,(R u57 Z2921 57),Z5070⟩,⟨⟨Z958,(R Z7156 u74 74),Z958,Z958⟩,(R u39 Z1995 39),(R (R Z3181 u30 30) u64 64),(R (R Z5514 u32 32) u96 96)⟩,⟨⟨Z1135,Z7368,Z1135,Z1135⟩,(R u43 (R u39 Z2418 39) 43),Z3489,Z6266⟩⟩,⟨⟨⟨(R (R (R Z333 u67 67) u79 79) u103 103),(R Z6869 u40 40),(R (R (R Z333 u67 67) u79 79) u103 103),(R (R (R Z333 u67 67) u79 79) u103 103)⟩,⟨Z1398,(R Z7565 u64 64),Z1398,Z1398⟩,(R Z2718 u120 120),Z3837⟩,⟨⟨Z644,(R Z7068 u74 74),Z644,Z644⟩,⟨(R u106 Z1755 106),(R (R Z7807 u40 40) u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u57 Z2950 57),Z5133⟩,⟨⟨(R u4 Z989 4),Z7189,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u121 Z2126 121),Z3258,(R (R Z5632 u32 32) u96 96)⟩,⟨⟨Z1177,Z7416,Z1177,Z1177⟩,Z2489,Z3566,(R Z6470 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R Z6733 u74 74),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1270 121),Z7453,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2582,Z3671⟩,⟨⟨(R u1 Z389 1),(R Z6926 u40 40),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1473,(R Z7642 u64 64),Z1473,Z1473⟩,(R u56 (R u53 Z2754 53) 56),Z3884⟩,⟨⟨(R u65 Z849 65),(R (R Z7106 u64 64) u74 74),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u68 Z1859 68),Z3052,Z5305⟩,⟨⟨(R u117 Z1062 117),Z7240,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u106 Z2284 106),Z3357,Z6002⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6781,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u94 Z1325 94),(R (R Z7475 u40 40) u110 110),(R u94 Z1325 94),(R u94 Z1325 94)⟩,Z2647,Z3739⟩,⟨⟨(R (R (R Z541 u67 67) u79 79) u107 107),Z6990,(R (R (R Z541 u67 67) u79 79) u107 107),(R (R (R Z541 u67 67) u79 79) u107 107)⟩,⟨Z1564,Z7680,Z1564,Z1564⟩,(R u117 Z2843 117),(R (R (R (R Z4988 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R Z911 u66 66),(R Z7125 u74 74),(R Z911 u66 66),(R Z911 u66 66)⟩,(R Z1945 u40 40),(R Z3102 u122 122),Z5405⟩,⟨⟨(R u94 Z1110 94),(R Z7301 u40 40),(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2351,Z3422,(R Z6118 u74 74)⟩⟩,⟨⟨⟨(R u78 Z256 78),Z6832,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1375,(R Z7511 u64 64),Z1375,Z1375⟩,(R u56 Z2683 56),Z3801⟩,⟨⟨(R u68 Z581 68),(R Z7038 u74 74),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1698 65),(R Z7721 u40 40),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2929 57),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R Z967 u67 67),(R (R Z7160 u40 40) u74 74),(R Z967 u67 67),(R Z967 u67 67)⟩,Z2071,(R (R Z3205 u110 110) u122 122),(R (R Z5519 u32 32) u96 96)⟩,⟨⟨Z1157,(R Z7397 u64 64),Z1157,Z1157⟩,(R (R Z2450 u79 79) u107 107),Z3498,Z6316⟩⟩,⟨⟨⟨(R u4 Z340 4),Z6876,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1420 u32 32),Z7576,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u53 Z2735 53),Z3859⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z7073 u74 74),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z7822 u40 40) u64 64),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,Z2999,(R (R Z5209 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),Z7194,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),Z3263,(R (R Z5641 u32 32) u96 96)⟩,⟨⟨Z1181,Z7425,Z1181,Z1181⟩,Z2499,Z3582,Z6526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z6578 u40 40),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1203 u32 32),Z7431,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R Z2506 u110 110),Z3591⟩,⟨⟨(R u68 Z365 68),(R Z6887 u74 74),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1436,Z7603,Z1436,Z1436⟩,(R u117 Z2740 117),Z3868⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z7078 u74 74) u110 110),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1822 4),(R (R (R Z7839 u40 40) u64 64) u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 (R u43 Z3011 43) 57),(R (R Z5235 u32 32) u96 96)⟩,⟨⟨(R u68 Z1013 68),Z7200,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u43 Z2198 43),(R (R Z3312 u96 96) u120 120),Z5822⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R Z6743 u74 74),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u121 Z1279 121),Z7459,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2605,Z3683⟩,⟨⟨(R u65 Z428 65),Z6944,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,Z7665,Z1487,Z1487⟩,(R u53 Z2760 53),(R (R (R (R Z4924 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨Z882,(R (R Z7112 u40 40) u74 74),Z882,Z882⟩,Z1871,Z3084,Z5325⟩,⟨⟨Z1070,(R Z7259 u40 40),Z1070,Z1070⟩,Z2318,Z3376,Z6042⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z6787 u40 40),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1347,(R Z7482 u64 64),Z1347,Z1347⟩,Z2665,Z3763⟩,⟨⟨(R u4 Z551 4),Z7020,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1592,(R Z7687 u64 64),Z1592,Z1592⟩,(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),(R (R Z4999 u15 15) u79 79)⟩,⟨⟨Z935,(R (R Z7144 u64 64) u74 74),Z935,Z935⟩,Z1963,(R u121 (R u117 Z3136 117) 121),(R (R Z5435 u32 32) u96 96)⟩,⟨⟨(R u94 Z1119 94),Z7330,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R u43 Z2402 43),Z3441,(R (R Z6148 u40 40) u74 74)⟩⟩,⟨⟨⟨(R u78 Z274 78),Z6856,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1388,(R Z7546 u40 40),Z1388,Z1388⟩,Z2706,Z3827⟩,⟨⟨Z599,(R (R Z7047 u40 40) u74 74),Z599,Z599⟩,⟨(R (R Z1734 u2 2) u42 42),Z7730,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,(R u121 Z2941 121),(R (R Z5120 u32 32) u96 96)⟩,⟨⟨(R u4 Z976 4),(R (R Z7168 u74 74) u110 110),(R u4 Z976 4),(R u4 Z976 4)⟩,(R (R Z2081 u103 103) u120 120),Z3243,(R (R Z5591 u32 32) u96 96)⟩,⟨⟨Z1165,Z7403,Z1165,Z1165⟩,Z2467,Z3527,(R Z6378 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z6666 u40 40),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R (R Z1234 u96 96) u120 120),Z7436,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R u121 (R u117 Z2544 117) 121),Z3596⟩,⟨⟨(R u68 Z372 68),(R Z6894 u74 74),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1444,(R Z7628 u110 110),Z1444,Z1444⟩,(R u117 Z2745 117),Z3876⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z7084 u74 74),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1834 4),(R (R Z7851 u64 64) u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 (R u43 Z3015 43) 57),(R (R Z5242 u32 32) u96 96)⟩,⟨⟨(R u53 Z1027 53),Z7227,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2242,Z3317,Z5962⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6749,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1302,Z7466,Z1302,Z1302⟩,(R Z2610 u122 122),Z3727⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R Z6958 u64 64),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨(R u94 Z1535 94),Z7671,(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u117 Z2784 117),(R (R (R (R Z4966 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R Z889 u2 2),(R Z7116 u74 74),(R Z889 u2 2),(R Z889 u2 2)⟩,(R u117 Z1903 117),Z3095,(R (R Z5346 u32 32) u96 96)⟩,⟨⟨Z1088,(R (R Z7279 u40 40) u110 110),Z1088,Z1088⟩,Z2336,Z3385,Z6094⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z6800 u40 40),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1363,(R Z7488 u64 64),Z1363,Z1363⟩,Z2669,Z3780⟩,⟨⟨(R u4 Z560 4),(R Z7024 u40 40),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1601 u96 96),(R Z7706 u40 40),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u57 Z2917 57),(R (R Z5044 u15 15) u79 79)⟩,⟨⟨Z950,(R (R Z7152 u40 40) u74 74),Z950,Z950⟩,(R Z1974 u110 110),Z3158,Z5494⟩,⟨⟨Z1129,(R Z7347 u40 40),Z1129,Z1129⟩,(R u43 (R u39 Z2412 39) 43),Z3471,(R (R Z6168 u64 64) u74 74)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z6861,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1392,(R Z7555 u40 40),Z1392,Z1392⟩,(R Z2715 u120 120),Z3832⟩,⟨⟨(R u78 Z633 78),(R (R Z7062 u40 40) u74 74),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u106 Z1746 106),(R Z7797 u40 40),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R (R u121 Z2945 121) u122 122),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨(R u4 Z984 4),Z7173,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u121 (R u106 Z2115 106) 121),Z3247,(R (R Z5626 u32 32) u96 96)⟩,⟨⟨Z1172,(R Z7410 u64 64),Z1172,Z1172⟩,Z2486,Z3534,(R Z6426 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1248 57),(R Z7440 u110 110),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2575,Z3635⟩,⟨⟨(R u68 Z379 68),Z6905,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1470 u30 30),(R Z7637 u40 40),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u117 Z2751 117),Z3881⟩,⟨⟨(R u65 Z840 65),(R Z7095 u74 74),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u68 Z1853 68),(R u121 Z3036 121),Z5251⟩,⟨⟨(R u117 Z1053 117),(R Z7234 u110 110),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u106 Z2280 106),Z3352,Z5978⟩⟩,⟨⟨⟨Z175,Z6762,Z175,Z175⟩,⟨(R u94 Z1315 94),Z7472,(R u94 Z1315 94),(R u94 Z1315 94)⟩,(R Z2634 u55 55),Z3733⟩,⟨⟨Z493,(R Z6976 u40 40),Z493,Z493⟩,⟨(R u94 (R u78 Z1546 78) 94),(R Z7675 u40 40),(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,(R u117 Z2788 117),(R (R (R (R Z4984 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨Z899,(R (R Z7122 u40 40) u74 74),Z899,Z899⟩,(R u117 Z1917 117),(R Z3099 u122 122),(R (R Z5351 u32 32) u96 96)⟩,⟨⟨(R Z1102 u30 30),(R Z7286 u64 64),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2346 u110 110),Z3417,(R Z6110 u74 74)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R Z6823 u40 40),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1372,Z7507,Z1372,Z1372⟩,(R u56 Z2677 56),Z3787⟩,⟨⟨(R u4 Z566 4),(R (R Z7033 u64 64) u110 110),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u1 Z1663 1),(R Z7718 u40 40),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2922 57),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨Z961,(R (R Z7157 u64 64) u74 74),Z961,Z961⟩,(R (R (R u39 Z1998 39) u40 40) u55 55),(R (R Z3182 u30 30) u64 64),(R (R Z5515 u32 32) u96 96)⟩,⟨⟨Z1137,(R Z7382 u64 64),Z1137,Z1137⟩,Z2430,Z3491,(R Z6270 u40 40)⟩⟩,⟨⟨⟨Z334,(R (R Z6870 u40 40) u110 110),Z334,Z334⟩,⟨(R Z1415 u32 32),(R Z7566 u64 64),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u53 Z2724 53),Z3839⟩,⟨⟨Z645,(R Z7069 u74 74),Z645,Z645⟩,⟨(R Z1761 u66 66),(R Z7816 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u57 Z2951 57),Z5167⟩,⟨⟨(R u4 Z990 4),Z7190,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u121 Z2128 121),Z3259,(R (R Z5635 u32 32) u96 96)⟩,⟨⟨Z1178,(R Z7417 u40 40),Z1178,Z1178⟩,Z2490,Z3568,(R Z6492 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R Z6734 u74 74),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1271 121),Z7454,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2585,Z3672⟩,⟨⟨(R u1 Z392 1),Z6934,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1474 94),(R Z7654 u40 40),(R u94 Z1474 94),(R u94 Z1474 94)⟩,(R u56 (R u53 Z2755 53) 56),Z3885⟩,⟨⟨(R u65 Z851 65),(R Z7107 u74 74),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u68 Z1860 68),Z3072,Z5312⟩,⟨⟨(R u117 Z1064 117),(R Z7242 u40 40),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2293 u107 107),Z3359,Z6021⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6782,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z7476 u40 40),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,Z2649,Z3749⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u107 107),(R Z6991 u64 64),(R (R (R Z544 u67 67) u79 79) u107 107),(R (R (R Z544 u67 67) u79 79) u107 107)⟩,⟨Z1566,(R Z7681 u64 64),Z1566,Z1566⟩,(R u117 Z2845 117),(R (R (R (R Z4989 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R Z913 u66 66),(R Z7126 u74 74),(R Z913 u66 66),(R Z913 u66 66)⟩,(R Z1947 u40 40),(R u57 (R u53 Z3110 53) 57),Z5409⟩,⟨⟨(R u94 Z1113 94),Z7305,(R u94 Z1113 94),(R u94 Z1113 94)⟩,Z2356,Z3424,(R Z6122 u74 74)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z6833 u40 40),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1377,(R Z7516 u40 40),Z1377,Z1377⟩,(R u56 Z2684 56),Z3803⟩,⟨⟨(R u68 Z589 68),(R Z7039 u74 74),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1700 65),(R (R Z7722 u40 40) u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2936 121),Z5107⟩,⟨⟨(R Z968 u67 67),(R (R Z7161 u40 40) u74 74),(R Z968 u67 67),(R Z968 u67 67)⟩,(R (R Z2077 u103 103) u120 120),(R (R Z3232 u55 55) u64 64),(R (R Z5520 u32 32) u96 96)⟩,⟨⟨Z1158,Z7398,Z1158,Z1158⟩,(R (R (R Z2452 u79 79) u103 103) u107 107),Z3500,(R Z6326 u40 40)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R Z6877 u64 64),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1422,(R Z7577 u64 64),Z1422,Z1422⟩,(R (R u53 Z2736 53) u55 55),Z3860⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z7074 u74 74),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z7831 u64 64),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 Z3000 57),Z5220⟩,⟨⟨(R u68 Z1006 68),Z7195,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R u106 (R Z2186 u74 74) 106) u122 122),Z3291,(R (R Z5644 u32 32) u96 96)⟩,⟨⟨Z1182,Z7426,Z1182,Z1182⟩,Z2500,Z3583,Z6528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6589,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1230 u96 96) u120 120),Z7432,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R u57 (R u53 Z2512 53) 57),Z3593⟩,⟨⟨(R u68 Z366 68),(R Z6889 u74 74),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1441 u96 96),(R Z7606 u40 40),(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u117 Z2741 117),Z3873⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z7080 u74 74),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1827 4),(R Z7840 u40 40),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z3012 57),(R (R Z5239 u32 32) u96 96)⟩,⟨⟨(R u68 Z1015 68),(R Z7201 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u43 Z2207 43),(R (R Z3314 u96 96) u120 120),Z5854⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z6744 u74 74) u110 110),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1282,(R Z7460 u64 64),Z1282,Z1282⟩,(R Z2607 u122 122),Z3684⟩,⟨⟨(R u65 Z430 65),(R Z6945 u64 64),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,(R Z7666 u64 64),Z1499,Z1499⟩,(R u53 Z2761 53),(R (R (R (R Z4939 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R Z885 u2 2),(R Z7113 u74 74),(R Z885 u2 2),(R Z885 u2 2)⟩,(R u53 (R u39 Z1874 39) 53),Z3086,(R (R Z5340 u32 32) u96 96)⟩,⟨⟨Z1076,(R Z7266 u40 40),Z1076,Z1076⟩,Z2319,Z3378,Z6046⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6788,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1349,(R Z7484 u110 110),Z1349,Z1349⟩,Z2666,Z3775⟩,⟨⟨(R u4 Z554 4),(R Z7021 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1594,(R Z7699 u40 40),Z1594,Z1594⟩,(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),(R (R Z5000 u15 15) u79 79)⟩,⟨⟨(R Z938 u3 3),(R (R Z7146 u40 40) u74 74),(R Z938 u3 3),(R Z938 u3 3)⟩,Z1969,(R u121 (R u117 Z3142 117) 121),(R (R Z5437 u32 32) u96 96)⟩,⟨⟨(R u94 Z1120 94),Z7334,(R u94 Z1120 94),(R u94 Z1120 94)⟩,(R u39 Z2403 39),Z3443,(R Z6162 u74 74)⟩⟩,⟨⟨⟨(R Z277 u66 66),(R Z6857 u40 40),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1389,(R Z7551 u64 64),Z1389,Z1389⟩,Z2707,Z3828⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z7048 u74 74),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1736 u2 2) u42 42),(R Z7731 u64 64),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,(R u121 Z2942 121),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2082 u120 120),Z3244,(R (R Z5595 u32 32) u96 96)⟩,⟨⟨Z1166,Z7404,Z1166,Z1166⟩,(R (R Z2475 u40 40) u64 64),Z3528,Z6394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6677,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,Z7437,Z1235,Z1235⟩,(R u121 (R u117 Z2550 117) 121),Z3613⟩,⟨⟨(R u68 Z373 68),(R (R Z6895 u40 40) u74 74),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1445 u96 96),Z7630,(R Z1445 u96 96),(R Z1445 u96 96)⟩,(R u117 Z2747 117),Z3877⟩,⟨⟨Z811,(R (R Z7089 u40 40) u74 74),Z811,Z811⟩,⟨(R u4 Z1838 4),(R Z7852 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z3026 121),(R (R Z5244 u32 32) u96 96)⟩,⟨⟨(R u53 Z1032 53),Z7230,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u43 Z2248 43),Z3331,Z5966⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6752,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1310 u30 30),(R Z7467 u64 64),(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R Z2611 u122 122),Z3729⟩,⟨⟨(R (R Z464 u2 2) u42 42),(R Z6965 u40 40),(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R Z7672 u64 64),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,(R u117 Z2785 117),(R (R Z4973 u15 15) u79 79)⟩,⟨⟨(R Z890 u2 2),(R (R Z7117 u64 64) u74 74),(R Z890 u2 2),(R Z890 u2 2)⟩,(R u117 Z1905 117),Z3096,(R (R Z5347 u32 32) u96 96)⟩,⟨⟨(R Z1097 u30 30),(R Z7281 u40 40),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R Z2342 u110 110),Z3412,(R Z6098 u64 64)⟩⟩,⟨⟨⟨Z225,Z6804,Z225,Z225⟩,⟨Z1364,Z7499,Z1364,Z1364⟩,(R u56 Z2671 56),Z3782⟩,⟨⟨(R u4 Z561 4),(R Z7025 u40 40),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1602 u79 79) u96 96),Z7710,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u57 Z2918 57),(R (R Z5060 u32 32) u96 96)⟩,⟨⟨Z954,(R Z7153 u74 74),Z954,Z954⟩,(R Z1975 u110 110),(R Z3179 u64 64),Z5497⟩,⟨⟨Z1132,Z7351,Z1132,Z1132⟩,(R u43 Z2413 43),Z3472,Z6174⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),Z6867,(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z329 u67 67) u79 79) u103 103)⟩,⟨Z1393,(R (R Z7556 u40 40) u64 64),Z1393,Z1393⟩,Z2716,Z3833⟩,⟨⟨(R u78 Z634 78),(R Z7066 u74 74),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u106 Z1749 106),(R (R Z7804 u40 40) u110 110),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u57 Z2947 57),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨(R u4 Z986 4),(R Z7182 u40 40),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u121 (R u106 Z2117 106) 121),Z3256,(R (R Z5629 u32 32) u96 96)⟩,⟨⟨Z1174,Z7414,Z1174,Z1174⟩,Z2487,Z3540,Z6442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6725 u40 40),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1265 121),Z7442,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2576,Z3637⟩,⟨⟨Z384,(R Z6911 u40 40),Z384,Z384⟩,⟨(R Z1471 u30 30),Z7638,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u117 Z2752 117),Z3882⟩,⟨⟨(R u65 Z843 65),(R (R Z7101 u40 40) u74 74),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u68 Z1854 68),(R u121 Z3038 121),Z5285⟩,⟨⟨(R u117 Z1056 117),Z7236,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u106 Z2281 106),Z3353,Z5982⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6763 u64 64),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1316,(R Z7473 u64 64),Z1316,Z1316⟩,Z2645,Z3735⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z6981 u64 64),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R u94 Z1548 94) u96 96),(R Z7676 u40 40),(R (R u94 Z1548 94) u96 96),(R (R u94 Z1548 94) u96 96)⟩,(R u117 Z2789 117),(R (R (R (R Z4985 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨Z905,(R Z7123 u74 74),Z905,Z905⟩,Z1924,(R Z3100 u122 122),Z5398⟩,⟨⟨(R u94 Z1104 94),(R Z7291 u64 64),(R u94 Z1104 94),(R u94 Z1104 94)⟩,Z2347,Z3418,(R Z6112 u74 74)⟩⟩,⟨⟨⟨(R Z251 u2 2),(R Z6828 u64 64),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1373,(R Z7508 u110 110),Z1373,Z1373⟩,(R u56 Z2678 56),Z3789⟩,⟨⟨(R u68 Z577 68),(R Z7035 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1689 65),(R (R Z7719 u40 40) u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2926 57),(R (R Z5089 u32 32) u96 96)⟩,⟨⟨(R Z964 u67 67),(R (R Z7158 u40 40) u74 74),(R Z964 u67 67),(R Z964 u67 67)⟩,(R (R (R u39 Z2001 39) u40 40) u55 55),(R Z3183 u30 30),(R (R Z5516 u32 32) u96 96)⟩,⟨⟨Z1146,(R Z7386 u40 40),Z1146,Z1146⟩,(R (R Z2448 u103 103) u107 107),Z3493,Z6286⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z6872 u40 40),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1418,Z7567,Z1418,Z1418⟩,(R u53 Z2725 53),Z3854⟩,⟨⟨(R Z651 u79 79),(R Z7070 u74 74),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1765,(R Z7818 u40 40),Z1765,Z1765⟩,(R u57 Z2953 57),Z5184⟩,⟨⟨(R u68 Z999 68),Z7191,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u106 Z2164 106),Z3260,(R (R Z5638 u32 32) u96 96)⟩,⟨⟨Z1179,Z7421,Z1179,Z1179⟩,Z2497,Z3575,(R Z6510 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R Z6736 u74 74),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1274 121),(R Z7455 u40 40),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2598,Z3675⟩,⟨⟨(R u1 Z398 1),Z6935,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1476 94),(R Z7659 u64 64),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u56 (R u53 Z2756 53) 56),Z3886⟩,⟨⟨(R u65 Z854 65),(R Z7109 u74 74),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u68 Z1862 68),(R Z3073 u64 64),(R (R Z5314 u32 32) u96 96)⟩,⟨⟨(R u117 Z1065 117),(R Z7244 u110 110),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2299,Z3372,Z6022⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6784,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1341,(R Z7477 u40 40),Z1341,Z1341⟩,Z2660,Z3756⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z7003 u40 40),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1568,(R Z7683 u110 110),Z1568,Z1568⟩,(R u117 Z2847 117),(R (R (R (R Z4990 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R Z914 u66 66),(R (R Z7127 u64 64) u74 74),(R Z914 u66 66),(R Z914 u66 66)⟩,(R Z1948 u40 40),(R u57 (R u53 Z3116 53) 57),Z5410⟩,⟨⟨Z1114,(R Z7306 u64 64),Z1114,Z1114⟩,Z2362,Z3425,(R Z6126 u74 74)⟩⟩,⟨⟨⟨Z264,Z6837,Z264,Z264⟩,⟨Z1378,Z7520,Z1378,Z1378⟩,Z2690,Z3806⟩,⟨⟨(R u68 Z590 68),(R Z7041 u74 74),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1712,(R Z7726 u64 64),Z1712,Z1712⟩,(R u121 Z2937 121),Z5113⟩,⟨⟨(R Z969 u67 67),(R (R (R Z7162 u40 40) u64 64) u74 74),(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z2078 u103 103),(R (R Z3233 u55 55) u64 64),Z5574⟩,⟨⟨Z1160,Z7399,Z1160,Z1160⟩,(R (R (R Z2453 u79 79) u103 103) u107 107),Z3501,(R Z6346 u64 64)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z6880 u64 64) u110 110),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1423,(R Z7582 u40 40),Z1423,Z1423⟩,(R u117 Z2737 117),Z3861⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z7075 u74 74),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7835 u40 40),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u57 Z3001 57),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨(R u68 Z1008 68),(R Z7196 u40 40),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),Z3293,(R (R Z5645 u32 32) u96 96)⟩,⟨⟨(R u56 Z1186 56),Z7427,(R u56 Z1186 56),(R u56 Z1186 56)⟩,(R Z2502 u110 110),Z3585,(R Z6530 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6630 u40 40),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z7433 u64 64),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u57 (R u53 Z2518 53) 57),Z3594⟩,⟨⟨(R u68 Z367 68),(R Z6890 u74 74),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1442 u96 96),(R Z7612 u40 40),(R Z1442 u96 96),(R Z1442 u96 96)⟩,(R u117 Z2742 117),Z3874⟩,⟨⟨(R u78 Z797 78),(R (R Z7081 u64 64) u74 74),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1828 4),(R (R Z7841 u40 40) u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 (R u43 Z3013 43) 57),(R (R Z5240 u32 32) u96 96)⟩,⟨⟨(R u68 Z1016 68),(R Z7209 u40 40),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u43 Z2210 43),(R (R Z3315 u96 96) u120 120),Z5954⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6746 u74 74),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1288,Z7461,Z1288,Z1288⟩,(R Z2608 u122 122),Z3719⟩,⟨⟨(R u65 Z431 65),Z6951,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 (R u78 Z1532 78) 94),(R Z7667 u40 40),(R u94 (R u78 Z1532 78) 94),(R u94 (R u78 Z1532 78) 94)⟩,(R u53 Z2762 53),(R (R (R (R Z4953 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R Z887 u2 2),(R (R Z7114 u74 74) u110 110),(R Z887 u2 2),(R Z887 u2 2)⟩,(R u53 Z1879 53),Z3087,(R (R Z5344 u32 32) u96 96)⟩,⟨⟨Z1077,(R Z7272 u40 40),Z1077,Z1077⟩,Z2321,Z3382,Z6074⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6791,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1351,(R (R Z7485 u64 64) u110 110),Z1351,Z1351⟩,(R u56 Z2667 56),Z3776⟩,⟨⟨(R u4 Z555 4),(R Z7022 u40 40),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1597,Z7703,Z1597,Z1597⟩,(R u57 Z2914 57),(R (R Z5030 u15 15) u79 79)⟩,⟨⟨(R Z940 u3 3),(R Z7150 u74 74),(R Z940 u3 3),(R Z940 u3 3)⟩,(R Z1971 u110 110),(R u121 (R u117 Z3148 117) 121),(R (R Z5440 u32 32) u96 96)⟩,⟨⟨(R u94 Z1122 94),(R Z7337 u40 40),(R u94 Z1122 94),(R u94 Z1122 94)⟩,(R u43 (R u39 Z2406 39) 43),Z3469,(R Z6164 u74 74)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),(R Z6859 u110 110),(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨Z1390,(R Z7552 u40 40),Z1390,Z1390⟩,(R Z2713 u120 120),Z3829⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z7051 u74 74),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1737 u2 2) u42 42),(R Z7732 u64 64),(R (R Z1737 u2 2) u42 42),(R (R Z1737 u2 2) u42 42)⟩,(R u121 Z2943 121),(R (R Z5122 u32 32) u96 96)⟩,⟨⟨(R u4 Z980 4),(R (R Z7171 u64 64) u74 74),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2083,Z3245,(R (R Z5597 u32 32) u96 96)⟩,⟨⟨Z1167,(R Z7405 u40 40),Z1167,Z1167⟩,(R (R Z2479 u40 40) u64 64),Z3530,(R Z6398 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6688 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1239 57),(R Z7438 u40 40),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 (R u117 Z2551 117) 121),Z3620⟩,⟨⟨(R u68 Z377 68),(R Z6899 u74 74),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1446 u96 96),(R Z7632 u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u117 Z2748 117),Z3878⟩,⟨⟨(R u1 Z814 1),(R Z7093 u74 74),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u68 Z1848 68),(R u121 Z3027 121),(R (R Z5245 u32 32) u96 96)⟩,⟨⟨(R u53 Z1038 53),(R Z7232 u40 40),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2268 u42 42),Z3337,Z5970⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6753,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1311 u30 30),(R Z7468 u40 40),(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2613,Z3730⟩,⟨⟨(R (R (R Z465 u2 2) u14 14) u42 42),Z6971,(R (R (R Z465 u2 2) u14 14) u42 42),(R (R (R Z465 u2 2) u14 14) u42 42)⟩,⟨(R u94 (R u78 Z1543 78) 94),(R Z7673 u40 40),(R u94 (R u78 Z1543 78) 94),(R u94 (R u78 Z1543 78) 94)⟩,(R u117 Z2786 117),(R (R (R (R Z4979 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨Z892,(R Z7119 u74 74),Z892,Z892⟩,(R u117 Z1907 117),Z3097,(R (R Z5349 u32 32) u96 96)⟩,⟨⟨(R Z1098 u30 30),(R (R Z7282 u40 40) u64 64),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2344 u110 110),Z3413,(R Z6102 u74 74)⟩⟩,⟨⟨⟨Z228,Z6816,Z228,Z228⟩,⟨Z1368,Z7501,Z1368,Z1368⟩,(R u56 Z2672 56),Z3784⟩,⟨⟨(R u4 Z563 4),(R (R Z7026 u40 40) u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z7711 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u57 Z2920 57),Z5065⟩,⟨⟨Z956,(R Z7155 u74 74),Z956,Z956⟩,(R Z1976 u110 110),(R (R Z3180 u30 30) u64 64),(R (R Z5513 u32 32) u96 96)⟩,⟨⟨Z1134,(R Z7352 u64 64),Z1134,Z1134⟩,(R u39 Z2415 39),Z3488,(R Z6210 u40 40)⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u103 103),(R Z6868 u64 64),(R (R (R Z332 u67 67) u79 79) u103 103),(R (R (R Z332 u67 67) u79 79) u103 103)⟩,⟨Z1394,Z7564,Z1394,Z1394⟩,(R Z2717 u120 120),Z3835⟩,⟨⟨(R u78 Z635 78),(R (R Z7067 u64 64) u74 74),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u106 Z1752 106),(R Z7806 u40 40),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u57 Z2948 57),Z5130⟩,⟨⟨(R u4 Z987 4),Z7188,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u121 (R u106 Z2119 106) 121),Z3257,(R (R Z5630 u32 32) u96 96)⟩,⟨⟨Z1176,Z7415,Z1176,Z1176⟩,Z2488,Z3546,(R Z6448 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z6731 u74 74),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u121 Z1268 121),(R Z7443 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2581,Z3641⟩,⟨⟨Z387,(R Z6916 u64 64),Z387,Z387⟩,⟨(R Z1472 u30 30),Z7641,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2753,Z3883⟩,⟨⟨(R u65 Z845 65),(R Z7105 u74 74),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u68 Z1857 68),(R u121 Z3040 121),Z5290⟩,⟨⟨(R u117 Z1059 117),(R Z7237 u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u106 Z2282 106),Z3355,Z5986⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6773 u40 40),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u94 Z1319 94),(R Z7474 u40 40),(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2646,Z3738⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z6986 u40 40),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1553,(R (R Z7677 u40 40) u64 64),Z1553,Z1553⟩,(R Z2805 u120 120),(R (R (R (R Z4986 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨Z908,(R (R Z7124 u74 74) u110 110),Z908,Z908⟩,Z1942,(R Z3101 u122 122),Z5403⟩,⟨⟨(R u94 Z1107 94),(R Z7292 u64 64),(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2350,Z3420,(R Z6114 u74 74)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z6831,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1374,Z7510,Z1374,Z1374⟩,(R u56 Z2679 56),Z3794⟩,⟨⟨(R u68 Z580 68),(R Z7036 u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1692 65),(R Z7720 u40 40),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2927 57),Z5094⟩,⟨⟨(R Z966 u67 67),(R (R (R Z7159 u40 40) u74 74) u110 110),(R Z966 u67 67),(R Z966 u67 67)⟩,Z2067,(R u94 Z3199 94),(R (R Z5518 u32 32) u96 96)⟩,⟨⟨(R Z1151 u55 55),(R (R Z7387 u40 40) u64 64),(R Z1151 u55 55),(R Z1151 u55 55)⟩,(R (R (R Z2449 u79 79) u103 103) u107 107),Z3495,Z6314⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z6873 u40 40) u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1419 u32 32),(R Z7572 u40 40),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u53 Z2732 53),Z3858⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z7071 u74 74),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u43 (R u39 Z1782 39) 43),(R Z7821 u40 40),(R u43 (R u39 Z1782 39) 43),(R u43 (R u39 Z1782 39) 43)⟩,(R u57 Z2955 57),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨(R u68 Z1002 68),Z7193,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3261,(R (R Z5640 u32 32) u96 96)⟩,⟨⟨Z1180,Z7423,Z1180,Z1180⟩,Z2498,Z3581,(R Z6512 u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R Z6737 u74 74),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1276 121),Z7456,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2599,Z3677⟩,⟨⟨(R u65 Z424 65),Z6937,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1479 94),Z7660,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u56 (R u53 Z2757 53) 56),(R (R (R (R Z4908 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨Z859,(R Z7110 u74 74),Z859,Z859⟩,(R u68 Z1863 68),(R Z3074 u64 64),Z5321⟩,⟨⟨(R u117 Z1067 117),Z7246,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2304,Z3373,(R Z6028 u64 64)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6785,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1344,(R (R Z7478 u40 40) u64 64),Z1344,Z1344⟩,Z2661,Z3758⟩,⟨⟨Z546,(R Z7010 u40 40),Z546,Z546⟩,⟨Z1571,(R (R Z7684 u64 64) u110 110),Z1571,Z1571⟩,(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),(R (R Z4996 u15 15) u79 79)⟩,⟨⟨(R Z915 u66 66),(R (R Z7139 u40 40) u74 74),(R Z915 u66 66),(R Z915 u66 66)⟩,Z1957,(R u57 (R u53 Z3122 53) 57),(R (R Z5418 u32 32) u96 96)⟩,⟨⟨(R u94 Z1116 94),Z7318,(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R (R Z2370 u14 14) u42 42),Z3427,(R Z6142 u74 74)⟩⟩,⟨⟨⟨(R u78 Z268 78),(R Z6838 u64 64),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1386,Z7537,Z1386,Z1386⟩,Z2694,Z3823⟩,⟨⟨(R u68 Z592 68),(R Z7042 u74 74),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1715,(R Z7728 u110 110),Z1715,Z1715⟩,(R u121 Z2938 121),(R (R Z5115 u32 32) u96 96)⟩,⟨⟨Z970,(R Z7165 u74 74),Z970,Z970⟩,(R (R Z2079 u103 103) u120 120),(R (R Z3235 u55 55) u64 64),Z5586⟩,⟨⟨Z1161,Z7400,Z1161,Z1161⟩,Z2454,Z3503,(R Z6348 u64 64)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R Z6882 u64 64),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1424,Z7586,Z1424,Z1424⟩,(R u117 Z2738 117),Z3862⟩,⟨⟨Z758,(R (R Z7076 u40 40) u74 74),Z758,Z758⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R Z7836 u40 40) u64 64),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u57 (R u43 Z3002 43) 57),Z5229⟩,⟨⟨(R u68 Z1010 68),Z7197,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),Z3296,(R (R Z5650 u32 32) u96 96)⟩,⟨⟨(R u56 Z1192 56),(R Z7428 u40 40),(R u56 Z1192 56),(R u56 Z1192 56)⟩,(R Z2503 u110 110),Z3586,(R Z6532 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21473 ok21473)
