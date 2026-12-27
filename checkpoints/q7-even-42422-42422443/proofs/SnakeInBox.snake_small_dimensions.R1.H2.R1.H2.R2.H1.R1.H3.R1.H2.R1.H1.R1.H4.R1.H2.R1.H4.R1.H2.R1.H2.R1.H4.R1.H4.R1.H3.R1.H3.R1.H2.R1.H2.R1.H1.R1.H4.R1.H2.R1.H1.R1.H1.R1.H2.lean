import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s30942 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 139650057355316) (lf 11208532131) (lf 11208532131)) (node (lf 14698504331) (lf 1022413881831981068) (lf 14698504331) (lf 14698504331)) (node (lf 17248952529) (lf 8191210140623480274976) (lf 17248952529) (lf 17248952529))) (node (node (lf 1384601) (lf 837769595174993974) (lf 1384601) (lf 1384601)) (node (lf 16040583345) (lf 8043744286519220420662) (lf 16040583345) (lf 16040583345)) (node (lf 135804653068439) (lf 140752723378208) (lf 135804653068439) (lf 135804653068439)) (node (lf 17248985305) (lf 140750240579646) (lf 17248985305) (lf 17248985305))) (node (node (lf 46732801155093) (lf 126452763508820) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 15301640268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585320401457250336) (lf 140752723673156) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211529)) (node (node (lf 10805797013) (lf 139646433067052) (lf 10805797013) (lf 10805797013)) (node (lf 4228325425) (lf 1080981565829988436) (lf 4228325425) (lf 4228325425)) (node (lf 892971) (lf 1153003977911222292) (lf 892971) (lf 892971)) (lf 3522875))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 1026919682161262724) (lf 8855419039062914973748) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12396716465226405969936) (lf 140752723230734) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056437) (lf 1153018272636338212) (lf 2056437) (lf 2056437))) (node (node (lf 7453250302387237781643) (lf 102263507550266) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 9372026953419035902006) (lf 16174686353) (lf 16174686353)) (node (lf 12691792317210304249880) (lf 1022425978204897318) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2089211) (lf 999920076306759742) (lf 2089211) (lf 2089211))) (node (node (lf 118209782161559) (lf 1026943869403299936) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 1144034160575987788) (lf 1515577) (lf 1515577)) (node (lf 123709622460577) (lf 140754334449752) (lf 123709622460577) (lf 123709622460577)) (lf 3178773)) (node (node (lf 12684796045) (lf 139646433132588) (lf 12684796045) (lf 12684796045)) (node (lf 14161633475) (lf 8265123247394833252438) (lf 14161633475) (lf 14161633475)) (node (lf 1958091) (lf 140750106034196) (lf 1958091) (lf 1958091)) (lf 3260743))) (node (node (node (lf 1351813) (lf 100064618266629) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 837769591349788726) (lf 3288670245) (lf 3288670245)) (node (lf 14430134467) (lf 1022413882503069718) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 1153025969352065062) (lf 8389566549) (lf 8389566549))) (node (node (lf 5435957263) (lf 123154362794060) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 138550948364346) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 140749300523056) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 140752254074968) (lf 2089087) (lf 2089087))) (node (node (lf 5973155865) (lf 1144052852273938437) (lf 5973155865) (lf 5973155865)) (node (lf 34638576115755) (lf 16107044948) (lf 34638576115755) (lf 34638576115755)) (node (lf 13134604257418382426180) (lf 999902480765272076) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178785)) (node (node (lf 12819112079) (lf 1144040757645852716) (lf 12819112079) (lf 12819112079)) (node (lf 1630279) (lf 8412724223781565628506) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 1153035863883120662) (lf 8389500973) (lf 8389500973)) (lf 3424599))) (node (node (node (lf 598033) (lf 138547391594540) (lf 598033) (lf 598033)) (node (lf 3959775243) (lf 12214501430) (lf 3959775243) (lf 3959775243)) (node (lf 48934106488855) (lf 1022431474957811738) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 990906279042613296) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 15033491552) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 8855419042361449857082) (lf 134702591025301) (lf 134702591025301)) (node (lf 69825364451415) (lf 114361826566224) (lf 69825364451415) (lf 69825364451415)) (lf 141304358904033)) (node (node (lf 1270064574753816586) (lf 102259682132012) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 138551150198964) (lf 125359358771296) (lf 138551150198964) (lf 138551150198964)) (node (lf 9076870067985174806694) (lf 1153018271159943182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457325)) (node (node (lf 999903581619568782) (lf 9371783757939645825076) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 5973286981) (lf 9371972933313251541088) (lf 5973286981) (lf 5973286981)) (node (lf 1974385) (lf 1153011675298037792) (lf 1974385) (lf 1974385)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 1080962874132299828) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 1022424876948422668) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107209818288) (lf 1153035864554209312) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1006739467) (lf 12214902838) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731369638) (lf 9371909859828724056118) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9076798002144061571222) (lf 1022418281489170468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443449529) (lf 120960239239248) (lf 16443449529) (lf 16443449529))) (node (node (lf 10182981059645284720644) (lf 139647037456468) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015777091735) (lf 17046683724) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025212065) (lf 124809335324742) (lf 123710025212065) (lf 123710025212065)) (lf 3326217)) (node (node (lf 10403094669) (lf 15033172012) (lf 10403094669) (lf 10403094669)) (node (lf 175926021652528) (lf 1144034160575987796) (lf 175926021652528) (lf 175926021652528)) (node (lf 909355) (lf 1153009475469443092) (lf 909355) (lf 909355)) (lf 3473729))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 10846928731713944436742) (lf 8486511179185817124916) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 131956429430984) (lf 1022413882368851988) (lf 131956429430984) (lf 131956429430984)) (node (lf 2056439) (lf 140750106165284) (lf 2056439) (lf 2056439))) (node (node (lf 9887652990688889487364) (lf 1080966174076698682) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 981886979388571706) (lf 3959857203) (lf 3959857203)) (node (lf 15101272265) (lf 140754334040102) (lf 15101272265) (lf 15101272265)) (node (lf 1711436586065756268) (lf 999920076709412932) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14429905047) (lf 1144037459715145824) (lf 14429905047) (lf 14429905047)) (node (lf 3825655833) (lf 1035953265466703948) (lf 3825655833) (lf 3825655833)) (node (lf 9445746397716005126304) (lf 140754334498910) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293461)) (node (node (lf 846764701211852940) (lf 1144031961552699436) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 55531042021443) (lf 9371927891819419615318) (lf 55531042021443) (lf 55531042021443)) (node (lf 2056363) (lf 1153035863748902932) (lf 2056363) (lf 2056363)) (lf 3457357))) (node (node (node (lf 188423) (lf 102263507337260) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 8043618185729653817398) (lf 11879653543) (lf 11879653543)) (node (lf 981902380672499858) (lf 1022431474689376278) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852433461) (lf 7674674293757002055728) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288604689) (lf 138547391594572) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 1008908577555513402) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675162) (lf 1022421581366280248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093884496544365527102)) (node (node (lf 14563877015) (lf 98961147199532) (lf 14563877015) (lf 14563877015)) (node (lf 11585104751532957843482) (lf 123159664394326) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906676901) (lf 990906276626694156) (lf 15906676901) (lf 15906676901)) (lf 3326241)) (node (node (lf 12819062935) (lf 7896026217641687826484) (lf 12819062935) (lf 12819062935)) (node (lf 127008023060679) (lf 8486529214475047567450) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484325) (lf 140752253534230) (lf 16980484325) (lf 16980484325)) (lf 3227993))) (node (node (node (lf 79791760605869320014184452) (lf 819754097153851444) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 125356540198966) (lf 12550758563) (lf 12550758563)) (node (lf 103367511432038939215151174) (lf 1022407286104293408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023639) (lf 140752253747248) (lf 2023639) (lf 2023639))) (node (node (lf 1812111379) (lf 15436128358) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 8855446063959214129210) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17114603743) (lf 14765490275) (lf 17114603743) (lf 17114603743)) (lf 1157564759124345056)) (node (node (lf 1269899) (lf 981886979388424236) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 139653010145376) (lf 8523341879) (lf 8523341879)) (node (lf 1974503) (lf 990896381156114446) (lf 1974503) (lf 1974503)) (lf 3473717)) (node (node (lf 6509830169) (lf 1008905279020564532) (lf 6509830169) (lf 6509830169)) (node (lf 14564270279) (lf 9298240000213807661152) (lf 14564270279) (lf 14564270279)) (node (lf 1657386792661942320) (lf 7674638256163890004000) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 8265105214304626065460) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531386380) (lf 140752723214348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958515) (lf 140752253616160) (lf 958515) (lf 958515))) (node (node (lf 2885804043) (lf 1026920779524898870) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176328683662) (lf 9298140897932261146678) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1777753) (lf 1022424878559035428) (lf 1777753) (lf 1777753)) (node (lf 1777849) (lf 17181671612) (lf 1777849) (lf 1777849))) (node (node (lf 810731505810817156) (lf 1144031962157006934) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642742935) (lf 126450682986572) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025113761) (lf 1022435876628267088) (lf 123710025113761) (lf 123710025113761)) (lf 3260685)) (node (node (lf 14832328845) (lf 16912449580) (lf 14832328845) (lf 14832328845)) (node (lf 1597507) (lf 1144037459110920276) (lf 1597507) (lf 1597507)) (node (lf 109412288176133264657432618) (lf 1153011674492731412) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 8855464075059188760628) (lf 12282290339) (lf 12282290339)) (node (lf 1080987069898621072) (lf 1022424877485293588) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056419) (lf 1153029267752779812) (lf 2056419) (lf 2056419))) (node (node (lf 1215980696489771014) (lf 1144016568860000314) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3959840803) (lf 1144016568389828666) (lf 3959840803) (lf 3959840803)) (node (lf 12765696389844703002698) (lf 1022421580829409328) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1711436586065756268) (lf 140752253927494) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214797335) (lf 1144039658604183652) (lf 2214797335) (lf 2214797335)) (node (lf 101717107974297) (lf 1144040757645852748) (lf 101717107974297) (lf 101717107974297)) (node (lf 843875) (lf 7674512144379207122956) (lf 843875) (lf 843875)) (lf 3227927)) (node (node (lf 990895282853150860) (lf 1135026961187029036) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 97926090784102505085681668) (lf 9371954913417183887446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584194661) (lf 6789122477532624715798) (lf 7584194661) (lf 7584194661)) (lf 3244369))) (node (node (node (lf 1237127) (lf 8926167084) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 9371783759039157452854) (lf 12416524453) (lf 12416524453)) (node (lf 12544308436063486623812) (lf 140752723296278) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549861) (lf 882808892869345328) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805715087) (lf 1089620) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447603) (lf 1144016568389894202) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101305051) (lf 124809335210040) (lf 15101305051) (lf 15101305051)) (lf 9445881521099734106334)) (node (node (lf 12416458905) (lf 1135006070465789996) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 138552827412566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 1153043559793541132) (lf 1892455) (lf 1892455)) (lf 3227941)) (node (node (lf 14966841499) (lf 9371765743541136310324) (lf 14966841499) (lf 14966841499)) (node (lf 8486466154191170060422) (lf 9298194960918998990938) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523751535) (lf 1153022670011826202) (lf 8523751535) (lf 8523751535)) (lf 3359067))) (node (node (node (lf 1646727) (lf 98961684070407) (lf 1646727) (lf 1646727)) (node (lf 11068532859376786292772) (lf 139650191573046) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122610110881991) (lf 124807187529760) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783927) (lf 7674701319752812838968) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 16912523388) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9298185936127558189114) (lf 1499191) (lf 1499191)) (node (lf 1144037465621479638) (lf 17181409379) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3260675)) (node (node (lf 12550627467) (lf 1144016568389681196) (lf 12550627467) (lf 12550627467)) (node (lf 140200551866551) (lf 139653278580836) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876169) (lf 1153035863346249742) (lf 1876169) (lf 1876169)) (lf 3211577)) (node (node (lf 1843361) (lf 1144013269854945332) (lf 1843361) (lf 1843361)) (node (lf 1646789) (lf 9371981942711529554020) (lf 1646789) (lf 1646789)) (node (lf 141303419363537) (lf 7674674284960909033504) (lf 141303419363537) (lf 141303419363537)) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 9371909858729212428340) (lf 125906229436579) (lf 125906229436579)) (node (lf 62128917192781) (lf 124807187382286) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 7231916400593078714404) (lf 811091) (lf 811091))) (node (node (lf 13624254603) (lf 1135007170716205110) (lf 13624254603) (lf 13624254603)) (node (lf 3288702993) (lf 9371954895824997842998) (lf 3288702993) (lf 3288702993)) (node (lf 53332287332425) (lf 140752723410980) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040507) (lf 990900782423916606) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546404981246148614) (lf 1135026961925505114) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 1008926169741606988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345474257) (lf 140754334384208) (lf 141302345474257) (lf 141302345474257)) (lf 3244303)) (node (node (lf 14832378005) (lf 123151745450028) (lf 14832378005) (lf 14832378005)) (node (lf 13624713411) (lf 1144040757645852756) (lf 13624713411) (lf 13624713411)) (node (lf 1941707) (lf 1153018271562596372) (lf 1941707) (lf 1941707)) (lf 3293509))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 9371981916323250487348) (lf 1384489) (lf 1384489)) (node (lf 6107603027) (lf 140752723279892) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 140752253648932) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 1105996) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 123157785346106) (lf 12148170899) (lf 12148170899)) (node (lf 122610379350227) (lf 1022435874480783408) (lf 122610379350227) (lf 122610379350227)) (node (lf 9445872513900345131228) (lf 999920077514719312) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3825410069) (lf 1144040758115811430) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 14630469716) (lf 12416622761) (lf 12416622761)) (node (lf 1892579) (lf 1153009474932572172) (lf 1892579) (lf 1892579)) (lf 3162395)) (node (node (lf 14966595739) (lf 1135030259721961516) (lf 14966595739) (lf 14966595739)) (node (lf 1026930679425286276) (lf 9371972927815693402198) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389501029) (lf 990893083158052886) (lf 8389501029) (lf 8389501029)) (lf 3424597))) (node (node (node (lf 598023) (lf 125353251864620) (lf 598023) (lf 598023)) (node (lf 1515689) (lf 981884780365316150) (lf 1515689) (lf 1515689)) (node (lf 48934106587159) (lf 1022418280818081818) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800679) (lf 8191210149419573297200) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456909) (lf 14630821978) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 9298122885732774887482) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 124807321976894) (lf 1826911) (lf 1826911)) (lf 17249067261)) (node (node (lf 1269787) (lf 12214255660) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 126458467762266) (lf 12685107381) (lf 12685107381)) (node (lf 16040911047) (lf 1153009475066789902) (lf 16040911047) (lf 16040911047)) (lf 3227943)) (node (node (lf 14966841487) (lf 8264979113515059462196) (lf 14966841487) (lf 14966841487)) (node (lf 4899528773) (lf 9372081016405773746266) (lf 4899528773) (lf 4899528773)) (node (lf 1974511) (lf 1153035864151556122) (lf 1974511) (lf 1974511)) (lf 3490139))) (node (node (node (lf 1646725) (lf 1080962875541815348) (lf 1646725) (lf 1646725)) (node (lf 11879669903) (lf 1035927976699134006) (lf 11879669903) (lf 11879669903)) (node (lf 135804250415255) (lf 1022431475360464928) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105591) (lf 1153035866164822072) (lf 2105591) (lf 2105591))) (node (node (lf 14161207443) (lf 117656804573268) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 688204) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332689952801) (lf 1022431477373730878) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 14698111123) (lf 123151745384492) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 138554572243056) (lf 1564855) (lf 1564855)) (node (lf 1080990369708572840) (lf 140752253468686) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3391803)) (node (node (lf 15100813457) (lf 123157382692916) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 16845865059) (lf 1663051) (lf 1663051)) (node (lf 16175177937) (lf 120958896832544) (lf 16175177937) (lf 16175177937)) (lf 3359083))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (node (lf 11476967587) (lf 963869282075836468) (lf 11476967587) (lf 11476967587)) (node (lf 119860392116362) (lf 1022418279878557708) (lf 119860392116362) (lf 119860392116362)) (node (lf 17248952497) (lf 1153025968949411872) (lf 17248952497) (lf 17248952497))) (node (node (lf 1646745) (lf 837769595309211702) (lf 1646745) (lf 1646745)) (node (lf 16040468623) (lf 8486466144289054965814) (lf 16040468623) (lf 16040468623)) (node (lf 135804116066455) (lf 140754333990944) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985273) (lf 140750643232836) (lf 17248985273) (lf 17248985273))) (node (node (lf 10182836929063844724740) (lf 131950321729620) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957927) (lf 15435874380) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025212121) (lf 140754334285892) (lf 123710025212121) (lf 123710025212121)) (lf 3227913)) (node (node (lf 10805797005) (lf 688172) (lf 10805797005) (lf 10805797005)) (node (lf 4228325409) (lf 1144031961552699476) (lf 4228325409) (lf 4228325409)) (node (lf 909411) (lf 6789122476433113088020) (lf 909411) (lf 909411)) (lf 3350935))) (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 1026919682362613892) (lf 9298140896832749518900) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12396716473473078722576) (lf 140754333843470) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2007267) (lf 7231952429390097743908) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 981886982408585274) (lf 1155085) (lf 1155085)) (node (lf 131953274978448) (lf 9372080996614564446262) (lf 131953274978448) (lf 131953274978448)) (node (lf 15101272279) (lf 1022431475763118118) (lf 15101272279) (lf 15101272279)) (node (lf 2056411) (lf 140752253861950) (lf 2056411) (lf 2056411))) (node (node (lf 12282159251) (lf 1135030260460388448) (lf 12282159251) (lf 12282159251)) (node (lf 3825655861) (lf 1026943867054456908) (lf 3825655861) (lf 3825655861)) (node (lf 141302345375905) (lf 17181728988) (lf 141302345375905) (lf 141302345375905)) (lf 3195157)) (node (node (lf 14832279693) (lf 981902372551442476) (lf 14832279693) (lf 14832279693)) (node (lf 8338874188302428700867) (lf 8486484176279750525014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958059) (lf 990896381558767636) (lf 1958059) (lf 1958059)) (lf 3342663))) (node (node (node (lf 1613957) (lf 8926167047) (lf 1613957) (lf 1613957)) (node (lf 3825541157) (lf 102266795671606) (lf 3825541157) (lf 3825541157)) (node (lf 14430134419) (lf 103364160151574) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 999920074696146982) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214731789) (lf 125353251864652) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 140754334122032) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902529118) (lf 1153043564893814872) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268893333) (lf 1144052852743716988) (lf 10268893333) (lf 10268893333)) (node (lf 34638576050203) (lf 16912449620) (lf 34638576050203) (lf 34638576050203)) (node (lf 13134604257418382426148) (lf 140750105968652) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3211553)) (node (node (lf 14966595727) (lf 1144046255204073516) (lf 14966595727) (lf 14966595727)) (node (lf 12027664485213765386246) (lf 8855446081551400173658) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315497005) (lf 8191327228716233981974) (lf 7315497005) (lf 7315497005)) (lf 3490135))) (node (node (node (lf 335897) (lf 138546786959367) (lf 335897) (lf 335897)) (node (lf 1400995) (lf 117659958689846) (lf 1400995) (lf 1400995)) (node (lf 52232641470487) (lf 1022435873004388378) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986667575) (lf 1153035865627951152) (lf 7986667575) (lf 7986667575))) (node (node (lf 7674638256168252850316) (lf 15301910628) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996881045) (lf 9298140900131284402234) (lf 103915996881045) (lf 103915996881045)) (node (lf 1576329145255452758) (lf 124808529936464) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 17249050865)) (node (node (lf 1270064576834265106) (lf 12482723884) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1564735) (lf 126458870415456) (lf 1564735) (lf 1564735)) (node (lf 16175128805) (lf 1153022669206519822) (lf 16175128805) (lf 16175128805)) (lf 3522861)) (node (node (lf 999903581619536014) (lf 12080218164) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 5973352521) (lf 8855473106447699329120) (lf 5973352521) (lf 5973352521)) (node (lf 1657386792662171728) (lf 7305658338692754096160) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3408225)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 1135006070466052148) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928820162629) (lf 1022431474018287628) (lf 59928820162629) (lf 59928820162629)) (node (lf 974965) (lf 990910676015448096) (lf 974965) (lf 974965))) (node (node (lf 1812045835) (lf 12214919222) (lf 1812045835) (lf 1812045835)) (node (lf 1071953479747289230) (lf 8265123229802647207990) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 9076770979996205891734) (lf 103365099675684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105561) (lf 140751448539216) (lf 2105561) (lf 2105561))) (node (node (lf 99516071190675) (lf 1026938371845161046) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107859607) (lf 119852807913548) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025179345) (lf 1022439174492110918) (lf 123710025179345) (lf 123710025179345)) (lf 3178765)) (node (node (lf 12684845205) (lf 15301640236) (lf 12684845205) (lf 12684845205)) (node (lf 175926021652512) (lf 1035951066443415636) (lf 175926021652512) (lf 175926021652512)) (node (lf 811083) (lf 6493992585651732906004) (lf 811083) (lf 811083)) (lf 3522881))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 10847144904496058220550) (lf 8855446060660679245876) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 123159329702032) (lf 1022418280415428628) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023651) (lf 990896382632509476) (lf 2023651) (lf 2023651))) (node (node (lf 9887797105876965343236) (lf 1080966174210916410) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3557187619) (lf 1008908577555447866) (lf 3557187619) (lf 3557187619)) (node (lf 15101272217) (lf 1022418282294476848) (lf 15101272217) (lf 15101272217)) (node (lf 1711436586065756268) (lf 140752253911108) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7896026202252887867526) (lf 1035953267547095140) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639465) (lf 1080989262411497548) (lf 3825639465) (lf 3825639465)) (node (lf 9445746397715736690848) (lf 1152999579327774732) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3326229)) (node (node (lf 990879889287708812) (lf 1008926169741606956) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 46734412161093) (lf 8412724221582542372950) (lf 46734412161093) (lf 46734412161093)) (node (lf 1663147) (lf 1153040261795479572) (lf 1663147) (lf 1663147)) (lf 3490125))) (node (node (node (lf 319495) (lf 8926101548) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 8264979114614571089974) (lf 12416524455) (lf 12416524455)) (node (lf 48933972369477) (lf 1022435872735952918) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072821) (lf 8191183127821809025072) (lf 2072821) (lf 2072821))) (node (node (lf 5436088337) (lf 138547525812300) (lf 5436088337) (lf 5436088337)) (node (lf 11363716797751741530148) (lf 1026922976333430842) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224371956933029609626) (lf 1022424879901212728) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 115457101795695841518534718)) (node (node (lf 10805780629) (lf 12080021548) (lf 10805780629) (lf 10805780629)) (node (lf 11585104749883086422042) (lf 125358687682646) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16443547813) (lf 1153035863212032012) (lf 16443547813) (lf 16443547813)) (lf 3506467)) (node (node (lf 14966546583) (lf 8264961099116549947444) (lf 14966546583) (lf 14966546583)) (node (lf 127008023044291) (lf 8855464095949909688410) (lf 127008023044291) (lf 127008023044291)) (node (lf 138554573168868) (lf 1153009475872096282) (lf 138554573168868) (lf 138554573168868)) (lf 3277145))) (node (node (node (lf 1187975) (lf 837768495663366196) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 126456051843126) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215151126) (lf 1022413883174158368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023607) (lf 1153043562209460272) (lf 2023607) (lf 2023607))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 9298167921729048674362) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070935) (lf 15235514556) (lf 14967070935) (lf 14967070935)) (lf 3162371)) (node (node (lf 1532059) (lf 1008908577555300396) (lf 1532059) (lf 1532059)) (node (lf 69823216705591) (lf 126459138850916) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892553) (lf 1153025967741452302) (lf 1892553) (lf 1892553)) (lf 3522869)) (node (node (lf 1297089471455625232) (lf 1026919677798481972) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1646791) (lf 9372026976508780085344) (lf 1646791) (lf 1646791)) (node (lf 1657386792527724592) (lf 8191147090228696973344) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 3375461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 8412679166894570913844) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124496039062568972) (lf 140754333827084) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974947) (lf 1153043561135718432) (lf 974947) (lf 974947))) (node (node (lf 9597722763) (lf 1035927978779656246) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 9371927874227233570870) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 1022431475628900388) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153056760913395896) (lf 140752388063326) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1237015) (lf 1026940570734198874) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 131948912214092) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890961617) (lf 124809335406672) (lf 123709890961617) (lf 123709890961617)) (lf 3326221)) (node (node (lf 14832607387) (lf 17046683692) (lf 14832607387) (lf 14832607387)) (node (lf 4765294659) (lf 1035953265466703956) (lf 4765294659) (lf 4765294659)) (node (lf 1958125) (lf 6789194534027151147028) (lf 1958125) (lf 1958125)) (lf 3195205))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 9298185932829023305780) (lf 15503515811) (lf 15503515811)) (node (lf 1080987069898621072) (lf 1022431474555158548) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056403) (lf 1153030367264423972) (lf 2056403) (lf 2056403))) (node (node (lf 148435143614470) (lf 1144016568389681159) (lf 148435143614470) (lf 148435143614470)) (node (lf 12282405043) (lf 12482936890) (lf 12282405043) (lf 12282405043)) (node (lf 12765696389844703002650) (lf 1022424879364341808) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 208915598835820) (lf 990910679236673616) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 3825410071) (lf 1144039658738401380) (lf 3825410071) (lf 3825410071)) (node (lf 12416639157) (lf 1144046255204073548) (lf 12416639157) (lf 12416639157)) (node (lf 811075) (lf 1153003977374351372) (lf 811075) (lf 811075)) (lf 3277079)) (node (node (lf 10805797015) (lf 1144034160575987756) (lf 10805797015) (lf 10805797015)) (node (lf 97926681079912863791333380) (lf 8486529212276024311894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389533805) (lf 1153009475603660822) (lf 8389533805) (lf 8389533805)) (lf 3260753))) (node (node (node (lf 1368199) (lf 117656804573228) (lf 1368199) (lf 1368199)) (node (lf 1384613) (lf 12214435894) (lf 1384613) (lf 1384613)) (node (lf 12544308436063486623764) (lf 140754333909014) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549813) (lf 999902483181191216) (lf 16980549813) (lf 16980549813))) (node (node (lf 11879456911) (lf 1106004) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 8265105217603160948794) (lf 101716973740197) (lf 101716973740197)) (node (lf 16980353243) (lf 140752723574840) (lf 16980353243) (lf 16980353243)) (lf 9445881521099734106302)) (node (node (lf 14563942553) (lf 1144013269854748716) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 139652339056726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13208400242012121219142) (lf 1153002877996924942) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309861)) (node (node (lf 12819030159) (lf 837768492375031860) (lf 12819030159) (lf 12819030159)) (node (lf 1035945575462789254) (lf 9371981937213971415130) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8523735143) (lf 140750106083354) (lf 8523735143) (lf 8523735143)) (lf 3391835))) (node (node (node (lf 1187973) (lf 1008905281637974068) (lf 1187973) (lf 1187973)) (node (lf 11068532859376786292748) (lf 963870381587464246) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 135804653084887) (lf 1022421579755667488) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 8191210153817619808312) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 16912539772) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 9371972912422530613306) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843297) (lf 17181728956) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 14698111115) (lf 622636) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 131956831289446) (lf 1564859) (lf 1564859)) (node (lf 1876137) (lf 8191327224318187470862) (lf 1876137) (lf 1876137)) (lf 3227961)) (node (node (lf 15100813465) (lf 12080283700) (lf 15100813465) (lf 15100813465)) (node (lf 14564335817) (lf 9372026978707803340900) (lf 14564335817) (lf 14564335817)) (node (lf 141303419363505) (lf 8191183119025716002848) (lf 141303419363505) (lf 141303419363505)) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 810740302977712260) (lf 8265123228703135580212) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 53331750395921) (lf 1022424877082640398) (lf 53331750395921) (lf 53331750395921)) (node (lf 811059) (lf 7674638258362913259556) (lf 811059) (lf 811059))) (node (node (lf 10403045515) (lf 1144014369836744758) (lf 10403045515) (lf 10403045515)) (node (lf 7583703085) (lf 9371972910223507357750) (lf 7583703085) (lf 7583703085)) (node (lf 103971162662587912732344344) (lf 140754334023716) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007707) (lf 1153030369009254462) (lf 1007707) (lf 1007707))) (node (node (lf 10268893331) (lf 1144034161046044762) (lf 10268893331) (lf 10268893331)) (node (lf 9076626847213796245654) (lf 1026940568519524428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709890896033) (lf 124809335472216) (lf 123709890896033) (lf 123709890896033)) (lf 3260687)) (node (node (lf 12684894349) (lf 126450682986540) (lf 12684894349) (lf 12684894349)) (node (lf 14161584323) (lf 1135039055815114836) (lf 14161584323) (lf 14161584323)) (node (lf 1941675) (lf 7010591491709087449108) (lf 1941675) (lf 1941675)) (lf 3342661))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 2751782949) (lf 9298239976024551850036) (lf 2751782949) (lf 2751782949)) (node (lf 6107619411) (lf 140754333892628) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 1153043561404153892) (lf 1728691) (lf 1728691))) (node (node (lf 1140973581) (lf 8926167116) (lf 1140973581) (lf 1140973581)) (node (lf 12550856883) (lf 125356808634426) (lf 12550856883) (lf 12550856883)) (node (lf 122610379350219) (lf 124809335144496) (lf 122610379350219) (lf 122610379350219)) (node (lf 9445872513900345131196) (lf 140752254009424) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5972893717) (lf 1135039056419192944) (lf 5972893717) (lf 5972893717)) (node (lf 12416622745) (lf 15033172052) (lf 12416622745) (lf 12416622745)) (node (lf 1859779) (lf 7674638245168773726220) (lf 1859779) (lf 1859779)) (lf 3195163)) (node (node (lf 10805764239) (lf 1144037459110920236) (lf 10805764239) (lf 10805764239)) (node (lf 1026930679425286276) (lf 9298194958719975735382) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693645) (lf 140750106050582) (lf 7315693645) (lf 7315693645)) (lf 3473749))) (node (node (node (lf 204805) (lf 126452763508780) (lf 204805) (lf 204805)) (node (lf 1400875) (lf 1008906378532192310) (lf 1400875) (lf 1400875)) (node (lf 52232775721031) (lf 103364428587034) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 1153025970023153712) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940557) (lf 14630838362) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 9371909862027747311674) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690034775) (lf 107764756799556) (lf 53332690034775) (lf 53332690034775)) (lf 141304359002353)) (node (node (lf 50031738707987) (lf 100061195714604) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100906021045) (lf 131956025983066) (lf 139100906021045) (lf 139100906021045)) (node (lf 16577781927) (lf 1153011674090078222) (lf 16577781927) (lf 16577781927)) (lf 3309863)) (node (node (lf 855771900466610318) (lf 8412553066105004310580) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5436416071) (lf 8486529217773582450784) (lf 5436416071) (lf 5436416071)) (node (lf 17114718439) (lf 8191327230915257237530) (lf 17114718439) (lf 17114718439)) (lf 3539291))) (node (node (node (lf 1253521) (lf 1135006071070359604) (lf 1253521) (lf 1253521)) (node (lf 12819243175) (lf 1080963973643927606) (lf 12819243175) (lf 12819243175)) (node (lf 122609976631447) (lf 1022435873407041568) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023641) (lf 990910677626060856) (lf 2023641) (lf 2023641))) (node (node (lf 7748434236364146507923) (lf 119855693643860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 14362001484) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287299617) (lf 140750239850558) (lf 53332287299617) (lf 53332287299617)) (lf 3547567)) (node (node (lf 12550627467) (lf 126450682921004) (lf 12550627467) (lf 12550627467)) (node (lf 17114325175) (lf 139654083887216) (lf 17114325175) (lf 17114325175)) (node (lf 909421) (lf 1153043559927758862) (lf 909421) (lf 909421)) (lf 3440955)) (node (node (lf 1335331) (lf 125356405981236) (lf 1335331) (lf 1335331)) (node (lf 6107537483) (lf 1022405085738827788) (lf 6107537483) (lf 6107537483)) (node (lf 16175177905) (lf 140750106132512) (lf 16175177905) (lf 16175177905)) (lf 3391851))))) (node (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 1008905279020630068) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 103363489062924) (lf 44535388921925) (lf 44535388921925)) (node (lf 16174948529) (lf 1153029267484344352) (lf 16174948529) (lf 16174948529))) (node (node (lf 1646761) (lf 100064484229174) (lf 1646761) (lf 1646761)) (node (lf 12819161231) (lf 8855401025763917086774) (lf 12819161231) (lf 12819161231)) (node (lf 9076798002144061571270) (lf 1022408385884373028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007257) (lf 140750777450566) (lf 2007257) (lf 2007257))) (node (node (lf 10182981044251920580612) (lf 138547525812308) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 16107044940) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025212113) (lf 1022431477910601798) (lf 123710025212113) (lf 123710025212113)) (lf 3260681)) (node (node (lf 12684894363) (lf 14362001452) (lf 12684894363) (lf 12684894363)) (node (lf 4228259873) (lf 1035947767908483156) (lf 4228259873) (lf 4228259873)) (node (lf 1007727) (lf 7674566191972782178324) (lf 1007727) (lf 1007727)) (lf 3375425))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 9371927873127721943092) (lf 1368103) (lf 1368103)) (node (lf 132506252353737) (lf 1022405086275698708) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007251) (lf 1153022670682914852) (lf 2007251) (lf 2007251))) (node (node (lf 42334217674763) (lf 1026922978548154426) (lf 42334217674763) (lf 42334217674763)) (node (lf 1466419) (lf 12482871354) (lf 1466419) (lf 1466419)) (node (lf 14564384969) (lf 1022435873809694758) (lf 14564384969) (lf 14564384969)) (node (lf 2056379) (lf 1153043563148984382) (lf 2056379) (lf 2056379))) (node (node (lf 14429642899) (lf 1144037459580928096) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813353) (lf 1080987063388209228) (lf 31339772813353) (lf 31339772813353)) (node (lf 8302034753247350751392) (lf 17181925596) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227925)) (node (node (lf 14832607381) (lf 1080981565829988396) (lf 14832607381) (lf 14832607381)) (node (lf 1613893) (lf 8855419057754612645974) (lf 1613893) (lf 1613893)) (node (lf 1859787) (lf 1153025968144105492) (lf 1859787) (lf 1859787)) (lf 3375437))) (node (node (node (lf 1105927) (lf 98964972404780) (lf 1105927) (lf 1105927)) (node (lf 3825606697) (lf 837769591886659638) (lf 3825606697) (lf 3825606697)) (node (lf 14698569923) (lf 124807187447830) (lf 14698569923) (lf 14698569923)) (node (lf 7852564565) (lf 140752253665318) (lf 7852564565) (lf 7852564565))) (node (node (lf 3288473613) (lf 126452763508812) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 963872580610719802) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120410684874907) (lf 103366441852984) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902529086) (lf 140752388325470) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780631) (lf 1144052852273938439) (lf 10805780631) (lf 10805780631)) (node (lf 11585104751532957909034) (lf 17046683732) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076771388835266596) (lf 990896381021896716) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244321)) (node (node (lf 14966841505) (lf 1144052852273938476) (lf 14966841505) (lf 14966841505)) (node (lf 12027736542807803314182) (lf 9298167939321234718810) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175177957) (lf 1153040261929697302) (lf 16175177957) (lf 16175177957)) (lf 3178841))) (node (node (node (lf 598041) (lf 139646903238700) (lf 598041) (lf 598041)) (node (lf 1532075) (lf 119858981978166) (lf 1532075) (lf 1532075)) (node (lf 52232641372183) (lf 124809334964250) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089207) (lf 1153040263674527792) (lf 2089207) (lf 2089207))) (node (node (lf 1204243) (lf 15301927012) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 9371927876426256826426) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101321435) (lf 118759873077336) (lf 15101321435) (lf 15101321435)) (lf 17249050849)) (node (node (lf 1270064576834265098) (lf 102260219002924) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 4228341815) (lf 131956428636256) (lf 4228341815) (lf 4228341815)) (node (lf 1892581) (lf 999902480899489806) (lf 1892581) (lf 1892581)) (lf 3375413)) (node (node (lf 999903581216882830) (lf 98961684267060) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 13490512069) (lf 9298194964217533874272) (lf 13490512069) (lf 13490512069)) (node (lf 1657386792662171696) (lf 1153012774809681952) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3473761)))) (node (node (node (node (lf 548875) (lf 3539313) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1144013269855010868) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1022435872064864268) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 1153040262600785952) (lf 958563) (lf 958563))) (node (node (lf 5033271307) (lf 981884783385329718) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176731369614) (lf 8486484158687564480566) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 9076798002144061472918) (lf 124807187562532) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105529) (lf 120960776110168) (lf 2105529) (lf 2105529))) (node (node (lf 12147925139) (lf 1135024762768031830) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 123151745450060) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025179297) (lf 140752723689542) (lf 123710025179297) (lf 123710025179297)) (lf 3195149)) (node (node (lf 14832328853) (lf 15435874348) (lf 14832328853) (lf 14832328853)) (node (lf 175926021586976) (lf 1080987063388209236) (lf 175926021586976) (lf 175926021586976)) (node (lf 811051) (lf 6789140490831622602772) (lf 811051) (lf 811051)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 9298167918430513791028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131955422724240) (lf 103364025933844) (lf 131955422724240) (lf 131955422724240)) (node (lf 2023635) (lf 1153025969217847332) (lf 2023635) (lf 2023635))) (node (node (lf 79174300680324) (lf 1135009369605242938) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959873587) (lf 1026922976333365306) (lf 3959873587) (lf 3959873587)) (node (lf 1008925627905540248) (lf 103365904982064) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 208915598884980) (lf 1153043563551637572) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1253401) (lf 1080989263820882020) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 1144039658134208588) (lf 3825639449) (lf 3825639449)) (node (lf 9445746396616225063072) (lf 5903624713299868942348) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3162391)) (node (node (lf 990895282853200020) (lf 1035947767908483116) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 55531042054213) (lf 8855446079352376918102) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224444023323630321834) (lf 140752253517844) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3178833))) (node (node (node (lf 581639) (lf 1089580) (lf 581639) (lf 581639)) (node (lf 1384615) (lf 8855274924974350483510) (lf 1384615) (lf 1384615)) (node (lf 46734814781461) (lf 124809334931478) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007269) (lf 1153022671488221232) (lf 2007269) (lf 2007269))) (node (node (lf 5436219409) (lf 139646903238732) (lf 5436219409) (lf 5436219409)) (node (lf 11363716797751741530132) (lf 1080966172667183162) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224362949183415074970) (lf 1022431476971077688) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 141304358953183)) (node (node (lf 12416393365) (lf 981883680853491756) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 126458199326806) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369543845) (lf 1153040261258608652) (lf 15369543845) (lf 15369543845)) (lf 3178789)) (node (node (lf 12819062927) (lf 8855256909476329340980) (lf 12819062927) (lf 12819062927)) (node (lf 963880284776317062) (lf 9298185953719744233562) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1957999) (lf 7674638252865355120666) (lf 1957999) (lf 1957999)) (lf 3293529))) (node (node (node (lf 1253511) (lf 12080685108) (lf 1253511) (lf 1253511)) (node (lf 24741897609229) (lf 131953610063926) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110882003) (lf 1022418281220735008) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783975) (lf 855787295641944120) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 16107217008) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 9371954898024021098554) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17114587355) (lf 122058407960670) (lf 17114587355) (lf 17114587355)) (lf 3187075)) (node (node (lf 1794203) (lf 1080966172666970156) (lf 1794203) (lf 1794203)) (node (lf 12819325111) (lf 131956697071716) (lf 12819325111) (lf 12819325111)) (node (lf 1892521) (lf 1153029266276384782) (lf 1892521) (lf 1892521)) (lf 3408183)) (node (node (lf 1319065) (lf 1035926877187440692) (lf 1319065) (lf 1319065)) (node (lf 14027399365) (lf 9372081019704308629600) (lf 14027399365) (lf 14027399365)) (node (lf 17248952559) (lf 1153018272367902752) (lf 17248952559) (lf 17248952559)) (lf 3391845)))) (node (node (node (node (lf 1138821) (lf 3473779) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 8855401024664405458996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712209) (lf 1022413881966198798) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 1153012775078117412) (lf 974931) (lf 974931))) (node (node (lf 10403029131) (lf 1080963975053443126) (lf 10403029131) (lf 10403029131)) (node (lf 3288703017) (lf 8855446061760190873654) (lf 3288703017) (lf 3288703017)) (node (lf 48934106603593) (lf 1022435873675477028) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056315) (lf 8191237178713918963774) (lf 2056315) (lf 2056315))) (node (node (lf 10256632912558071889926) (lf 1026940570868416602) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7010591510958326464662) (lf 139646433132620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345474265) (lf 1022439175163199568) (lf 141302345474265) (lf 141302345474265)) (lf 3162383)) (node (node (lf 10805747853) (lf 117653516222508) (lf 10805747853) (lf 10805747853)) (node (lf 97322144410151951708749891) (lf 1144039658134208596) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1941731) (lf 7010555462912068419604) (lf 1941731) (lf 1941731)) (lf 3227973))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 15503646887) (lf 9371972909123995729972) (lf 15503646887) (lf 15503646887)) (node (lf 1728595) (lf 1022435872601735188) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 1153035864822644772) (lf 2056371) (lf 2056371))) (node (node (lf 1187983) (lf 1144016568994218042) (lf 1187983) (lf 1187983)) (node (lf 12550840499) (lf 117660227125306) (lf 12550840499) (lf 12550840499)) (node (lf 12765696389844702937114) (lf 1022425978875985968) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304224522429) (lf 8191327260602071187536) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5972893719) (lf 1080990363332509798) (lf 5972893719) (lf 5972893719)) (node (lf 12416639145) (lf 1144052852273938508) (lf 12416639145) (lf 12416639145)) (node (lf 811043) (lf 6493974566855176880140) (lf 811043) (lf 811043)) (lf 3293463)) (node (node (lf 10805797007) (lf 1035951066443415596) (lf 10805797007) (lf 10805797007)) (node (lf 97926681115941660810297348) (lf 8855464093750886432854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584194637) (lf 1153011674626949142) (lf 7584194637) (lf 7584194637)) (lf 3342673))) (node (node (node (lf 1630343) (lf 119855693643820) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 100061195894838) (lf 12416589993) (lf 12416589993)) (node (lf 12544308434414017740820) (lf 1022405086678351898) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547829) (lf 140750106263600) (lf 16443547829) (lf 16443547829))) (node (node (lf 14026940559) (lf 14362386518) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 8412679170193105797178) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980386013) (lf 140754334187576) (lf 16980386013) (lf 16980386013)) (lf 9445881521099733975230)) (node (node (lf 14564139161) (lf 837769590141796396) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 123159932829786) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13208400242012121219110) (lf 1153003977508569102) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162407)) (node (node (lf 14966513807) (lf 7896044232040197341236) (lf 14966513807) (lf 14966513807)) (node (lf 1035945575395639430) (lf 9298239996915272777818) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194343) (lf 1153025968546758682) (lf 16175194343) (lf 16175194343)) (lf 3440987))) (node (node (node (lf 1253509) (lf 1026919680013271092) (lf 1253509) (lf 1253509)) (node (lf 11879669927) (lf 981884780365381686) (lf 11879669927) (lf 11879669927)) (node (lf 122610110881943) (lf 1022424878290599968) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 1153025970560024632) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 17046741118) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 9372026955618059157562) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690018385) (lf 17181925564) (lf 53332690018385) (lf 53332690018385)) (lf 3326211)) (node (node (lf 14698373275) (lf 5637767212) (lf 14698373275) (lf 14698373275)) (node (lf 17114325179) (lf 138553901154406) (lf 17114325179) (lf 17114325179)) (node (lf 1974473) (lf 1153040261392826382) (lf 1974473) (lf 1974473)) (lf 3277113)) (node (node (lf 15100813457) (lf 117659824472116) (lf 15100813457) (lf 15100813457)) (node (lf 1712329) (lf 9372081021903331885156) (lf 1712329) (lf 1712329)) (node (lf 132507191877809) (lf 1153022670414479392) (lf 132507191877809) (lf 132507191877809)) (lf 3424615)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 1026913085091496068) (lf 8412697181293080428596) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62127843418129) (lf 1022425976594284558) (lf 62127843418129) (lf 62127843418129)) (node (lf 679987) (lf 7969786163542802956324) (lf 679987) (lf 679987))) (node (node (lf 11476787339) (lf 12483338298) (lf 11476787339) (lf 11476787339)) (node (lf 7583703081) (lf 9371981917422762115126) (lf 7583703081) (lf 7583703081)) (node (lf 12691760790363645214744) (lf 103365233893414) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007675) (lf 990906279982137406) (lf 1007675) (lf 1007675))) (node (node (lf 12282175639) (lf 1144034161180262490) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 1080983764853276748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345474209) (lf 1022439175700070488) (lf 141302345474209) (lf 141302345474209)) (lf 3293455)) (node (node (lf 14832377997) (lf 131948912214060) (lf 14832377997) (lf 14832377997)) (node (lf 13624729795) (lf 1144046255204073556) (lf 13624729795) (lf 13624729795)) (node (lf 1958115) (lf 990893083023835156) (lf 1958115) (lf 1958115)) (lf 3162439))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 3288670247) (lf 9372026952319524274228) (lf 3288670247) (lf 3288670247)) (node (lf 6107586627) (lf 1022405086409916438) (lf 6107586627) (lf 6107586627)) (node (lf 9224480056518695862450) (lf 1153018272770555942) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731791) (lf 117656804573260) (lf 2214731791) (lf 2214731791)) (node (lf 12282388643) (lf 126456320278586) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350171) (lf 140749300326448) (lf 122610379350171) (lf 122610379350171)) (node (lf 9445872513900345000124) (lf 1153043564356943952) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3825475609) (lf 1144046255673950320) (lf 3825475609) (lf 3825475609)) (node (lf 833265998702641304) (lf 15301640276) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1859747) (lf 1153018271025725452) (lf 1859747) (lf 1859747)) (lf 3244315)) (node (node (lf 12819112087) (lf 1080990361923141676) (lf 12819112087) (lf 12819112087)) (node (lf 125357547602052) (lf 9371981935014948159574) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315693613) (lf 990896381692985366) (lf 7315693613) (lf 7315693613)) (lf 3490133))) (node (node (node (lf 204817) (lf 131950321729580) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 1080963973643862070) (lf 3959791659) (lf 3959791659)) (node (lf 65427317923927) (lf 124807187480602) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523800631) (lf 1153029268558086192) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879587985) (lf 15033475168) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 8265123232001670463546) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825498701915) (lf 124807724630084) (lf 69825498701915) (lf 69825498701915)) (lf 17249067249)) (node (node (lf 50031738707979) (lf 1008906378532012076) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 138553095848026) (lf 16980091067) (lf 16980091067)) (node (lf 15503777959) (lf 1153012773601722382) (lf 15503777959) (lf 15503777959)) (lf 3375405)) (node (node (lf 999887088542466190) (lf 8855274923874838855732) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5973286983) (lf 8855464099248444571744) (lf 5973286983) (lf 5973286983)) (node (lf 1958119) (lf 1153040262198132762) (lf 1958119) (lf 1958119)) (lf 3162463))) (node (node (node (lf 1384593) (lf 1144013270325116980) (lf 1384593) (lf 1384593)) (node (lf 11879637135) (lf 1135007169977679926) (lf 11879637135) (lf 11879637135)) (node (lf 118211661586583) (lf 124809335013408) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023609) (lf 140752253812792) (lf 2023609) (lf 2023609))) (node (node (lf 1220629) (lf 119855827861588) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 14630469708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585320401457315920) (lf 140754334236734) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3383707)) (node (node (lf 14698111115) (lf 131948912148524) (lf 14698111115) (lf 14698111115)) (node (lf 17114325175) (lf 139654889193596) (lf 17114325175) (lf 17114325175)) (node (lf 893027) (lf 5903633724897170210836) (lf 893027) (lf 893027)) (lf 3473723)) (node (node (lf 2617548835) (lf 131953475846196) (lf 2617548835) (lf 2617548835)) (node (lf 5167996939) (lf 1022407284762116108) (lf 5167996939) (lf 5167996939)) (node (lf 141303419347153) (lf 7674701306558673305632) (lf 141303419347153) (lf 141303419347153)) (lf 3441003))))) (node (node (node (node (node (lf 548871) (lf 3441009) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 1026919677798547508) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 124807187365900) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419117745) (lf 990906277968871456) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7379454317793767374980) (lf 100064618446902) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 855780697633505422) (lf 9298122883533751631926) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8191327264458147414166) (lf 1022413883442593828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007225) (lf 972891881338503248) (lf 2007225) (lf 2007225))) (node (node (lf 83418980840614172431630340) (lf 139646903238740) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091751) (lf 16912449612) (lf 105015777091751) (lf 105015777091751)) (node (lf 141302345490653) (lf 1022435875957178438) (lf 141302345490653) (lf 141302345490653)) (lf 3293449)) (node (node (lf 14832378011) (lf 14630469676) (lf 14832378011) (lf 14832378011)) (node (lf 3825606689) (lf 1080983764853276756) (lf 3825606689) (lf 3825606689)) (node (lf 909387) (lf 8191075026037589147668) (lf 909387) (lf 909387)) (lf 3408193))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 30239321546787) (lf 8412724202890844700724) (lf 30239321546787) (lf 30239321546787)) (node (lf 132506252353681) (lf 1022408384810631188) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007219) (lf 999902482375884836) (lf 2007219) (lf 2007219))) (node (node (lf 42334217707533) (lf 1035930177802911802) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691421747) (lf 102260219150394) (lf 3691421747) (lf 3691421747)) (node (lf 14564384921) (lf 140752723427366) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 1153035866970128452) (lf 2072701) (lf 2072701))) (node (node (lf 118209782145171) (lf 1144037459110920199) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655849) (lf 1144037459110920268) (lf 3825655849) (lf 3825655849)) (node (lf 9445746397716005191840) (lf 140752723886174) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3277077)) (node (node (lf 14832607373) (lf 1135024762163740716) (lf 14832607373) (lf 14832607373)) (node (lf 46734412128323) (lf 9298140915524447191126) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859755) (lf 1153029266679037972) (lf 1859755) (lf 1859755)) (lf 3440973))) (node (node (node (lf 122887) (lf 100064484048940) (lf 122887) (lf 122887)) (node (lf 11342766245) (lf 7896044233139708969014) (lf 11342766245) (lf 11342766245)) (node (lf 14698569875) (lf 1022425977131155478) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 846777896827027504) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 131950321729612) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 981886979388637242) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675210) (lf 124807187726392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 14093884496544902398014)) (node (node (lf 12416393367) (lf 1144052852877934716) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751532957909018) (lf 119861129461846) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906676933) (lf 1153025967607234572) (lf 15906676933) (lf 15906676933)) (lf 3277089)) (node (node (lf 10403111055) (lf 100067638165556) (lf 10403111055) (lf 10403111055)) (node (lf 98531217821732469624815622) (lf 9371954915616207143002) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980517101) (lf 999920073622405142) (lf 16980517101) (lf 16980517101)) (lf 3211609))) (node (node (node (lf 598057) (lf 139647037456428) (lf 598057) (lf 598057)) (node (lf 1400971) (lf 123157516910646) (lf 1400971) (lf 1400971)) (node (lf 65427317907479) (lf 140752723329050) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023655) (lf 999920075367235632) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 15435874309) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 8412724206189379584058) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101321431) (lf 124809066807384) (lf 15101321431) (lf 15101321431)) (lf 17248952545)) (node (node (lf 1269907) (lf 963872580610506796) (lf 1269907) (lf 1269907)) (node (lf 8523341883) (lf 138553498501216) (lf 8523341883) (lf 8523341883)) (node (lf 15504023721) (lf 140750105985038) (lf 15504023721) (lf 15504023721)) (lf 3424565)) (node (node (lf 1318945) (lf 981883680853688372) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 9371981940512506298464) (lf 14027399367) (lf 14027399367)) (node (lf 13577312605488510795824) (lf 846773497706709024) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 24741763391523) (lf 8043744285419708792884) (lf 24741763391523) (lf 24741763391523)) (node (lf 12249124497688531386436) (lf 124809334849548) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958547) (lf 999920074293493792) (lf 958547) (lf 958547))) (node (node (lf 1812062219) (lf 1008906381149601846) (lf 1812062219) (lf 1812062219)) (node (lf 1071961176731336846) (lf 8855419040162426601526) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 9076798001593970114710) (lf 138001327095844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248755897) (lf 140751985410136) (lf 17248755897) (lf 17248755897))) (node (node (lf 12147957909) (lf 1135024762902249558) (lf 12147957909) (lf 12147957909)) (node (lf 100617327796375) (lf 125351037141068) (lf 100617327796375) (lf 100617327796375)) (node (lf 141302345490641) (lf 140754334302278) (lf 141302345490641) (lf 141302345490641)) (lf 3244301)) (node (node (lf 12684845197) (lf 16107044908) (lf 12684845197) (lf 12684845197)) (node (lf 175925618933792) (lf 1135030259721961556) (lf 175925618933792) (lf 175925618933792)) (node (lf 614443) (lf 7231862348601457147924) (lf 614443) (lf 614443)) (lf 3490115))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 10847144912192639614982) (lf 9371954894725486215220) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131956429430928) (lf 124807187431444) (lf 131956429430928) (lf 131956429430928)) (node (lf 2023603) (lf 7674728330355460833316) (lf 2023603) (lf 2023603))) (node (node (lf 1171471) (lf 1135009369739460666) (lf 1171471) (lf 1171471)) (node (lf 3691405347) (lf 1080966172667117626) (lf 3691405347) (lf 3691405347)) (node (lf 1794139) (lf 124807187660848) (lf 1794139) (lf 1794139)) (node (lf 208915598884972) (lf 999920076843630662) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1677910037) (lf 1135032459349426276) (lf 1677910037) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 1080990361923141708) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 827491) (lf 7231790286609372577804) (lf 827491) (lf 827491)) (lf 3211543)) (node (node (lf 990895282853200012) (lf 1080983764853276716) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 55531042086981) (lf 9298167937122211463254) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941613) (lf 1153006177068728342) (lf 1941613) (lf 1941613)) (lf 3211601))) (node (node (node (lf 1171591) (lf 1105964) (lf 1171591) (lf 1171591)) (node (lf 11879653541) (lf 9297996782744185028662) (lf 11879653541) (lf 11879653541)) (node (lf 48933972254741) (lf 1022439171270885398) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007221) (lf 855787295105073200) (lf 2007221) (lf 2007221))) (node (node (lf 9731956877) (lf 139647037456460) (lf 9731956877) (lf 9731956877)) (node (lf 11363716796102272647188) (lf 1135009369000935482) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956382669815962) (lf 1022435875017654328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304358756543)) (node (node (lf 14563877013) (lf 1008905279020367916) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 131955757547606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003074083391570215076) (lf 140752253452300) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195173)) (node (node (lf 14966546575) (lf 9297978767246163886132) (lf 14966546575) (lf 14966546575)) (node (lf 1035937878814244998) (lf 9371972930014716657754) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584211047) (lf 1153018271965249562) (lf 7584211047) (lf 7584211047)) (lf 3342681))) (node (node (node (lf 1384583) (lf 12080701492) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 138550679928886) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441748119) (lf 103364831240224) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 140750106329144) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403094675) (lf 16107233392) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 8855464078357723643962) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17114587351) (lf 124809469460574) (lf 17114587351) (lf 17114587351)) (lf 3195139)) (node (node (lf 12550627475) (lf 1135009369000722476) (lf 12550627475) (lf 12550627475)) (node (lf 12819325111) (lf 138553766936676) (lf 12819325111) (lf 12819325111)) (node (lf 1974501) (lf 1153030365788028942) (lf 1974501) (lf 1974501)) (lf 3424567)) (node (node (lf 1319057) (lf 1080962874132234292) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 9298194966416557129828) (lf 14564270277) (lf 14564270277)) (node (lf 16175194321) (lf 846777895753285664) (lf 16175194321) (lf 16175194321)) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 9298122882434240004148) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62127843418185) (lf 103363623280654) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 846773497975144484) (lf 974899) (lf 974899))) (node (node (lf 11476770955) (lf 1135007170581987382) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672361) (lf 9298167919530025418806) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348809) (lf 124809335046180) (lf 53332287348809) (lf 53332287348809)) (node (lf 1024123) (lf 1153029269497610302) (lf 1024123) (lf 1024123))) (node (node (lf 10256777027746147745798) (lf 1135026961791287386) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653869361651925158) (lf 1144031961552699468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890961569) (lf 140752723771472) (lf 123709890961569) (lf 123709890961569)) (lf 3211535)) (node (node (lf 12684894357) (lf 119852807913516) (lf 12684894357) (lf 12684894357)) (node (lf 13356277955) (lf 1080990361923141716) (lf 13356277955) (lf 13356277955)) (node (lf 2056429) (lf 7674638249566820237332) (lf 2056429) (lf 2056429)) (lf 3260741))) (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (node (lf 8486322021408760414342) (lf 9298194940028278063156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5839167571) (lf 124809334915092) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 1153040262869221412) (lf 1859795) (lf 1859795))) (node (node (lf 1171595) (lf 1089612) (lf 1171595) (lf 1171595)) (node (lf 12148170915) (lf 119859250413626) (lf 12148170915) (lf 12148170915)) (node (lf 12765696388194831515674) (lf 1022431476434206768) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139104127525053) (lf 1153040265822011472) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214797333) (lf 1135033558861054054) (lf 2214797333) (lf 2214797333)) (node (lf 12416639129) (lf 14362001492) (lf 12416639129) (lf 12416639129)) (node (lf 1876195) (lf 7674566187574735667212) (lf 1876195) (lf 1876195)) (lf 3326231)) (node (node (lf 12819112091) (lf 1080987063388209196) (lf 12819112091) (lf 12819112091)) (node (lf 109964384813188) (lf 9298185951520720978006) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584194605) (lf 1153018271696814102) (lf 7584194605) (lf 7584194605)) (lf 3375445))) (node (node (node (lf 204807) (lf 119855827861548) (lf 204807) (lf 204807)) (node (lf 1450153) (lf 963870381587398710) (lf 1450153) (lf 1450153)) (node (lf 1761367) (lf 1022413882771505178) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 7674701315354766327856) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 14362402902) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995733) (lf 8855401027962940342330) (lf 103915996995733) (lf 103915996995733)) (node (lf 138553499295962) (lf 104466221916222) (lf 138553499295962) (lf 138553499295962)) (lf 9408965512754617893054)) (node (node (lf 7969822190145161576596) (lf 100060658843692) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227823600260169882) (lf 125358956118106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563297027211302) (lf 1153006176531857422) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211559)) (node (node (lf 14966841495) (lf 8043618184630142189620) (lf 14966841495) (lf 14966841495)) (node (lf 1646665) (lf 9372026973210245202010) (lf 1646665) (lf 1646665)) (node (lf 17114734831) (lf 1153029267081691162) (lf 17114734831) (lf 17114734831)) (lf 3473755))) (node (node (node (lf 1384581) (lf 1035926879268028468) (lf 1384581) (lf 1384581)) (node (lf 12819243179) (lf 1008906378532257846) (lf 12819243179) (lf 12819243179)) (node (lf 119311441649815) (lf 1022425977802244128) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 990899682509619256) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 17046757502) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 9372080998813587701818) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690018337) (lf 1022424880303865918) (lf 53332690018337) (lf 53332690018337)) (lf 3416479)) (node (node (lf 12550627475) (lf 119852807847980) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 139653412798566) (lf 17114325179) (lf 17114325179)) (node (lf 1974441) (lf 999920073085534222) (lf 1974441) (lf 1974441)) (lf 3359035)) (node (node (lf 15100813465) (lf 119858847760436) (lf 15100813465) (lf 15100813465)) (node (lf 1777865) (lf 9372081028500401651824) (lf 1777865) (lf 1777865)) (node (lf 17248952557) (lf 855787294031331360) (lf 17248952557) (lf 17248952557)) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 8486484157588052852788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12396644407632368042000) (lf 1022431474152505358) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 111830139851395718072385586) (lf 990888686051000356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624270987) (lf 12483354682) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 9298239977124063477814) (lf 16174686377) (lf 16174686377)) (node (lf 12691792317210438467608) (lf 124807187578918) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072827) (lf 1153035866567475262) (lf 2072827) (lf 2072827))) (node (node (lf 14429659287) (lf 1026943869269082208) (lf 14429659287) (lf 14429659287)) (node (lf 9076653868811560468630) (lf 1135026961187029068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345441489) (lf 140752723837016) (lf 141302345441489) (lf 141302345441489)) (lf 3326223)) (node (node (lf 14832607393) (lf 138546787287084) (lf 14832607393) (lf 14832607393)) (node (lf 14161600707) (lf 1144052852273938516) (lf 14161600707) (lf 14161600707)) (node (lf 2056431) (lf 1153022669609173012) (lf 2056431) (lf 2056431)) (lf 3227975))) (node (node (node (lf 1220741) (lf 98965106622469) (lf 1220741) (lf 1220741)) (node (lf 3825541159) (lf 9372080995515052818484) (lf 3825541159) (lf 3825541159)) (node (lf 14698602707) (lf 1022408384944848918) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 140750106181670) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473615) (lf 119855827861580) (lf 3288473615) (lf 3288473615)) (node (lf 12282388627) (lf 131953878499386) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439179) (lf 140752723509296) (lf 121510733439179) (lf 121510733439179)) (node (lf 9335178535360133824700) (lf 999920078051590232) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5972959257) (lf 1144046255808168048) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 15435874388) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1153022669072302092) (lf 1876069) (lf 1876069)) (lf 3277083)) (node (node (lf 14966595735) (lf 1135033558256893996) (lf 14966595735) (lf 14966595735)) (node (lf 125357748953220) (lf 9372026971011221946454) (lf 125357748953220) (lf 125357748953220)) (node (lf 8389501005) (lf 1153025968278323222) (lf 8389501005) (lf 8389501005)) (lf 3408215))) (node (node (node (lf 335889) (lf 138546786959365) (lf 335889) (lf 335889)) (node (lf 3959775267) (lf 1144014369366573110) (lf 3959775267) (lf 3959775267)) (node (lf 52232775720983) (lf 1022424877887946778) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 1153030368069730352) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 15033171975) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 8412697184591615311930) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701911) (lf 108864268427334) (lf 69825498701911) (lf 69825498701911)) (lf 17249067233)) (node (node (lf 1270046982567772170) (lf 1144014369366392876) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 16980091061) (lf 139652607492186) (lf 16980091061) (lf 16980091061)) (node (lf 135805189808295) (lf 7674638246268285353998) (lf 135805189808295) (lf 135805189808295)) (lf 3440941)) (node (node (lf 999903581619568790) (lf 9297996781644673400884) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 5436416069) (lf 9298185957018279116896) (lf 5436416069) (lf 5436416069)) (node (lf 2089199) (lf 140752253567002) (lf 2089199) (lf 2089199)) (lf 3318163))) (node (node (node (lf 1646737) (lf 1144013270459334708) (lf 1646737) (lf 1646737)) (node (lf 12819243151) (lf 1144014369366638646) (lf 12819243151) (lf 12819243151)) (node (lf 122609976533143) (lf 1022439171941974048) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577667257) (lf 1153043562746331192) (lf 16577667257) (lf 16577667257))) (node (node (lf 46732801122323) (lf 123154362794068) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123407855638) (lf 15033172044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585320401457315872) (lf 124809335308356) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178761)) (node (node (lf 14698373275) (lf 138546787221548) (lf 14698373275) (lf 14698373275)) (node (lf 2089151) (lf 1026938369496236116) (lf 2089151) (lf 2089151)) (node (lf 893003) (lf 6789077440436839301140) (lf 893003) (lf 893003)) (lf 3506491)) (node (node (lf 87650737709102135901454371) (lf 138550545711156) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14698504387) (lf 1022408384273760268) (lf 14698504387) (lf 14698504387)) (node (lf 132507057660081) (lf 990896382364074016) (lf 132507057660081) (lf 132507057660081)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p30942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e3c270843b0c8a0d9c3658839106e202c40e87f71026155430f8225055a0c6c54b4fdf92463f7a7f4c4dd11e615d469485770d461a847f484f09feb0d8467a4fe9894e3f7a7eec1531fb703740434efd81be021a5c9ccf51dfa18843148b930aea1a4c2b78fdb1fba3fa42518fea9fd312b43518d250a0634a47f48b569fe713cc7f54ff18e1a20843974fdd8c4218a45c98fdd0d253fae69286a309ad3f6e314862117261a4c3518fdb1fd53fbe1d284509fd72e4c2b786a119aa15d42bb8fe3070e0a846614915922a244c0434fe989c22d2a7f2c74f0e012e4e34885690aea15bc5b78fe517263bf6641819f1a492e4e6908b931a4a069461d844f1a060efe02183be9727330c35086950d4a2b2c5ca8b93070a3bf47c647058e0a041440087269e9301a47a487ca9fcb3f942b786051fd20a4c2b4857506420efc7f54fed8e06206c3d84feb9826346435086a51a0610345948aad165a0d9c76c8f8c9fd33464021803d1a06304c20688c29fcf013c1484fe5834e34923a8c81b0ea13f8e4988933010d3f8606a80869fbf0a840434fdd8d463f6e25584d71a493b6676c83889fb305540434fd784ba0d227eac5d905193c5e76e86411e2d3f4e21f839f07993f0635184cb099216847e04f878d42177c7c34f018f021e343ed45018a023c043e84fd184ba097c10947c1903a1f027e7c0e1010d3f363c687809f97202c3fb4f598d3a0dac7ac4fc990621ddc362c6990d8a185c1a24fc78fc613fa7e2cf0510453f0e2f2829305113f0631686d69f7f1a741b28f589f7b10ec26d84b09f770384219808505453ee632c85d30d853ede2d2863709993ed61f880869f671a9476883551da60b041618f7e8e73207c39c4fb19e9201a2768c6a50b5609a41358ed08ee707ac197874510361dca235c43b08d53ebe08e80868dfb1bf43ae44b58ba212d27d6c5d10d851ffe3ff85909f57175c3684fa98bb20a227d3c66f0da13e9634b865b0d8d3df6352863b05820b0c7be84ce904b1a9441284c89f471a942688175099613242d588258c760d5a37bc6f710493dae34d83fb0b7e3daa7d0c2650b593c6e352826506ea177c36b862f06ad12d634d87d31e3612d27cfc16b1f313c6e3e886c30dfa182c78d4f7590661f4225ac69b096a12cc2c38f748d931a643644f19904a209c3c347e78cba1b1a3e9c697106220d437e86f710461f4c78c46f98df21f9a7cec5d10cba1b0a7cdc49308d53e6635282bb06de0d427c4c5c11f121b0a7cbc6a506ee1b5a7cac6a506e60d5a7c9c6a502fe3dc27c8c67702520c7a7c7c5bf0d5112363ae8272890f123431684868d531a643548f5b1f1b1a6432c85d30d89155e29885569f1716fc359c6410d653e267ad86ae9f0f0dd43694f8586f61b4a3fcc6fd0ff216427c1c4e70a551ac63588591104620cc3fc47d98df21f627c0c8270fa53dfe2008f7d87fe00c27bdc6c3085f10bc3e94f798b6e20c437e88031eef0a6c2f247f58fea20da7bac6150d853dce29d853d00613dc621f84eb099d1ea640587a89edf209441388048ddb1bb438a80b09edb3b5c4014f6b906a1bdc3e988310dfa208c354860f09613da62e88f678d321b127b2c29b0bcd3d8e352837304ca3d427b0c6a51ea13d7e132828c9ebb19dc09483189eb73d3441847f5903a1fd27acc2ad06893d5e21f867709d604a424746c38d321b0a7aac4b108223d4e3e888330f493d460b583569e9f1f447a6c83310453d2e07681109e9320043824f47872e0f3a7a2c041048e080410f42ef86120cf2172c2e50c4e0bba7a1c72302cb20843a14163887e1322079c1650012058a078c0f301e218f27a0c003000a057a79fc2b5069d3cf615983189d9b19d47664f3b8c5e18ec2424f3988da11cc31e4f37807e05340434f298aba0fac7944f358402087410d865505d13cce100821c9e63193c17443b98a6e14ec1dc4f2f873a0f32796c03d01593ca60298f289e57014c12580869e5308dc01783d09e4f01541f580869b0f36243678d869e4b0cf432782ec9e4706540cd82ec8e9f20843a74f21848e014c10082369e3f0034001800100d20f0c37f879d903e1e7278ec6fd1e37208c3584f19896612d43078f178afe1ac278ac69f0b92194435d4f1387ea021a788cf110d62208c37e8777101e0d142c6861e9e2315f42c0861f068a3c3e409881d0ef53c3603d84ac9e1710dc24984689e1305e40be80309e0f10fc35184cf07fe0f3a782c8330eed3c0e77984fc9e0320cc3f0442f8dee20d2214c42900fe10ba77fc12903c93b3e76784ce9dfb20c441a86fd0dee208c3bc86ad0c223bc2772c52f0c8e16f47724efb8252122277cc2b505d93bde0ef827f03b93bd624984fc8f171cc440d87188df71bec3c54ef39dae1f82778c6af0b020d12777c6430b821aaa776c6991dd93b9e34c8ee70dfa208c77187790dee20d4776c6c70d92182c2bd86aa9dc70d1c3088ee29dd720d4774c8270ef13b9e34c877710620d1c30b86c69dcb08442a24ee3869216043554ee18d321f443e986fd0dee208c41a86a90af61b0a76fc715103e1eb23fdc591106a209c3fd4edd8d3610e42584edb872e0f9432683ba9db31e1476bc83310613b562e086ae9da7133431d83549da31334767c445088e00c2766c5390bba08d42b04ecb873a0f52764c6710dad3b1e03d80810545) (ReplayFast.packedGroup 6 0x1c0c34b856f116224c4432889b0b7218fc68148698bb21a5c43a886b108a21f42dc863f0cca3e144348d039e3a23ea43bcff311e2167c3f888931a06099434b856f10ea18fc2dc86ab104620cc41889011ea20aec434836910ed24061b188779f1a15a443b48938cca3e1a3f8c8f1058e01d403b859f0fe20d84449833d2035224e2ec856f0cd63e144808893126222941b38e80912701044498e291d0208441b388489c4b1da43b0c80b0ec12406321856f06c615a47128643008216e444986a91c52084442d489380823f6c43247f18b3e099448083730fe218bc7a847f180ea0b1c03b833d0ade3e1c3f8893111220c8c1b48e748fe33e1c03a82c700ee0cf4478856f1fca16e434b86430d5620ac40587f10a5e15a42a188930422405e1b488469fcb01d41638077067a405a712c9311fca2162449c6430b721aa4020885b1c4a224a80dc03f008240667148da1059239ba80bc04111362194712c32304223892480c2650b3e240280ac76f10513fee01f80411feb30bc64682c9198d3fce1ac8ef9807e01043278ef89fdb224431f88929a0700fc020887d0c9e340a7f5c73902bd224e44888930b721aa2356c6970d593f962e086a912553f6e1088e289f9310ec27084b29e9b1aac7a68fc89ea713843614f1d9e3a1dda787c82f0df60e22690c44f2031204e1128288889719142de852f0d3a23ec15687770ef620cc40e87eb1026150430f844d089630d2641c21119053466162863c8fa3193c3e84d0f907a3e32681c2b506b20bb2641c5bd0a5e191c15383230a8630ee1658b938fe2202c3b4490185760db47a848fb84ba3efa3afc7ef103a1d7a45dc2a706460bf2450c5a30c112146787861e8fa300fc02082b306660baa3e4c21119191de680b80688e930ebc71847158bae1b4a386c4ef1f551c0e33285d706fe1b4a358cf050f091a563e888330fc213f231acf53081d167e5c9859f0ad222dc47885bb0a5e1a8c35086950d4a18fc31a86b08ddb202c3f846b19142214445d8907120223ec12e85d307f61ac231ac63f0b7214bc34a83af18761502319c0470dd902ce02380b28c53206c38180688c431ed40f587830e9116a67f680688b3f188431485750aee167c2d4860917261de431988990ad21a5431a85e119061c343488715010e053c62987c899ab01a47f2821298a718fc2dc852f05d608342a18c3b8d56304e3f7881d10511f263528ff48e2b335409e8d19019603640698c131846022402380b10e2a207c3a08ff303d51c3668c86210c52226464180cb0d2634841f1813f09f6108c3d887ad0f5e206c40f88210f921c5438684a1093e115c62983d1072e340c01d83af089e30ec6928f370346034c6098c23011202aa629cd0f009a11846298147010e03640698c13184602240584d29828e021a654cffb093d22667ee88990d25326e3e2872d903e1cb244cc1511fb518ce44c86910c66326a408c8271022187a319c63300a20154314848b11ae34842308d0e99370144629489980a6014431a86290636222c629889905ee335244cc053195116a65c985751fd618a431090150d2618142b485770a7e330c6908899010e3cdc096833b02a2051c19b8c3b1906314c01b80e7019201242d482371e8a00bc64d83bb0482340c1f0844f0e0b1c1403445a98092330c06485a90b3e0a2c14481d91a52117c27b90131ff307ac7fc8730a033406408287c70e4720843914feb884e3faa80cc3e10941405e7ef8700a02b1814348901701be335480a8cc2a02f1a44302857719aa330c44c808702a640561c38c829133167c02785a91131404e0738116a023404426d84dd16a540465b484e116911fd626f8b468ef315dc2ba86290b52167c31087790c121fd4349900b20223faa0b2c1650e194046255900f884e021a805c04f1133014c14547f58b3e1de430485770aea16a43fa83631132402c19b8087201b0354146500b8d421a946478af720130d94551489986c61a8431a86290d4a01440298947115e0c7c1b588989fef0aa415689ce8fef0bfc41b876f903a1dba3fac6910b3e1de430485690aee15d4805900900da051c19b87f51fee33f414287f71a521414692500b8b3e1de430480d5084e01ac34885690aee15d42d48cfd0fee0c1c14547f58c6618a426c84890fe91fde67e86330c5216a42cf828b046e00bc1e7900b090a1fda805c6a30d4218cc31481d7091613c2804c5a90b3e021c795804f0515401e3239005903a204c30f500390361f22800c7411fff207c38a4ffb8f923fe640d87449fef18cc31485a90b3e0a2c14481d909121fde69487f58d461a845d78b7c8ef315a42bb8b930aea18a431086050fee1a4c7fb8ff9067605440a383370d4a323c29f82230ef21fd2647c36706d2293a3fac6a506c226fc6478a368ef314bc34a86330c521a942a987791ff5154e32c85d30916122426c83c10d961fd42a94ffb8d4a0d8450b8c8f134d1de632c85d31ff61b2c41a88270ef22b044c88a6f1ffb09747ac4ffb89b2137c2958b669ff315dc15088f3010d3fde35089470d4a14fc1508087138a0cec1b08223147e323e1088c8e8fef1a845be86a30fee128c5d78d290a0634927f4c7af1fbf20843864baf96ba13845a847f78d462d7434885690aee2e4c29785750d2a18d431486a51fd22bac5f285d30cb23f7c2538149175e)) (q (ReplayFast.packedGroup 6 0x19047e88f4f1da93ece0ba8fb29de73bcc27f5099856a18f284bc26506a916a62d48420a12b1f6441d86c6a1271bdc355508188724202848c151010d421e320865b0926421c27f508f87360eda846c66d0bb61b42770cee1096215fc2c3908b8d563d6c36150898c924012840c64110423b8425888352101421e3f187e10dee3b5c842c6ab0af61b0a841ced7096242062c386c2a0ff1f64259507d9eb61aaa83dc7bd105941e61cb83cca0ef16ec2498645086e41d61d78451081e41ce3d487baa0e3135435c506f829a0cf2836c7d910763ee2835cf81096141a61d8878300d1419e2e486510d71419640888348e971f643a55063875e3c1a830c64b07ee1a4a82fc2590af13f1e24988211f8d41761ac8354a0b73b1c82cc2550679415e3ad8228a0ab0a341478263046d414e1548346a03b40747354efb8b763bea783cf071da9414641a8f811da9413e2e086aa90433e0437b8820a09b0ebc24984370c8a1142825c6ef0e2d412608c90478e5a1bd2822c35d2087135435e50418b321ae281fc5df207b1994368503b87f61fba809c5411fb711443de87f29faf134c35c4fd18b7e1aaa7e4cf4f0d593ef62df8f851f133d3c3554f8588763d561fd84b09e6b093c1114f1784ae15e2783c4510f721f5277dc3af0a813bc63e084689dc71f642584ed587f63b72434c64710d1154e34c855298a71a5c6294ed38d363d52767c6971f1121ae34b8f1090671a5c778482780da3f6a410c6971e2d207e3518ece903b010479a481b8d2e3b8a40cc0551e0d205e3528ed28aab14c42aa48158cee3bea407c62d10d5202e3508f8490130124809470d8d421c32400c6991f911ffe01c8fd08ffb1a747eb47ef8d363ef23f6c6971da90bbe0a382ee8fcf1a643f347e981b20a8a1a4c69d069115062978540820700dc08142158072085210bc039042d084e01c8212876700ec1d943b180760ec21dac03b076902a601a80a8815700d405541198092046208bc049022d04560248114820f00dc08340b1808e02c2115c04b045508b6025822c8453012c114422f809608ba084c0370211041601b8104878b01341e243c7809a0f1a1e1c04d07851b1e34c86c68f67209c3f6470790661c1a378c8010de11e5e40087968e232004388471b90021c6a3d0c8010f651e7e40087a08f2b206c3ca475990361d62398c81b0e611c9640d87248f1b206c3cf476b8f1a1daa3b1c78d0ec50e563f483948f871fa43e147bd8fd21ef23d5c7e90f551f7e40587fe8fbb202c4044767903a1d9a3dcc81d0f711e6e40e87ee8f071e0c3cd47cf8f061f3a3dac7830f691e8e3c187a28eb71f7c3ad47538fbe1d4a377c8210ddd1e4e41087928e77208439d46eb903e1baa3c7c81f0fb91d5640f87548c3f206430f474b902e187a384c8150c3d1c1e407861e8b231ff42c843958f1e0e520ffc74b03fd01a638480688e031c1c03446ff8e0201a237ac6ff00d1004e37a80128de31bc400946f38de6004a377c6ef00250d1634e8344868f1a741a3434b8d3a0d2a357c6970d5d1b2e34c86ca89631a6c25844b38d3612ca25bc69b096d150e29785428a8b14bc2a2439d80aa0e727a6c53b1e991fc635087f08e2b1a8438a459f8d3e167a7e9c0551fa53eae3508faa9f4f1a847d34f4b807e3d2a7a3c0551e8d3dc63518f7082c71a8c0b14f3f8d4a3cfa797c0551e5d3cce1238f329e530934794503981b63cb211bc053046d0f4602a83d087ab01541ea43cf80aa0f3a1e6c05507990f4e02a83d29d97015476546d58d421b52369c6a10da51b4635086d08daf1a8436b4ec98d423b2210ec0410439132e35184ca89931a8c26443578d4a0d5a267c6a3099d131e35184c6899b1a8c26646bd8d3e1af2105c53d04150e8e29d83a28ac314e42b0412b80a204aa088c03f0221086e020821a84470104111421f8082087a110c04104410ede02183b6877b010c1de43bb80860eea1a7c6a5069d0d46352835086a71a941a943558d4a0d52777c6971ddd153e29b854e8d7f1a7c35f46bb8d3e1aea35cc69f0d71408e34b90229a0701046814fb78d463eda1dcc04307713b6e0218eda8dd71bac0095037813e16b281ac3d10a760e7c31e50338c7a03ec81650318b4e09ac134863d088711042218030a05f37ec74584fb1d1d40b62d3902c9a4304ec01d8d20a05b16940508f72a0570c5c0eb831aa05337ec813ce6f070e3952056c1b1035a025405645558ba615521cec39d079d40962de821104e1408e34d869917b13e1e7c3902180aa121a80fc52f0a622fba80ece7f070e384a80dc6590cb62eea77dc4e71df5343e19b8d0e9fdb2d9c26f8b509ea33d445b34fe58cd2122431286929fb7047c2538fda9f0f19a42438f8709113f6e334848709120f9c7c3c39f079d3d4626e8b5c9e9b0fa41f783a29e3b05240a386929a1f0cd40434d0380de008410f490180a2014c18f48818cd60cdc08e83188f031e043c68d0e90ef1a5c78e47778d2e3d3237ec6fd0eed21ae312846f0d2521a629787eb0a8520c631f85b90d571a5c35547f18cca1c52381c56f11c623c438188770d2e15bc2dc863f0d56208c41987f10fa220c41b48367110120c634b85b90c7e1aac41188330eee1aa42b48fed10b623ec45347f190621c0c43b87f110d60d841b389011d011c0e47888770fe215bc2cf88690fa2) (ReplayFast.packedGroup 6 0x14dc29c905f1e2e342a8efcd1f1a2e13ec64051dd8c5618e41bc8318a3b714dc29c807100de15e28eccc7d19a20e1c65d51d581b610aa0bec7550de905e60be81791ee54736128821ea38f1b048088b549a1732046698387197d313e6858d1d08c2313a876c25906793d2629b8539010602042bc48718db63eaa421c3f50c0a4592358c36511f61ac41c64687867a0bc48768118800b01240028d5481ef3d2424d4059829211dc095400581ee193c07b80050d0a35d2002ce531aa6012c6ae80050616358c07b8687089e01646b646878096357443882c91ab6157e3268f4480b303dc0268edb1add001607b804d1ade001476d8d6c800b47546a991cd009a35bc2af84771aea11fc6bd845701ee012c6ae844f108600144388059238e14fc7a28d5b05921a1c6b1405980a213dc27a8d591ae2051406f80871e56091c6b182c91ab500162278d7b08ae001402b8059058e041c39587cf093613cc27b84f51ab235c48ebc0df0855475607b864f1ca5474e1cb83baa39b01341f58d6ea38f001c02b805909360ed43cb87ca8abf012c6ae804d1e5235ba07bc04b1aba01346b78c23184203dc0a4847707d2471c095802d22fe157c1e851c780a20c4c187855d206903de8e38d59009635740268d6f239a15740258d5d009a35bc6118c2123a600b401580f7046e474404283d0a3a705140258d5d009a35bc6118c21025647440de82091ad608dc124824b1ac20e046b151cd809635740268d6f18463084189830f0c7a47441cf83d5009608d46ae51c7809a35bc6118c21239a471c8e8c47d090618f28e6c04b1aba47340268d6f061e08248e7c55d046d4736124824b239735841c38d62a3931d0c3918102a38f012c6ae804d1ade3ca4189830b0d253d2e12582369ca7050c7a54e278402086a1a7c2c104d20d3a6a0c2530a9d17fe6a08e2704de394a2fac5ff0bea16b28e2c051009e07928e1c17f23833df40bf826b06ad3df631d8f7c84d716ac134826b103d46fe1b88ec8a33b0ebc8ce51bd8cba3d9a8ddc71b0e7d433e2e3835b219d46e63358318a36f084484f44c38c7612e42618ed106ad46d67a784b6a367413c7b78f769bfb0a6c65f4df19bd237f41c08df09efb133c2008f7ca36310fc2424f538cb63d4a8d7c66b21b13e4e7c9817f0b560d5a86cc6a521b146b676b8fb8a3573f3441e8f66a3531b6c35d51a786d23d9a8d2c5cf1eed468e7b385890689468614d82709eef16dc7bb47df8fbe1c2284fd125054e427a8cfc6ed0fad46762a0840f23371eac3f9519984a6088a8cbc3f1077d46562e88367225d464e3ec882d0d5d46463588388a31f0acc31e518d85360e228c5c25d0689462626e8fb88f671ecc40251878cd60ccc79e50bd8d4a42f2381c5770e06021a8c2c0f701f2460e342867b0c794606095917f81f203dc31e517d80220024058917b878645e63d1871ea2ef1774144517581ce041a310c0cb0c42107a8b9c2c104d20d528b8c3d9072604148af83b0a2df1d140f545478a8e0eea2f7c5f90bde16b28b6c2df022145ae32a854ea2d31e8c39b5167889e0e4c1d84ec389f63b0a389c3b10f061c4a8b2c0e10865458e04280810959003e08a800f045145861f583d2a2bf1e0c395515d81d244ca8adc5b322b3190c35551578566448a8aac6530d7d0c761218039009204cc7d84315863a18bc18a515388e212b288cc0cf223145460738104a29f144c256454b8a96087a8a6c54d0775452e0748104a29311fc1e651478e5e45163918104a287039c08287210e5a20228a0c217227f08b43aa874c8e531d4c394513d85ee07f41165135811244d289dcfdf0e2d44e608190ff022d44d605891350e2d44de0758161022e1cc439e51359fbe02aa899c08b0152058439c870a8d8b3b5c78286c4a26318e4315831aa25f1a7489687df0efa20e4362512d8c26186c895cf6722533bac1a25127849e087a892c2a706460b2a891c66b062d4486098911fa21e03ac88ec7190e62045a7dac0431f69446e2a683bea233024c7965117889218f288ac57b1ecd444e30b8344a22303ac08a510f811e02c26c7c037007600e46c7510d8ea61c02885c4430911442607d8030842707f410951078c862872882c63f0d5143ce15d90f2a20710dc2295101820643fe391872ea1fb194c1ad82b50d76166c1aa50fb854e42a287cc265217d43de320904ea1eb16ec2a250f386da43c61328356a1df0fec20950ed99361272865c66b219543ae15d836d216543a611a831ea1cf16fc35750e58c2a161c25850e386460a9c17f50b384ca42ca870c33321a5437e41d882d1dd9437630586aaa1b7168c1ab50d9857618f2865c64f2195435e1d2854ea1ab08443238542a1a70acc79850d18c821ab2867c6530d75202e33885df101543363258692a1970ccc34950c98b021aaa863c2b306660b9a862c211059542ae2df90aaa18710e42594545875e1512860c359056a425a85fc3591e7d0d461ac8350a17b0ad48188f3ea1771aac7ad86c6a17340c41aa50b78ce618f285ac58b096142ce1ab8193069d42c60498030a15f16fc7c450ad856a0d52855c5c112f942a6298866120090d4615a8350a14f0fec58250a58afa1aaa851c70710453e6e21b8f9a970310ec21c8b80a1430ab41a3509f8ed6187a84ec5830d853abe6e384611d5d0ba615a82e8a137))) (q (q (ReplayFast.packedGroup 6 0xa24148824f25c51ece2d891a50f66435273dc23522ed39de33a90e89b3b39ec6ce844f1ced4bd621c84b6a5e7014402781e2a5e303841514825904a16ac26552ef849a08da976c0531fcd4bae1f88d40a5d305ac1a952e78b6e09ca972c69b08722042971c0d305454b860b592daa38305fc27291c0a5bf1b7c5be4d418a9e350410d52dd82d643ca96dc2bb06de0d5a96cc36923793e561328f94a0d73d4c21d84e120d620d296bd2d706ce0d9453f52d795a20da45224f3f84ca3cfa96ac65d1dae3c147b385891f7d3f4e131823104153cbe76683eb1fa63cbc2664f7f8b7218fc2a142b98c760ae47bf84cea5a71394968c4d1259f4b3c78484c90996111c2008030a59f11141ff84c6a2e745cc10e52c98b624b2437e92bca59b174414d9234a5971b7c33286d2a593084412e91a09f87177411a8fc2a58f1aac4118f0506ce19747df858920f94aae411858925554b1676692c387d60f32960c16d099d4afe3b1882ea0fb41f47b3500f884a403a95ec2a923151c0e2ba8702a1731a9485c45538a62154a3fdc6990ff54abe2d992ae893b04ec24e42e1829a0b827a1c1371e8540c63529030a06b015481a4ed387f63b4a8d5c65d235544d606191349edf16cc7b7523b8d4a48ea924c0eb2491499e0759266a2fb04c40f5512d818245f2831c58322593f1e26d8fc69e0f10e4783481d8c8a418a123c247103946f62e891bca53f0f7494f4efd80a23bf2916c13924594aee060910ea57303040585231826a48c295bc13123e54ad609b8104a56702ec89a516787ba459a0ffc53503fd0e562998394a54b0524952421f84a6087a2a3c3f50a8d4a561f592948a97094c2a542d384a20b4a8e7c24d239d084e11d8212a2db05348b651578666455a8a4c3e722914ac6127821ca15716cc85545558cb21552404c12f10111c36337870ca3a709543f44005808e00121f2c3e523a5167e1f783b8873b0f9c1ce45978b2e167a7a3c3e51e8d3cce0208f32a3570dac8d58f588ff714c43fd8f8ca5270ae494952afa0fa46f2946c66525194ab60f781ed010d4aae7828344961b26642e18b0ca25715ec2c0912aa55319d42b04fd984aa3f62953c24f04354a9623c812aa54720443b682fca5430f8c06686f487a70f9c1e9529f88b60f0a10ac1fd04294a761e1800d01614a6e2518486a2370fc488d421f8a9a087a94cc03b0f2a18a400383b09dbf02ec04484f901623b7c20f46338e82002431952978cd2123a789c2571e254a562ac83cea5270adc0185223872e488a948c0d508554a3e2df83fb081d3bf60a28efca51b1b747d550998d4a4262945c5df06fe1b4a0b8c17102df05bc7b94f6f8536413c7b785e6a51318943168692901f121c334880f09094a1e29d85390c6e18ac242928587ce0f3a147c0bd0e3202ca143c28f0b460a1a3fcc5310b9e1fe2941c64b0d794a0641e86c8a4ff058439c8720a28f039c8a3527d87be0e4c9205151825e454293dc089017602aa91cc5212471415e82b8734a4f30e4c925527783fa08a293ac0251e5949ce01d83df1f61448605e9120a4e30fa4043526f89f607aa933c08b006a032c09880490dea1bfc933872d0e723f7c08a811702c2057c90180ab087623ec936cf011ea949ae33f868901e105960b280aaa4d33ec43e5849ea4cf032c27c804924cb3ec43a3c74703d5498e2f08428a4b700b492d52618e32443a92fc3ef076d497604580c70ef2493a92dc4770799496608c9145a2d20f1a24ec49d228a1f1a92bc55b046d47268e481eaa4ab0fc41db455f8c9e157a929c39707ca0eda928c3ef0959493e063840d0155493604580aaa4970f6c1e1524982623fe408b520784b2021a8a3c12f228e481a923c30b04960cf2922c0bb081a44d2921c089017602c23f8c6dd0fe1490623283c2a47f094c793523d8ce21b5291dc64f056a3ce200bc017003e021a00ac015003a021a91cc3f323ad0b4e169821e85c3044416a82e10c79452e09b914a8133025c04c85aca29b0fc48a64e27848e389a382c0370e0948de1b3825d0d8948d632e836906463b647b3523387360ef2141c4d703263c5213cc279050616b2918c461022d48be06d80991e5948b607482c9020548ae09880eb1ff20452786c07f1e1948a611d81fd042d450e09791429e8707ac7a18104a0f30f9483c4f1381c23c4a913c3f50859489601d83e11f61488e1f683b6a4430e14657521f995e0e1c6634c0b981613ec606521d81363dca630cc6309f6318290dc3332399486602880532261028605b80a0a42f40b490ac0b71ee5484e0b381691ee5484605e8c1ea41f070467b520d984a04ec63d520b8f3a0f12904c12f240f039c08a4c35827e04dc61a52058e4e0412901c0c3011602a2893c5370a7a449a900c1c3052147fe67184fb19cd33560fe8cd4a3fb042437f51fb8186032c60541098e4604228fcc037007630c268ec2df239931fe68e8c7b18fe13d463c4d1d9a3a344427b8d149a3b13ec27c8d1c986730d427d8c32a3ef1ccc08b51f581d234828f9c0c3011602a40b2c16503d5473629b853d239933366668ccb081a300a8f8c131022d47be0268049188d47b631586370a7214ec1e7848aa3d731f468984fb1a3547a61d78d00a3cf14dc29e8220a02716ec1d79012a3cb34042278d1ea3c731d42278c7a8967136c21d84b2a3c3) (ReplayFast.packedGroup 6 0x4d8e7478e83089e36829b0c5c120f94d7e1f58486a6bb12242438441079d4d6e7088e7d070e39a236ac4ef0da91c56338837d0e29168e276837702fe168a9acc61b10214d5633784ef1f2d4d4e21b8f10a6a30fb41df534f83b61b3c0ee533181ce04bc9985047a08e045a9a5c35d1f3d3a1e74386b51d654d261f783bea64310d499053438ca217242a7533f89de1b5a97ec0430082153a8b5d2fd22d54c961bb90f8a61f19bc27792df8bbe0dfc36b481d887220721a0c6e706814b6e26884e5099218b431d81f126860de48e29325062d47060a681109ebb05d486042bb86f239ea0b7c62b05760dbc96d817b120205ba788c69706ca0ab43318f109237169431e486b855a1904435477386de47021a0c3410dbe2dea20ec6690c9e0ad4818905c87570eac9a442b9856e0ae21a0d2df0c8216cc20e86ab104620a436f83410ee64c3c1b183790c8216cc355882909a205b4272816310463c1448d8f5ca61f13449874f5d868a0aa450047738d2e16cc78284d102da139426583f90ee613440b684e5099218ec0f8934302c6246c199837922464bcc992491b84ba4cfa3b9cf051f7e1fe43b98a7086830d0436f8b088ee70de49a8915686870d9452f43418dbe4d4c20e92df0dbe4d2c3b9935506c607c432085b30d56208c41587dd10523d741b181f11eea16cc12d858906864c0c48e891b1f862f4c1a084a3262a20540b4863b088608c47c84f5d9e0a3dd42d986970ff24d3c7ae82a9069605649ac8edd17a615945e7535989b22ddc0ef81e10aca3b3408e80b5126215b479353558c8216cc35588231e0a4d542c783fb068a0aa4512535583e219042d986ab10463c1441587dd10524d5412d858914020aa4829815906f24c547e18b5326af4d1c5bb53559e0a16cc34b83450ff24d3c1548f5d9472159451a4773a6964b7c20e86df0ee63d749a9c3fb16bd3d76159833306c63d748ab86410b661aac411882906824d4611a8b76a69f1bb43208efa86833dd42d986970ff20d0c1a09303268e2ea23b9d34b058e0bc496f8641083a13cc9a785b30d5620bc37d882b0fba1d843d4825d05360abc8d0838d082204f41218772a69f1b7c4c9534b8dbe107496f86410b661aac4118f05269620ac34b934f12be097499487f91536159454e534f8c8216cc35588231e0a23ec4c9534da52618f28f9c13f23e54d2e2c783fb1f7e2a4a9a4c417081d4d1e3208697268b10dc985461b8b1a186c1a2533f8c821a5c4af89a9055a3efc21b86630b1a4012435c43710d51c2e375870a883b107436f8ac2883b10741b1933f09ca3e8a9a1c03d007e06aa99fc16b21e64cfa9a0c4ab094604aa99fd2df0c8216cc36f836302d60d4435588290ece1a5c4c98f95054a2d7c99f8a0114e20b2c21c821121522dc42b28b76a67719346a0441d883a139499d533f94e20c8c500533ba676107426c92df0b661b7c3208b210d5620ac4118f75267e3b7282ec2b520b94cfe7a08992a677107426c92df0b661b7c32086ab10463dd476a84e516bd107636f841d158538ae0b684ca883b107496f86410dbe4cfc9a082bb0cd616cc355882f0df643cc7cf836d267643ac1ac818b1b460e2451282c9064238ac7138316a6830a6c99d89b2a67f4b7c32086df0b661aac41786fb26824c1c1c4933f15260c8c5125341853626cc99fc3731f453d063ee8f18883b1b7c5618f4125be1b7c20e86410b661aac21c88231eea20ac3ee84b70b0e4cf42f2509787c249a27a0c6df1e822ac499f8f4125be19042d986ab105e1bec36f83892682425c1ac89f0a6830c8c52f533f9e821b7c14d8980a12f05ac84b82b513e13d0696f86410b661aac41487b9087246fc41786fb10463dd441587dd0f521b7c2799303267a0e241c68411027a07ac3a087450e723d042f584170c520c9c538533d8536264a877c3af21dd4cee1b68fa2a6733f14827486b8cc621aa166c3230599158602980550ac146360ac93149fd31cec0af4f198b0e3dda20ec15921e50c067f4841e85ff080418d42afa09e3c648c6417d85fe0c04157804b02fa08aa208c41d0186179c2c38410a66f02c4800d00103d54cd63a081eaa667022c0618164a663440408a532f81d2040a8e4c0e9026e47228dfc037007611523d8c7b10f2a0eca86dc2a506ad0dc615d837121b646fa996c2b521e14c2e298930a8de71d6c3794fd3857a3f4a68cc02d005e3462877c45521de03f405181a8a5bf1b9496f532b8d3a0ab447d866310a14ca632293278dda3bea863c64f218d4c9611892d2a6470de473b532181fa114a98fc1af05c606aa98ec0b501c54c6e1b290a09f5f07840ef80b51f5d466e1bc93148f1f466c87744e38f1e138a98cc16d09ca132298bc43f0c794c56273812903bd4c4e15f8030a62312dc2c78348a61f07c4272816d261d46468c892bca61f077c0f08e53261b44640d5530b8cbe40123cdc79b0b213b26077811086f7177c1bd8ec8a6131e1c1c44407880e179a8b5d25522d54c1e1b990f8a60b036479643998732100a135c26b1efa0d522d1c3570b4616ac36b862d099d43c61ba90f0a60710e4981435386e60d4a981c3fb096d44ee054913b24854c0638387eaa5ff06c406c80aca5fb086401852eb9a824bac1db52fb87320eda79fc3731e7d4be60a78110a5ef01541e58030a2ef168426750e99e66)) (q (ReplayFast.packedGroup 6 0x2afc0bf84d922ee471447691c2a2ef0dcc55f504ba09602c22d1c17f0b4618bc31d9176a66f022499b5463870a3a02a30c2f7045949c602a9270a8bf20d4774945d86ce4af2951c2a70c920c8c951519b82b2466a3fdc5d304ba170c3fd545b87ce10b2974c37325d14e3ea1890b71ee210049c75459a65220e21e8c3e707a1515e30886aaa69b193c35185a508024d3248dc6a31236133aa2ac4370cb6187aa29c6590d95195622284470b321952329c35f0ca5422621c9088a8a304a4991544f9f16304c854544d9056512e3768c3aa58f18fc963544984ba0d9c3bbc7772892184489454499ece182c3bb51a390761dfc156865d2345511e2e39392a88b1f6441d87db1f9a508aa21c253043909a6160826906ad51062e386baa87f09bc5fd543d8876138432d8ee0a76f025401851058b72441298bc6a3262d4aae30e86150c1e0d9c89593b725561aaaa1dc64f008200fc175543982d64172a1bd01116bd19562008654a86b136c5ae4cd5809633528bbd1770dad50ce1f583cea85750ac77d5431a7063d5c1f48818a85f137c55a542d86ce41f2a15cc131f15420e7ba9082a8531b1c1b190f89ef317447bc542786d21f9aa12cf051dae508e1b39112a8433d6c364541f8b721aca881c493220509b62c7826ca83b0da47c68abca2271b24363858922254a3e27692de9f5720c441487b910561ea421c83af21364a3c27a84508dc31b842748faa9eb310dc7ac541b88720ebc22a510181ce04bc8804f5989261142754ced526521f5a428c699055a21447ac4635875e3aa22d8c5b1075e0fec76a84190c69425632d9094a8333d6c41854178ba21b22a0ad3d31df543be21c90eea6df19749b754138b661acaa08d3031e9e3e2a2abc04d0096155aa07cfeb0e4150361b38f6728173d6c868441389d248f2136c26d082550261088e691e6a38e28cfced5233e42a2a03c3e907a1437e7b590df0d8e1f6430a93bca80b0374151520787ea481a9f2c6e527c9500e2e8906a9faf171c371864b1fad500678693e8a7ff137c9fec65b1f5948f61be923ca7f713748404811854e192440853f989ba1b244108834a34f19748d353f78cca1b5a66ac23b19a9003e3988759001d4fd632586b8a7e739946cc844f1cb94fc67028e0d089e362273ac3851ce9041e393810681430994050478f9df60ebc3c7474b8d3640ec21d874aa7df1bc439f815e86a709940b58352a7633bbc10893b110514fb67bf8c1310614fae0e0828aa7b7039c3825339a67223ea9c2cee911f54c6621d8f10a1933ba437b90c91f7d44b631c93849f431a947d045458c8a151287ac3db225943562689318a16f1a8c85b50a98c8a43d22abc6590aad1b5633786d482df169c0b74efb8c8a3bea61dc5bd21a90b4e10282d2902f134c1ae817506aa189c9ed88168d0f04d434345918b7a43541088c3a873342a42c8409f813e0e62264c4d502da139426453e987e610aa9f3c5930d7515f621c90b50d5615f42bf90050faa3b729ecc08327b110460648410a7c70d7c9f153e589aa419a9f1c4d50ca541ce8398412a7c310e421b8ba8a5fb172497e53df8dfa0d129eec07b08554f6e2cc86bea7b301ec2165139825e44e29ebc16d03b944e60739138a07f13a481f53d589a6058a9e9cc130d554f460ec828aa403071490053cf883216d42f353cd8ba2178a9e5c5b512fd1af626e90ba8ca7194c35e53c988322c029e3c41913c5414682886caa78b01449e1c04f03b94f067c68b74a77f176414553bd89ba3d52518d0670d72171c51851ab84ba46aa820c40d2665132626484cb0c4a41029b7c2ad06d64dba8d5c5d123550f2633983c909094eee2688162a77305a405b81e082cf059c09281dea2d7050c09546558caa45aa9dbd12b20f94ed621c9114a16f14e485b53ad803e4eb243bc8770689445688a857d0b0641f29d9c5a105154ec63b382caa75f16cc35553ad80da04429d5c5d116c942de21f90b6a75309748d54ba1887210dc5d050b59052208c8028f7521694e9e143824d20a94d9e1fa842aa55f17449574fc584ba43dc7e28344a5d309941ae92e8a6034c0477d4cfb99f64d9a7c9c17f09d63df47c951158d2e204480288351052445285ec65306b642f29d2c5d11ea54e8e799831aa7431d7c812539f842243545c982cea73b00b401592eaa2ab0d7c8aa539b8b6e16d44bc5399a00a4e5e3ea84b08fbf1a6429885d30fbd4e5678287eaa727194c1af86baa723099c1484ef19de220da9c7c63b26260ffc267538d90521ee42295115a22a1aaa0b9c1730802133a2abc5d30aad4e2e1549346a713096c7e153879ca606a2851c2a9214645629c2c6230a6e3ccc17353838cee10fc09484eb09114e0605f910ea6270af4989416382da058a9bfc0bd03d53b9e1b38ee6a6fb48dc3ae416389d6058a6cec043007e36728b5d2fd22d5131e2638193099d0bb6020803f05d94dee2e092c6a6f33c1495e53778ba61fea993d0510d8d3dee7bd8ed49dff0de477f487190e2136476a93270fad4dd63ec8ed4a6e736b4760844f1d554dc60bf8f948c3f1a6430f536fa2564b1a9b6c5b71ec94d6634e8ee926b1425627090809003138484a8800a6d705d48794f3d86f23cf29b4c77b26d1187e831861f200a3f349b4c8372345418e2c69062a6cf4b9441a53659ffe02ca7d0c5d91f41) (q (ReplayFast.packedGroup 6 0x442244cc68d0a7205bc29e8259046e14dc44c892512522f8454c8bfd1bfa51b419d8a2f190626ea6fec59d0b4e1654150828b01aa18225fec89928fe09645f5868d13760a8c6fe48998d1a1a4429c816f0a7a096411b88990b3a169c14882890c5618dc31c86232866210c8ef9201036a246c242913091331a34348853902de14f412c82370c56167431b85a70c72188c5fe85751132181414581d903a607347c391d891331a34348862b0c6e18e431191df038a06dc44c91d897fb1a34348853902de14f412c82370c56167431b85a70c7214dc311905f07ea477c9008bfd036e476648d9131a86e349a5fec68d0d2222648ef83f523da075c94348998c5618dc0e281bd09110c6634682590c5614dc29c862320be2264898431798764e5495e416f8a7a14dc0b783170c461b8c2bb821d0c5647648f29219063241843498149077218145fe82a128d92ff631c8537007a50ec498886510fa08445fe88cca3cb47648f2833306420a4c311816f0b2a0c5c37186bb0d7214dc302869120e2067c1ae91df15da2f847128a2ea3cb0c5c311816f0dc615dc315886510ce18142ba86911132477c83889baa3b314f429b816f062e188c3718577043a165435c86bb0aea0ee48ec81a5033e342c34891dd18d226828ecc5950c461aec0d386b897fb324c5fe840d192144c62ce85950d1a182285fcc0719ba10346714c599a2e30446808c5918d3479461c416f82de31a4199836118e71a346794c698c5618e41b690f3120231a4432817098d318ac31c836d120243cc0b785a70a6e43ac85f8171239a21f44988211192d31662068b1498070cdc34687028d7f315c62c838718a905be35f921b243e05bc0d391d882df520431c86230d7e486c89882eb243e0d840b78c0318d231ac1c1836f18e505be432816ea26344c490f4c69870e50fc634521b862e5234a4092190c72188ca0a836128760bac0c5810d0342486aa0ad2190b4e14dc1b690f3217e05c44a1887d1262233432185b9282a241a35fd4810d7e52440c290f2a92318e43118361032e0baa35fc3170d7e52363018cf2980732ac644826f180552261218245190d521e31586230c021a4a859d0b306c151e60b88354a7a7065c898c1a523b10c663158639063209ec898521ba8f240b28ffd1ff18e11d2e32f874a9e1314f429d8f0886974f4c2a04317869614dc29c831720be1a3419983f507e2524490d8d011a2e521c58a8cf3081a348c0d38c10a90f50aca46521b86960c5ca44825928fe1a341999491243641c451f94871389524618b85370a72417c1f8868d0d2214dc5ca8d1f1a0233cc2278d23034a30e2838c5950c4641c2165c2a90595523e1548706a9130c5c3469488a91b260429b853916622cb43d989f0a91730a42278cb2a9130c5c31586370c7218c429b85390c46476c82f869100f20fd4a4491df1a3e345c27a8d271a46061c0df81c3033a06648195489862e14e429b833306962f845f38a2f0f6626eaa43c2a30536084464351e188324aca18bc62b0c72188c18b91e0a3bb326465f826f18212e6631586370c7218c431181bd036e40ca18bc5390a6e18ac31c8b990af209341bc83169733486403c91dd02463dcc05b91dd07ea3edc5cc86e50d7e1a2c2ce85a716d231fc0eb828ca8ff14dc29c807f80fe01f42bc4b998dd251fc29c853706960d044d08b95173218fca42c5cf236551fe1a08b9ea86714e429d94329f6f14e429b82571e2e01fc1514f099e123edaa3dc341168951e6315863904fe09f418b521fa43e31c27fac5370a7a4ac235fc59d0b4e0de48ee81bb05190d2e1a58af51fea28f4a3d947f28f2169c31c85950c4652141ad835505d2063435f54798c5614dc29c862304a651e2a3fd47b1fea28f41a58af50c72188c1ac82e6a8f751fc7fac2c71fea4734a3d853717e6270c1088c98a8f70b1c7fa91cd0a6e2fcc1a58af513860844646835d29093fd61a58af51fea5214163853717e614f44e1822104220d746464ff586962bd4315863928f60db418b434b8c5618e4311834b1fea4786a3d8693062e0c6c1fb81bd23c13fd67fa9485058e14dc5f9853d138608841088c8d0d6a325a9efc25d05520e1c1c193df20493fd651e8ff5069618e4311948105d6521c1fb868b032e4782a43ca3d1fea0d7c315834b0c461a4ca42c6e929070d045ce54818a6e14f4a214ff59fea0d2e1a5947f866628f21a5c53717e60c841a5829313863896154864704ba08448128e25059551f629b853b07790d2ea3e83210a6e2fcc49f893d0b3a18dc2d386390a7a14ec199921b147a191c15489c304ba084464382cb0eca3c1495e834b06c60e140ac8289051a31a418580b7032e4422a3ec3330a6e2fcc8e68a3d0f92270a90ec0f5243951ee31585370a72188c12694798d264e7e1fb85789feb14dc5f9853d1386510c2de90c7147a191c7fa82a901fa4e7a639ccc919620e1c639547786821ba2a3ac3f308613f861f98fe0a8e7384475d84f91d8951c67088ec109f63aeaa37c2dd067951b62ba8577010d4a5e02a8051087e4a5aa35cfb9157919b6038806d0959176e2ed866d0ac148fe020923ea4b70fa492d8058a8d351a426f84e1178551a65d684dd174922ee32e83691175240e0288055091d231e4818641118d519e47788ed0061231e4638f8f126951961539114a2ef) (ReplayFast.packedGroup 6 0x328462c91eea01b03a43824ffb8bc20a8a7dbc5370a723eda7f3c2591f693edea4385789e5716742d385390a7a092c11b8f2b060e03848064f7f870e333a600c0c901863002625c13f0262312a650c04d009632827b0c13d199d3cde800910e9e4b032c9084cff858e394a67bc2591e6d337617191e6999704bc9ed471d8eb61c72659c5370a72181478b4c5986163162381d47d0e05313e3c588088feb1fd48e3434b8c7e16e41a54c47989e32cc22d845f188d32ce68384651895324602880f5116931d608b873718bf1f3c24f4c5781864922618c62b0c6e014402a848a9837013c85847038e0633fa04dc04f01350f4629c853b07a11c0e3818c31034a337245ac53d0a7600f49db470398ae332c09c80fd0c72188c7928c5f01d21c0c16382eb02063fd43908cb31ffe22d49c08c1a916b315c07e86390c461c0c1758ff51966332c1c38381241e31d2381cc57199622d463a8703116a31d462b8ccb19ee324460d4cf7870609fc67b4c91916a31d47928c5f01d2315c66581391ec2040c604c7211ffe26f605e910e916b26f48f38c911e4a317c0748c57199604e47b081030e4e1c4465988b5181209bc054c08b018a02a27b0cc57199614dc29e82c904423242792cf2519b91f2607487c89e4b064c67f4f2385e24822680c50b0959336622b880899931c5c9214c878a7214ec9424c578d1a340260cc6b91537067c35d49bd9472340245ac19b19b91f2609b81028e070e1c659444b847e0bdc114428d817a032460a416f8ba2174c4de410b82161f24146816f06ca278419188b4851b042c1b185a70c723d820b7c10b06c605bc2ce85a70a720a347908ff505110a3622586390c460baca1d810b06c605bc2ce85a71832014c3818a9b0519306622586390c460baca1d810b06c616742d38291009e2a6e0869214916b25c429b8af3089614f41108f2513c11f260b78a9b0f9222d430186e9068229fa45ac16f11692a6e3e4844b1472334c2ca86230d721aec0858383033e32023e4c10b06c605bc60c410b82de042c3e488b58c4614dc54d844b0c561a4c2cf8d0114be0ebc53f47c982de14dc0858a9b116a2a8c3e4883110561bb47bf820d089618e4311895f147230ec4e893d305d522d63e4816f021614dc54d853d12be510c51c8c57116a321a62bc10b02de257c14d86e3154128e63018fb68f9305bc08585371536112c31c853d0c46257ca2182e70f9122d6108835f13a11f263e489d08e0714e429e8249046d084e62b80530e05042e109810b089618e41ac88b5064621fc7fd48b58216112c1b98cc88e0716742d383731fce315a085c21302161c0c22586390a6e0d8445a943b147122d64998947116a219c31f933894733fd466c410b8e06112c0b7859d0c6e169c31c853d0a76402c51c8f231832418414580b5039a070405b81d303b2342c01880fb219e0d04374868b0c0251b463f810b145d433e0868a0ca0c305bc1aa4ffb9e46315e31c8c569e4750ec43e4cd9889618e431182eb0342062c0869216947305bc60c837314713116a268830813700fc29e853b013603bc0184c198b3a169c1aa828894730b1c38183610425254e12e88768e07084c1af82130e06112c669844b0d6a3342381c2130a72254c381832314711c0e2ca86230d720c8c1ae870292a7084c35a844b0c5614dc1918a3520c20ee44f891e914190d5629c853d25dd084e8678cd904260d5488486230b2a1aec225859d0b4e18e438182e7225a3fd49f5921e8e0727844a988fb0dc61df451e87dd23490d562258cc71e460d541918c188427112c6638f23042631147fd8702988b112c1aa8cc71e46306643e870286ab18e42d38355198e3c8ca1d8170842744248988c45089614dc0e481bd03a6317490f8c711832023c13d80bd193e02c438c875123a628d451f89e1224e18fc64693390425474e31c85370a7a188c95882e6a263112c663816f0a7214f417b92ef193d44262258323198d3c8e02880531e45433e29c844b02de18e429b853d0c46331c66c832314720b9c7908c9f05ee31140de92b1243d3c961088c889e47311417b8c9e9bfb020c042833c99ab0534a374c598a7214f47a54c5782e23e5244cd1e31849112e0b785370a720964348868d1132112c8ed8f4920be51fc7da83f5067a315c16f8c590c72188c0d18f230a5931661518d171a0230448ee840d1301315e311868d0b2a315c35d825902de112c7a4853723b651fc7da86910c723c941068c69172a4fb45cf4c5784b205bc2258f49067a14dc29c905f07ea476ca3f8fb50d1a1a4416e8c5723a6316262bc44b23b651fc12c8f491f6a05bc19e82dd05b60b1c34685370a72417c1fa83d70d2214f411b8c9918ae345c65f91f9019a347c6538c3902760a6c66a4c83a91632e262bc44b23b651fc12c8f491f6a1a443468c6917392ff661c91f518cd24a68fa8c568e07169c31c9478889723dc22585370a7a14e40b78259046e1a346fe86910a760ef4634890713422e5453f946d19060cec506444b889615d412c82a11e6d112e29b85750d1a22642ce82590b2a182421385a720163cdc348816f0a7224a4807833d0e063f8c44d893910ca241c8678661089622c2494c53b0aea1a3444c859d0c6e09642ca8609084e169c8058f370a7205bc29e823705120a2c31586390c4601d478e81cd016e))))) (q (q (q (ReplayFast.packedGroup 6 0x2312080c8d10a8a01d401f8041008601e437185c711d238c46c88e3b075a0ea4227810101fe38dc28184ad08ae11c423a8e331b6a49648d68868889b00f4436816f04222344322852f00ea01dc19e844d110a23440208043075e513c71886e3112d113646885450d3200fc0208043089905be436803d042205bc46886450a5e151434c807500e600fc020804300ee01e415186c3002e0cf444a844d8cba0c8c84f8d8d089a388a361c21111a219142a286c3112a0da489287e71dae1d92361c8d1289a43dc49d85450d8624d47dc945f269622a2361c54518761fac782945d11520db6132836d1cf505be46885450d8201cc01f8041008601dc2f0829b0546388470c8e171b16113c70f8e1d0d6a1454374403d91a2151401e887519f215bc43d8879108a19042e891b2807b00f442c88d10c92151403a80730082010c03b807919f215bc326854f0aca3be42d7885b10c205bc32c8d151286422a01ec545102600f44018ed7114a33e42b28f57126e4b3432c86c3112d22962a2803d100a3ba4a2e8813125e192c45288b1123e1b9482248b1902624bc2a2803d100a3ba4a2e88a51162205c48948b1807a20147c088d10a8a10e49de88c2807b204c44888c31026224449788b10c9623442a2807500e601dc03c85c3007a1b8c47486bb06ba134c45289150872231c26a891e918f1374a2293bc916316bc2e388c3007b1514039803d008601dc151892d0ba20a6c2f38419123e1b9472e840d1a7922462a28cf91eee3d5a409c04100863bbc4158fcb0fba204c448864d0b97172c2a7489190263bbc41587dd0a8a3ddc49648139dde208c76b854500ea01cc03b80790ade24ac44880170ad222c22e5c59b0b261a9c2a2807300ee0a8c2e585651eee231c49a8363102615527bbc5d11eed0b3e32486990cba0a9c383844d059d304e7778c131dc91b0e03b807500e601e400b85451f721b0c49b85d10ad224ea495c54506d2170432186a90ad224aa7abc92f0ade24ea77cc8590ade2172665c049199539462e88e2f9eee3db496c4c1f90ba15a442d495386d24aba4a1c017202d24f632e885092730d7c172493189c23ef2492c3fb20d5241e0249048916f18547d648b19f7224aa44dc52f200d1406280903a90fb16cc3574749881a49ea2a2c7490a89219632093528e93199494592df251e1b6426c88d111b223c484d88b68a8b151467c8931113621f4483886504221d244328073008201dc37182a3127a22c4466c29b1c3d1d2667c893110fa08443a448b1927a33e449880730082010c03c84d5119a10cc49283af083238ba3a4ccf91262010402187491199205e13288168a8b241c44d887d1286219445889310422170448386490d5620ac3768545119922c643e88650c9215bc49e8565290a24e244dc7d11136241c4a98c1f1162250a60fc6e3127a33e44988073008601dc1af88cd10ca0a8c1d7829b1ca1254e039807700f2254c4a1886527c64e4c49285c7119a24f415184330536106473149538fa2226c48388b18c82219499c8ff3116123d61ad8ef891bb190498c48d5914a33e4456489d912233e444b43cf8b82254a00dc089017644ea00bc017183e2344043401786f2307c043801b09b20dec00b8129113a44b446e83cf1eae23d446a88d8a25b1364251889ca027191480948e98dc64fd246ec2350d220c5246ac4dd11b9227633b812909124d7431d932280334e8461d4017983e021c45b8c1f010e005400b912d2262235400d92c509b20dec47a8cf90032006c47488f1113a15bca33489d8c8234547c58829268e0a949b88367113944c626c837b11b2235427088f4a25b307c04388d509b20dec60f8087225a23d42bc88e3075e137c46e884d0082010c3e886e710da0844718512d80364b12893c6e527e9442633b864f05664c5a792c3af1dc934562d986a899f3194497e4cb58f024af260fc4d906f6307c47b4c4980a6014431d862d063d3106029804f0b5616841484c1f89b2307c1bc91c511ae13840b688da983f0154029805109b219dc247863b06f20c7a180c30124f5306e06a945a82ef05dc1618f948e531ca491646d78b764672053c0a7051a1b5c60d81a718e1306e1468c7c8daf029c0ce819b19d510c601e853d0a76306a053c28d00ba1c0c1d28f25018a10c436b8c1507a2307c65a8c6b188232e42308cbb033230a464180e722e2029c4ca4c1f99661b5a60ac62b0c6e442424546d788623c9406280bb018e0a3463c8c1f196e09f46518d11189218ac2ce86370b4e18e40e08cf9063e070c0da82f91a2a122436b835708be291c1b3810a886310c479280c7018a32dc05d8c1f051a31e405c83f704fa013c0a985390a760f3c60a8d0584ae021a60acd05189218ac2ce86370b4e480468a848f08ca2352218d1271e4a031405d83f3086232cc60a8c8702a618ac31b81c3091e12b2218c3f3224e3c94062828d017231ac21886071901449e7929127018a0a348968cb318d544b6291851b1a45449e79280c7051a07c463c510987ce47b2792cc0f051a2fec0cf8c06851b0a347928cb323f5415e8a288089e4b415c88c8f24a19f117c08b5057851a32ce1fa8cb299630e4c1e14c01a0ae0452146c0c90c6e18e41468c01009e024c01e8f731962044c65d8191034603ea658cc411976069c91081d3196142c61ed8fb0a0c3) (ReplayFast.packedGroup 6 0x1c741144f5ba7b21492419c3671ece20d477486f70d5a18444194efd806a00ec1fd85b520e63bf27abc4d502dd3cae1b48f8c83eb199494541f383e607d40434f278dbe40fa789c0f125f13c2636c880a9dfb10e48df477981d6057a054c0c5047a1de40544017802e3caa77cc01724253bbe00b8fe09dc3005c90e4213802e084a0b8c01702e12e6600b8b988633005c18c4ed9802e3c22768c01728d939ee00b934c9ceb005c9564e3b802e49c271bc017271d38ce00b8fb29c47005c8e1426b802e09aa70fc0172625387600b8f929c33005c85e441d802e107270bc01725a11dce00b87729b6b005c97b4d9d802e4bfa6c8c0171f5d363600b92ce8573005c15c4d8b802e4b4a694c017201d343e00b8efc9a0b005c9494cf9802e3f620bcc01702f1130e00b84c29963005c7be4ca9802e42e264dc0172215110e00b844298a7005c81840ad802e02b260fc0172065250e00b902c9277005c6874939802e3f7249bc0171da124d600b8f72903f005c40f492f802e3c9a018c0170061021e00b8086925b350c1378e28925750849d7491f802e0fcc7e749178c8a3eaa2bec6970af921c63228870882316d420845f5809a17d22a2c3e30a89244e34d90888b0313cca1b426d8b0209b2486c4dd21bd215632193b08b3f167c42a48f587ea3eda478c5b9258d23b632182ca91d30dac8d1417b89d650c2050c17b0141238e322941a8f1f16ec3c748d989be421a006c12f001923561ec8cb0908b093442248d1847649da2d1c3770b450ba632782e89193193c84c42e78c9e0b9a2a5c64f0a95231632093b491871a6c85a47df8cb21f7a458c64f18a522b60b692da915316dc8d048a786d24b521b6c4dd1dc1040e00b83f704ae3f72055d2b909f24002006c0e70205000e20692990e1e02ac001800d06d922962af889d8aba40d22fac0cb2161025e06d9305245e0a8c04b85f4912f10344264895825e039c232885d23ed151627a8544912337ec1c18e6e91131bdc77482a922b216041a248858b1e163434d843921124e5a339c6730ac121ee035801d1e5921e62e4915490eb15bc79942eb8c9e0baa436c017240d21a6232924890c302f479b485d8e361e7c94e485b8496053416a833c90b30f7c01d80cb027a1bfa42ac14f07de12b433f926b05c211041db4335866a448a245c6770252122a428c01725120964848484d81864932425c037006a34b22c8cb9500330aa4323825d003216441c083169093211c70183811be9211e1c38e74908b0c4c92b4813826a045a3e8c419157112de3bf8fcd0fb220bc25b86c38afe1aba2e5c265051116f600b8d048af3005c78945458276117c24f8c9b1011115600b80511a5102ce06080b2889b0bd490443ad8c823e2497a436d807610341ef906885db064c73442bba57a0844782886882fb191c86241018c961b948214079995207aa03bc35d00eb171c32586e30d7501ce153889a80873eb4020cf5b275d00f61d78c12806720e43ee93cc802f213400b87d111a2151401986450c82227401e88d511ea0ad47ab943b007f0c84021403d802e15143e8889d06d24b54401889111c500ce4268075002e0ad408080330a8a05f401f803d27520a64454403d802e1f44327803d112a1b8ca20403f807e21340808cf900ee01e42f08578807f213403a8017006601cc01f804100ee15a415182bb05360bb401e8e550d1a0b92176c101002e151401f804100860c8449c42bb802e15a42a887d10a8a0aec9d4889485770ad44548569114d05f62a285d1020205f42a285d30ba2005c49a82998dc6511a0bec56911d9040601988f080eb213401980170c9e23442a282ed007a19741b48ff306be22b412e906327520ab442885d328aa10e449b890d216e245a021c36905363b6496c403d802e1f441af8896806700cc00b87d1111100ce2a2865d06d24ce49578033209e208c76b86c722ee170435480170ad23d7455e403391b2413c4158fcb0fba00f401988e2807b005c3278041008615bc2e54033802e1f4444488d10a8a425421c904f105e1bec4118f7510521dbc3dc85c1002e0b1c019865d06d241f49da93fb0d52161c15284b728760c841c4838b05320a548e4845508a60eb409f817d009249a200bc8d10a8a00f4297864502020db4226884510c2005c423865d06d20a9c269885525ca20d496c8f8d183d005e08088450a8a01d4039807700f2005c2de82a310ba204c42483670552505c41a8ee9068a096c36182bb10b51b0e03b807500e601e400b81010b7a21742a2881310920d9ca0b8835007a1134430836d11a2191429786590d85204e080844d269621822dec101089a21841b688d1007a191429785450b7a15a441a885b0cb21b0c87588488d87211415492e509a62152226c03d020211322dec54500ea01cc03b8079002e15a47dc885a86db00f4080836d089b2344a15884a875317442f2436d8202211422681010752234401e854500ea01cc03b8079054621742de801706da21241b3941728b2212a2dec10111a201d403b833d108e0c8c6ce868b1cf9113608083a9007a14fc03b80790af10ea6430816f8b8e23a2080c03d11a2151403a807300ee01e42de886d042205bc22682f1002e15a408083a9126e3ee441c86ed215223221d4c569042201dc03a807300f2005c46885451dde513c4118ed71f72)) (q (ReplayFast.packedGroup 6 0x82417542e58702379a15bcf31056e0b9272bcd051e613926076916a9c3705b426b4e01829221626f8c2571a6135fe9e48b609afb35fc6be4deb9bd60e041c38e009bd739641c18dea9b63095c9714d9b9be2395c1c383851ce136566cd8d949b07365c72482c91c3534de2d985b7279534be01b803b006a34ba69acd351a6d35f66d88d7d0266360a920d3c713f134d60648d349a6f34d406680c51a6d346629d8d188e8f032c024813124e61d1a6cdc387070a366a6bfc1371afd48be14d801aa217442c110853d0c79489e3a78216a17b106445c4ec3a17a3b0a8fec03723f939e673c83831d3d488604492b8a42f032c90b4db1827204dc0978db0a43b30243e44d31809e34c290dcdcf1a7a225c72e4015802a3cb28f0d1e11dd9378e6fa8e051bc6372c7048139242137a617b832e9a7735849598d3c9a6b34d406180cb1a7534d669a80c71bd136566ca8d929caf39241c18e569b2b0e0c6ca4d7f827a04c46bf5219809e033c0435217817a35c2806c24f04aa0baa2f5c3ed201917a62f5857b0bd143967268ded0706396a806c0db201940e68a289728ac317742b0503784ce40dc145411981ce0462806c0152071216607a812a87631c8c42c4007826e452c8068727000e1e5c1d84a119422439266cc72d19b212b290acae506ca2a4a909c29f127148461ef925ca41f4aec8bc88d4a40f031c37a91fb9ffe490a16cc64f05b218f26f1c04d0096378a389c4391f9d00460178d4080133484227800900221c4a60ccebb1a9e10347554a9ba0ce4d2235cc6d90c96199435c86d30b26306235cc6d90c96199454d86b90b26071436851f984860914710400387be000a496c92d1ca92a6e36c864b038a40f42c98a9a8dfb097447d86fd115147de9f386d2a3e70fb42194f8389463e0a8f7c25d0b82515c1a251ed8b6a1f742f146758c9e14e433a918e90db054406f886ca3d309743bb51e5870240928f1c65b09be1b1a777c04f1ddd47761ed9240a3b303ac1f18c74a3a74aec8bc83c4a38f036c3d8c3ed08550b4e2a682d3246618f220fc3df0f62107a8e1c4fb23e546fe0708605244d46d62a68f32a35b039c8f851a588c2039c24e511782a612b2851c697214542a629b854f267600ac10291168ebf0844812875f21513c0e24993ff09be3c0a8d1c4e11da90b1601382c48413082411b51a18b2a1ae28cfc2a9055a27428ceceeb1ff92a0e32e86590cb62a0a8b8c4f103bd456627d8dd8a25b0aa48965145883226226c2c4fb1b5134c606980869a5b361469880cb1a59361606380c31b0944ee0288053062907968e281e503be034404342c5804a0b12898c7e109fd44b61538a4aa247014c1268086a163424497583b72161444e74193511d15442e10282209423284426e84df141d284650d84e1142143965178a2509b62862772c6450c9228d2761cec31d7927364ee836b13992e4e0be8b931dc9437e55f87d18fa22a9286ec2110f55164650689a10b222b42867ce051a7249146ac50c59ae2490c6a550bd89f213dc75b50b9838e06a285bc59b0b264bb285ac22505fb197417e50b1840a153a84cc51327d116068088580a12300b401782c48feb13744c445818fea16045e3460f94a20a9c4f0457f8afe183c2585089a2ae3ccc83442b7856e0872843c439254541fe15483449cf70ffc73d50738cca4a3a03dc07b067941a6159833305d5418e2da84190bd51eae21c83fb075e42a48cf8fdb0fe613d43d5840e9fb70ebc7ed90a8880f174412e829b06ce48dc7be912f1006101a824c3690cba0ab4453912b10461aba822c64905525152821c25304b20baa81ac32105d540ce10682ea9ecb170c7b250318b7e464c81d502d83c207940f6812a808301049ff50178cba0da4a32500f8552226a803c3671ece3bac829500184de480a7f9c13507ba118424f4c75826a31d27f4c0c724993f862c3858327311c4e927840d0e253f7607581609fb314dc326863c9f9f1dfc26e907e9f6f1dfc26e9374980313743bf86c70d921f64872400f85660b9a005c23d001e1c640588009001630027d7c14f24a13e4e07590ce9ddb02ec99b46cb8cba1dfc3ec84dd0d3210e425885870b161b2c40888348eff137441d86c70cb6197426e883b282e3bb47c98f8916e61dfc5368b4f046a04a41bc83150d1a3a8a776c83b105a13747764f9f87ce4a427c9cf9309ba20ec7c4856916e93e4e0b7877f9f261dfc7cf4f939f26137441d941716810d1e30e83469f3f137441d9417105a3e7c36386c90c1615ec355856916f13e7e26e883b0d9220ec41684dd0af63e7c86e86c69f3f137441d8f8916e93e4e27984af09ae3e4c3bfc77f00e93e4e41d877f105a3ebc7db84dd282e10e436487e70b0e12c47c994451f3d3ede26e941716f13ece0898f9a9f5f4fe42bd86b28eff137441d94170efe3ecc7d79113157d3ece26e883b1f121dfc8898faf0ad22af27d7c4f3095e3eae1ae84d69f3f01d455f4f9389e612bc26b8f9f00ea29b27c4c5d328a53df612e85d105364df49734f739fd21c5a73bc3fb236a3f42468c4d906f62342712c10f05d51e2e3c59242813302647964b7787ea10ca468c4dd16ee1374279901111ee0de40948ecd046a177473b83cb1c3e02dc9c846f380961bcc46847658ab63c82165c64704224f7c71282cb070a4de43b24229937a) (ReplayFast.packedGroup 6 0x360e5aa843916ce190486888290f7211442b78aff075e2d82410c4911042360c32090d110521ee455b92ab08a215bc57e83af16ad360e5ae882189ba360c410909b106a30041b38aa49b0710e456088c7160d36065b4836d0ade245e5af8b7d1612245c5b84d6b8672021a6afc4eb252e3872627d0830fc12fde0948a9a86db063c54a833f06ba0d64374836d22ee05d4334816309d6067c94b8cb1203a1a2498b4a95831e2a549ea898e97373bac600498f831e0d7c4c74b878aca2dca54aca95153f10fc334816d09d6357c7b84a95989e2de251dc18f131f2dec5b286bd831e2d6c55f83671802263ca2f89fc86db4b7451d836d173a2e345c3899d141229ec2e086430cba0da435e436da5ba19045bd836d178628ac54a8439202d0db696e8b5b0c8210e41b6865d14d928ee5fb8be917362f5451d8a9f1a330da43654c4f96821b565bd86d518330d9c55f46d596b61b545bd8b65104220d46004a9b86f2461a36acb7b09ba2d922dccaa912d22b7c01e89d685af16e44c542c584ba1f7a140d45f1f11063e16b818f0a6e14e42f084a51e2d063e34585e105ae12947638df10bc20b5c0c784a50cd2192c35b8ec710f61a7c8b5835d0502115c98782c508da11d479c8c4f04ee11cc3e8819303a20d9c7088d471ad636048f042c58bc20b5c0c784a50cd2192c35b8ec710f61a7c8b5835f06ba0a0422b82c503261b5483394731536313c4fc8c19219e35fc3e882cb12f11ade76380dd24a2501213bd3d506be0d7434f92ad03560de435b8276858b4f541af835d0d3e078477b81ab1dfe11bc35b863d04ef346413b82c5080534be73c8e088dab05ac0c2819303921b520c7c2d70bc236c40c744739a5e2c220c7c28105ae178498786e908e63aec6bc8d931b06353c0c7819b2559360e2f092431b061c5c86f8ec71fbe0d6496e905924f6490473e84190646299a6c9c5e10dd20dcc3e88d831a9e362612b87e89b07006c92187171fbe49ec2038d2e88e7067c0c984d7255a11cc21f84eb1a7e0dcc6afc9031cf60d8269dc6270c9e42ca36ac6d51a7534fe21f84c69a77078ca39812916d2262455c91ab14cd12d62d984b48503178416b83f322c909de13b82810b5934d62538578908f014409281d312850b5e16b819f108d34be20c8b68989f36a48628c4f1b8121361ed905690970f6c8e9484785ae069c4234849811e02aa423c2d703262124348868b108e212c0e98f6c90970b5c42481a5108e212c23b80510d221a2c25383f70bc249a40719123010e08e42b991971bc63622423c8490d221a2c42681d3108e2134348868b1092074c92c484d90920b5c0d280510d221a2c25383f70bc249a40719123010e15cc1299197109a364c7388d2e9a670e4c1ec83c69a5f360c6af484985ae064c42448df89f207aa424c2d7034e0694348868b07ee178422b84292396237c27784eb10923eac20c87d116d2101c8a248df88ae069c8e58d35034a35f433492b11a6634bc20c841711be38140f592650e860a7494748499a6a472c7f8884903b234ec426c29b1a7d21264248d95109a36da699cd7d1a6a472c7f8901d09f207ac3a087430e5a3f7c6998d9f1b3134ce4048daf1fd234ca426cd3d109a373a8e5cd4b1b82382473191cb1bb13fc66c48d391b963fc46d94d93826e04f46c94f1f800a18a478f86f50e321e7405888d51ad9472e07591f10e5e3f7c14d9202909b315c404841910993fc64048ff12499467e07591f08007031c00140ab819602aa495c5d112550c061ed8300973307045cc5189826e3bb271bc4eb1c6d183e8cf860e9f2704fc7c944078b6a101a89ec23b227945d60979174823304bc08c421584760852770c04f1dc1168e27685a2a1df16ec8774d9186f23642180c0c70601392e26e8659210136e632c8f7a9a4b517c8c442d78d220b5a239c47308f2077216bc2d70336472a16bce4b032e1a2c69192a30d16498c7088d351c9619a41fb82d71b723494958947303d61d0c7ef8d4f1bbe30649264d258cd211b469292c4a343188c8d052c58d0a4b1216bce5308de193c16b8d250c794b168c182d71e2548be357864127193e9e2778fa68cdf19bc99f4e4ba45e1a2c95181ab0382392a917c68b1af239a49178d4e909b3fc442652b1a11e494c24752ad83b611d40f052a3830a472e345935aa26b306489a4d3fa3960e1c00d8d3ea53b0724872c84921c9496692c8e5aa5330354a3a4fdd8e36490a7b6c8491bd939ce0478fdc9c9739f47348df387023a8a6f5cdeb1c9639cc1c28df287533da47b683a89b7304f40988db8a5270d9c1b48a40a4d70fcc935528f9fbe486a944c3f7095949de32586ba91bb237446b527183220772935c0d50859381669c840d1c093856121823f1c29433e8678e08a4d3144c2144d81826e04c46c04feb8e823fac1b0525d82aa12b26fac0bd018634aa6f2c6650bbe1b4a224cdf51b660bdc6f2439b873611227f5c33f1fd515f6320857ca4b30e0c7264e719ce238f26f1cde31a71495e31186390c6e307a379c1fd0de5002e05f800aa4a301bc2de524581b216f290ec5df259545ae325835f1e2521ee06c887b0b7944ce14d9132a1131994345928a9ce3012c6978d3d1cba39346e7823f2421367e6c483871b3d025604a8f2c9abf37346cb921d1abd396625e84d69bcf42241b042099e42))) (q (q (ReplayFast.packedGroup 6 0x35ae8ac8dca97233b0c5c84d5f9d86383269fcc49127534d61f692fa8127024c1188030983f19ac53c4be987e2448a5c8ce1309ea38225c7d305004e4a9a172cdf705ca37ba5c6d4631ca92e2e074927f0f912dde22d83dd093d2c36349864d232d2b267608dc908c23ac254fc0eb246100ce0199416953711cc5bd4a798c9e463a04ac0db012929de54186c6940f190431f8643140d0b5e2e082d6846708cc1454a3b8ba23dea502c333218e3ccc81549998c9646ba4c7c2a926b1248634e900e922f1064781407f80fe2dda056c111015923fe2d985d1289123062e985c12891211e77486f723dd1b5619d8d6a8d973a346fc84fb1d1117f636585fd09ee13e475946cb9c16383c27a8e068107020c9ee46bd8406510a339d10f0be346ec73940998be202622feceb909f63afa2ebce111d8213dc76240998bfa036c04c45bda6fe4d943a045a58b321684304446d859209bc4a443b995d20d9c5f542818bb24e9a13bc3f32521063e33b8f3c821719a413b86370216240c275828104ee0d741af818f234205bc36c8a3a831f09dc29b810b0502013c028819f0d6a0d7c9d680a70a7a01bc10e805500a612941dc84570d2235f4381803b19a6343470a83d91e3d042e14082770216134c76c410b831e0a0413b846d02de2d0438185370b4a09dc236828123421b64085835f06ba05bc35e45a597ba0ebc592446d834e064c14086b5033e069413b859d0b2a129c33484a50b4a16f42bb846c8b7b18dc31c86310c464ab44238c1e8b4b0a0435a82770b3a3e9c1ae898e86db23fc49083af11810c062068300853f1c0c01d80a7189a01241b6428184ee1694140829e88db37c47778608853f1a2c14f436d826603ac82342bb9f72508c55e429f84ee135c691428189d634fa13bc28127aa09da140c27709d64a5c33488fd06d909de13b835d053e09dc14082bb05264b742eb835908da2e445868b8f140a29dc321836906463c3c355446d85022d5414f827705020d6496e85bd0c82434441487670ade11b22f9c65d06d20a9c462446d94ce26244fc846d16c116f621c82bb053e16f413b828106b2175c81192dd05262a5c516865d06d20c8c91a83890b0620443c345bd853e09dc2eb92dd05022fb454c89bb0c8243dc41487670ade2f841ac8a2f08db0844892429f8502063c5b24277853e17cc33485bd08da192c34f82bb02de069c8b584a7094a37c431e819f032609da2f9c5bd09de0a7c2b482810be62e445868ac9171e2e2c2e99449133117ce2de84ef053e15a414086d48b9b3f3494045bd853e16f40b781930576067c36545bd85020a7c94682bb0b7a2e445868ac9171e0d9c4cc91e90b9a174c3398b8a8b7b0aec14f8281251a16f42f986d50ce7129c25282570ce6364a36acb6915720d9c5b390d110463b5c7c68b628b7b0aec14f86d50502238414f82bb094e12946f88d35248a16f406e856f2692353c70891351af11b560cf81930d974f1425384a51bc50a7e0c78281171a2ba415d8293053e4c3c1af8beb145626dc1b3825d28ba1df47e68761107a40947c68b8717b90a7e5f4930f0da90a0614f835d05010a7e140829f02ea10fc35284eb1b011ade1c18ea2853f1adc140829f0baf175c9aa429f8d6e0a0415d8a9b053e15a496e81e709222a7c26c89170d963bcc7dc942714f1245e2b78916953f05ac25291c52425245e48b8b44853f0a040b584a5094e0aec35b8373255a0a7c6984a9b86e60a0254ac6d9112523f61b98d5e8d6f0aec1408373094e12940b586b71be24ab2140d30f11fa4f5415d8a9511fa2a6c1408ab302de067c25384a51be2064c2b492ad06c62ce459f898315f21fee1fd87fa85030aec54a84a7094a0a040288de285030aec54a88fd02de067c25384a51be2064c956836306be15a454f8a9b03ba13646dc8b59130e0a044fb4a9f95362a542b48dae95372a5447e8d9f05762a5447e8a9b0b8e0a4c25384a5053e0a84043886704ba021c43380210046192c1af887f25d6233c3af8fe29537129c252889f1bc523f654a82bb094e129454f8d83153623f46f1c29f1b270a8404348fd913e23f436189049537129425382bb152a2a7c6c18361053e0a840438051113e0d9c6c990490d862a6c4464d9392323edc4654d8385762a5425384a5053e0a8447b808686db10fc1b08e7b1a7d0aee98782bb0d4a0db421f84eb02fe360694b8cb123050db615d8d8106da0d7459d92dd1672298426e9427106a1bdc1b4877f0fb22d0c2bfc6af0afe1ab21b6c2bb06ba0db42488d8306da0aec6c092dd0ad21b2e36590d110463b5c6c984dd16b23cac5324d93a84e3ee453546cb94de2d741b486cb06b227fa6c0cb4505760d746c04821807a2f3a15dc82127aa0aea692c6990cb241947dc42bb86da20846c98de3057615a41af8b39167e2acc4f98d251305378e6c9836d1042378c15dc35f0ade2bfc5b08ab913f226242e183670575378e6c9836d104215a41af8daf06ce36e45ac8987196a27da6dcc3670872231c60089e328be25ca6d7cab7157a2a9426e85d31b71364e1b688211b26367e1af856f0b21364e5b4836d10420d7c2b78b091dca2dc45af8a011326170c86e482190422a7c6c94d95956641245304d93968a2cec5a18ab316721b0e955836709ba3004a22883509621bdc3614821953e0db42488d811042) (ReplayFast.packedGroup 6 0x3346354095a3be2ffc8ef8d08802b18e414f8015012a23d4040825301363b240c582e68137025414f88f500de188c31586930a321b9400a8639208605c404d8c9106c206c204dc095053e23d4311862b0d261464126823909e6029c60a8c3f07a22ff42184095853e32cc04a80150b4e026c2ce85390a7a053476483331e960a2a04ac0150b3a169c04a81c918b23b841484095812a0a7c00a850f069910c661a8c6c869b30541e88c4701f63be204ac5a7053e32cc04a843103620fd429b853920be109c83880150b3a0d3445e8360869b0d344804095853e025400a48bda0161b52218c015053e146419dc19319e503ee3818537117a23e41d7890a802b0a7c19d829f01f6053429b853907ea096482f84271a52115400a93c30a0a06bc1aac2dd2759005612c814d002903ee14f80fb06770fd4a4388f5060f01f421640fb853e16742d385370a7203ec19d833907ea32cc82f900b1a51005606d83f5002903ee61a8703053e13cc01d85370b2a14e429e91cd01f606ac28284d50a320fd4659825920be109c643845520c2029c6238daf009e300c7a58935212e347a07dc29f01b6473431b84f30c720fd4659825908aa03ec643843120c22ff4183850503b90c1e0ed8ca3126a0c1c1aa4bfd9a0e1c0a14fc29f0c4618ac5fe86930dce476c77c429f97fa0a7c31c85370a7a3034a2182e6981b30a414f84f318e22ff461486230c561a4c373947f1e9249d40884bfd97fa30340c68ca6981b1a3414f8cab17fa347427985390a7a14ac63883331e9632941eacc4b187e32140538d110e0600ec29c853b1f6230343e5845707aa499463d8c3d1fe631da638ce5318961c0c1d28c71217e301c9998c5c99572ff40d18ca78d1a14b2652c4e71c91328e0538c4b18d9321664c823b194d318e638813f19cd2ff614f84f317fa0026688870319ce338c6038009185d31566908c3698530a7c2798bfe984b31ec61291f518a92ff6346852d032213cc346870317fa347a5ffc70319ce30bc8fa8c5c926b1c0c6428929997224a4614429f97fe062c5ff8d0d0dce476c63186e5053e0d548798361021a24d405b8942991332aca4482411911303668887030076303214fcd0d17fe32940d2852519ba1b9c7a48d2d053e03b4273812a9897312c8984c6d8e0600ec9328c7c98c706845ff4c2798da3d8463d4bff9a1a1b9c8ed8ef909e6328c6138ca5290234446318d0d186a1b948a2835517fe012c8ac8d110e0600ec9324c279a221c0c63d8c79184e309260ec04d008e30728acc23f047632228a2c63929020bac1b090eb0355303684b8c0d18f5328e68686e7194a1b946c481a70a4a328c1aa91449a231c0c1ef83e11a2145162ce85a7219f433c1444ca38c7214dc6518d2d1e660bac1b04d2d8c5618e48154ca58d1a3432480c35902e201bc036833c869b18ac31c8171069a2402651c5a725c130d661a920c98c71c0c1468d2d18f631e4613c00917f52ffe3818bff194a328c0048c26981b1c0c01d86ff212e3f7c6888c63112e303289ac7031a36344c61b8009181d343629681a50a5a13cc684c1a7197f1c0c68f83e10e06347c68b8c390012304244cc703074a2262634c703074a347c6348d17197e30e409d80cd190a47f2628c3eb07ae1c0c1d28d1f18d2343461c91a518a1313635a84d6853f029c38185390a76346c6328c9719a231341f08243063a03ac399829f2462115c1ea8d0898db050409f8c6c99575224655513198f604d461e4c3f8096012461f4c85848208f464250ff80e201ac21950e98b8e46a204ec09d01c543762ce859526ce1822867c59d0b4e4f4282ac5d920a942ce1b3946aa1531ccc40950a3890211ec4644ddda1fe45d26a0c5c51a8135ae6b58ddca0cb0f9c8ea4d0787b20f846835047881a11b2428c669090e122402a935f10a13f8e12c8fe2a06719a425190cca02f19a4325927702161a4a7eac37304ca3f52450c59b114116969b385a4a01f15a47c34c9b890e015464d50098e0630dc63291f51a353fc686f836715353f8e094811f0679129e25384a5010d1fde1b4865d0fee469a7d5c4fb23b13e9e1f1849e9f0b49044fe407b80fa01ea7b6c1452301084e0bf82128a03136c20c85009e9f3ee45b94f3da10644c2743ce871d6d07fe3ec81fe918710ec26d88c28b530f6c2d44d499a961ad46a4436f86de382a79cc9f5259a298a795cb5b09c22d3a78fc341171101ce33180729e2f13647c240118c9a0042787c7ed21ce25d251dc65b09c228ea781c36914853bce20389849a4b14c469245a186ce411210cc5a10b560de410c90e906f23f4c706421986f208647064ee58cb61384828423384c608ca76ccc8f20113afe3278ebe9d870acc1754ebf8daa1a4a746c147230139c61b48a48896f08948ab4347a5560d9c25b881b1e9e0d1a711c2a92615086610c8fd29c3b2acc84a8ab68c7f190431f8aca868f0d1c9884e138c5e1a4a109c21302ee0dcc7d082691c192a2e4d592cd1515383620083ff188200c2705c17f238a388a703ce8f1b76117c7494def86d237ba702c56f131537e632190a29bef0a948194def8c864aba6dccfcd105e21f26d7c1e105de07726cfc8911d0105e631b862b0c7205e448d4d939bea02ec6ac4d83898613326c0c397229935f630391f29abf095c9784b919722357a008c0112151)) (q (ReplayFast.packedGroup 6 0x5c63248369054e10e40b89050903f1a7c2e480108f5716d42e189c28e2346747c447038dda3c92379c4871836078a30ac6690c9e1a4c16886148d7f0c6c0ab91228007000c85145ef800617ba35dc0031ed91ad60018e8c85b3000c16c466d8006307a31ec00314f118e600189988133000c04c463780064602318c003206d0b4e00182d28c57000c78940978006025a311c0032211185600193168c13000c7d045ad800623222d3c003247509e6001827885c3000c170459d800647422cac00322fd161600190d88a7b000c8c2453b8006460a078c00301e114e600185ac8a6f000c31e45238cd23afa25bc5c10b7e2602245c8231dae20ac7e58f8d0aaa0d8c25b42cf96ae27dc53289870a5e08441678c1288db0e4c1e34029805200bc1ff881e8863208c76b8f0505750f56824941c87a3202c53243b190fa208c76b8fad27fa197452b827715010db64788ab4869b0934104433b8c4e384a049c04f01250c666c18824851b0a3480b40a38146364a181c0e11af9063e094818e815304cc05442db894a4d7a146c6e5206508ce2ee823285170c0c42d42779ed63eb430583fb0c2a42bc2584221808e481a0d8c64521dd066e31390b080f304fc03c4179806e48420b8c5851fc1043632287aa82170fac45240fb8b8247a2054c23f1bd1029e3228fda80ff00e4379400781c20fcc67c4003800e000c675400780fe029a001c5a70006029c003851700a601c4315859d0c6e445c9008902814f001c02a8051000630c407d8c470b4e014c2ce9200800f042c053868b000e33ca053c003014e146c003859d0c46061c0cc819d173202a494393f702f2160467740a7814e042e0038cea814f001c001810b0206000c0ce81990c7214dc29e80a71e620884086410b800e33ac08586230c561a4c51c80070c72042c00181991e6206748f3810d8c723cc438183a5195e30bc6468c07217e11b4663410b800e33ac3468003000e165431186bb0216061c0cc819d015205e426b410b800613cc0cc819d197d02a6315863102e1001e003807f802e000c1fb81f1222d001e001800701be18ac31183f510da1a4ca4385230865001e0018197000e188c315810d0d26000c3018d8904ae0374085807f0c6202a437492df1df205c60e181bf24ad0436003800301ba05447688257280902a60f88002800f000c0cb80a9000e18e4a4082ea8217067c00140a9800e000c8f3819f032e02a43818cbb19a2325c6898c0f208e30da054c19b0005001e68880030a7214f418c868d07d6418400382c705ba432c16d8f4b18d1001e12c868d00060c642ca8185032e067c9fa836102e23142001c0030d16001a053c68f19e5001e0038cf28137458c151400780061a2c003407f82de0a8a003cd23034a001a00bc4a30215001e00180070a26042c0d3819307e6144c05380158a2609da003c0030d1600540c98006802b167429b85950a723fd41298609273d001e00a80030d16005c29c853b00fe042ca0380070135029e3158631095a19b40a4925681371c0c6408d17193230e46338cd304860ec4916407f802e000c34583f70956140c6f881a70e06320468b8d27184230441ef840d1dbd005e00a80030d16342a00ac6910005002678682a28007002400b809b0006002400a819300fe47aa04dc003002a1c0c29b836d1df1000e00a8009000601fe29c853700fd000e0018ceb0136000c8f58009184e0cea04dc00323d60684804407fa90e01fa003cc1d04fa3282001c0070006002490f4003834a000c0048017a43e001e00486230c5628e434940038012188c31586930d6a000c47a94870012188c31586930c72410c00a836121e21ba2001c6230c56002434981a7290228e40048c270e06026c6448007014e005c63c88990005005e38183a5002e30cc63081b1199a10349168cb70e4e1c44800400780120a2c146809b1a221c0c1d286bf070e30ac6678ccd089e001a04ac6030dd1005e6448d110e060e946198c61000e113c7bf8c828013002400b818b19d600240c680178d1a348c0048095034634740d2814d07ea32cc00b87030076339c62e8c63180e32346578c9f07c209bc02580a8812b002404a818b19d600240c680958012025408691eb035e0b747298c4b06771c0c63e8d1318ca4104607410d8d1a005404a91df067618e42ca86230d76002468e862b0e0618dc29b85390a7a135c1b68c7112360ccc0868f4b128607541ea433b834a002204ac68d012906c664a84fb1925025600481a31a4500263468d230d1a0cec004868d1a4500260d88095001201d400a8428812b00540d880090d6a134c1a6928701290d3600a81b10a7214dc004862b0d6a01fc65983f506be069c269859d0c624a4486e834d00d601ec369830924ad0d3631b8c8721ba13c4245807a836331cc0048cb3001200540d3862b0c6e18e431184d7123616742d385390a7a06c41b083331e96433a0d8c1b1053f01c4035842a812b167404a428d92521c0a145cc250e0506c62ce85a70c720d5c0d88c5902e20214948828a836318ac31881d924ad025681e85811a4d002600a8d11001247ac04a91350e0614dc1b688b501ca315468d4095a012002604a80150012477c63f84bd189a47fa004c0950362064400441b1832602520b8c5a70c720d641778356814f302c5fd40958d1a025204dc28d18f2) (q (ReplayFast.packedGroup 6 0x6c626c84d1219615bc50381b105120aec58a8fbd09ce2e0a15dc4d921d60aea1a1cfb9167d0aee50384310d590a265c48b851616174c32c85bf211506c6865856f140e06c487582d70d56208c76b8f05114a136415d41b1a19615bc50384d909a2135481184e721d61fdc2dc86ab1052208c76b8f0528464f845d48a251c462f4a0b8c27702e21994370417189aa06c45be81b109aa2d0c0d884d514de0d0c0d8827709a213540b8816b21821354268827703620d0c373817102d6165c21c865d204617641b982651f2a09a42b78569054a0cec7a5901f00f60a4414488bd0bf609e426c83f909621f5480289130c8a28ca0b8c6e70cba323c5608b0702e227fc2b48b750ba6414426c8baf120214aa0b8c6e7087219743248171131e13645d7876d0a56438c2128113201d0d0e0d884d109aa2d72167c3671e0506c60d88b4503620b3c13b88210dce134426a8399069a14ac26c83b121360d0c558434d8dce15a42ec8597084e10942b78ebf0daa18bc76885f90c0a043c1a682eb0c62510c0178263080617ba1d8c4d909ce426c49a43998c8212dc37383610c1e1aac41588230f523dd4452852b082a109c2b7839906c64ee479688f102b24c0c58443998c8212dc1cc8ab1079e26021ccc64107f6103c4c983af079e2bca0d8c2cf1042365413b85d90dce13540d8856907320d8c379852b084e10942b78ebf0daa18bc7688605021e0d3417586bd05110e6637385690c821bcc2958427084a15bc29182d7212a1aa45a641b186c2190445a83fb0b7e3e2c2b783ad105620a441181590f521ee478281b113162aec7fe8a68859f208426883b104ee1b9c26885e9059e15a44a983990a56109c212852311e90e664a984d90731254e1b38e70873319041cc42cf89a217a432087f704ee1aac41488230ece15bc16749359562297c4358b168de7136427386f29203109c2128522916b25cc552937b14a5208645a827702d61b9c26884d50fee20842b790c11f2a281c19d86ab00f620a441188bd0ece3b5c26c82cf284e29d2410cb21171226cc8608a250ade208245ac2770dce135445a8505084e22f2478d38703bd22f60b588bc916b22d413b86e70a563e0c2b784d911e2425484d90810cba295a478c16b2182281ca1e8b36916b09dc0b586e709aa2d1445a8505084e22f61b983531f2a077c69d862f1e3a3b4245ac6e70a56229626c890090ab0c8c42a439987321fde2e085bf12ed0e6685d86a907311bce54190808733197454642779e4e09da18fc531073109de26a827716f2135413b8b0709aa09dc18f8b7d1582101c4c8431f84ee134426a831f17b21bcc8758a908de72f540b590c113624b34511431f84ee13545bc90eb02d609dc26884d516fa174418f8f9521821fdc3798b068fef18ec31782a509ce12240898a6f0fee0c8c4ff46f3975e3b543ec883b274a509c543431f82d629f4860899f259a282a13bc277063e13445ad431f84ee134418f88f10de620cc40ac4e7102a18ec33b812906f24ee445248338ba222f49d788231dae20ac3ee85b3156e0de441983671f1a1ddc9c48ba29067174432d88328de72b945908b891e3e22d45d484e70de614aa45ac641275e20a486588b5144a4e2c5e948f1a1d60c7e13b831e91934b6452445e994ea412456343b195ca2e245498365055a3f144d9431f89a22d7c18f86410762254c52c43b19f16208c76b92d914c90c7e53a92d9106a1bdc4644277876209dc5bd8b0516820c7c8cd9410863f42545a74277876223c413b8af9212a0de457d84e7102a04a433b93b90c760c7c1188c9a84ef23c42e885b30bd20ec41fd892504ee19047c59411105605643ee8379262a2ad41b391951a2a096c7e18b4c84ef09dc26c85d1124a0de49dc8935166d23c64788b088de70de409486f291e317a41d88b4511e20de4a088159262a07847c5882916a651ec561852b2196306c5008ecd05524d5a49ac815025219dc31d88a5888608c418f45e9a1d60ec626884d50762141c2f488a5126a520a452c4d509a20ec428385e9114a36544a1c91b1486246c2e8836701f6256248dc64112a52296a3d83b08bd305ac2f494831682430453685f313f917a60b590230b6651ec2e885e90872190484a93af1052208c76b837302ee3e5413493b9234e298c5298f3b07f636d44528a6a8bd305ac86089f313064b3453043b1876217a448d893594da24a68248abe92372bd45ce8aa10c820d9415683cf138517a61d8816b1f2a430419d90ab214e01ec6fe842d0a563e0c26c8b81232612c21d8c4d1076217a46ca8641275e208c76b891b25b2294a48dc641275e20ac3ee85b304ee13642958415279921de52a9049154d17a626883b10b66246c21c86410bd22ac452f83651e220ab48648877162e20142c48f83082a178a2f4c64121364ebc26c882b0a561f7420a892912be0a6c2f44929882a4ebc4118f0510561f742d98ac31f7e16242f1491b8b662b4453f890b8d5e208c78288fb13410ec60b583731f2a430419d825921da01ec6fe845527b2077c7c184d907622d14480d09b161123e6405850706f523d65328b4710d62ada174c35905d123c626c909a91931fb44cb48bd8c1619044198ac6916b1594a158bce914b3b5c29886591f1a1fe4802836304b6436a44cced50fb220eca0b485b98ae34f2412c211014d) (ReplayFast.packedGroup 6 0x8e403e808503ce25dc69e898f1ac2265c73183db24ce24c46db4997810a01f411c890b1cbe25dc69e898f1ac20184948498f827a018445e83db0441257e0f3895e92ef39a40f3890b12bf0c840d39028926b39a449a8e5f0322257c4bac85b1bd9257e69e89751cd607444af49759b6e11944af81cd1ac2490c38c8731235a06346cc495f83ce242c19090e4926b242c190885b253924c60e990e4925b39a40d38e54925306246e7491b80c2471a485c2591c9922f62158e6291430694734480f8cd21a4c76d880e90b739540cf8e688e8f11bc170406180c239a2233c3f52245018603081f11bd9018626a80611b6e13cc23381c71b9e1d1c6cc813701d2216c0d38d3d0186022c8e481eb058e3faa42dc0611b6e119c424c1d317191d1e0308db708ce074c310c1a51719119e0f380611b6e01446b084671b9e18840d287471cc6141428981e102e20c248144747834634f40308db71ca6069404787470a0639ac055813d003622f472647479a7a13cc732813f23864ccc450892c8c4335842338dcf017a13cc6cc81371e6d119e0308db7032607245c64463826e2122030c1f11cd2118c73185131cca1414735845f1bda04c427984671b32039c8d6872d0e8207ac0308c7488cf06340d1885b1b9d118e2318e69034634f423181f11bda032c0988e6909e607ac3a087430e5a3f7c310924f1cba494c72f87471cd621a423347479cd206342818dcf153e3992310ce690116119e0c68dce88c707c46f680cb1cd204c42798cc1197a366407384631a7a07ac7a187410e863ffc396872323e24824006843705e2198c15386490e0e1edc9218d61009e05c4248845107be103431044639b32039c0f88ded019639a42798cc1197a246c73285031cd624a48be91c90e824924434922b1e863ffc23184671cbe0a9c32483e90e0e1edc228874704720c9472681552432242a494c9291cd1246e0f88ded1cd213cc48d89298322373a48dc4911b32039c06592491e86115c23088dd27e5242e8878d609203494c72e48f583422e32478d2531cbd237683c8e5e917b0b7c49648b599b21d02452c0cb017a398c7778d609143103488d8e5c91030a1471e431d87c60f6c1ef8e651cbe39742389078820f039c18e82c9020d21de12c892e90bb36146d548339aa234e427b8d4c8adb193c70c8ca906c615b2413c5c70db64e4a2a9c4350aa5208613d90288d57281c355481589ce1a142ba85770ad2128c37381f30a56209c69446858946139c34247f791e6222c46d889f11ba234a3c0c06103d51db607582f90229088601a82208de73a2c74984f91bf51b866ae82f71aa91afe0b885268d7b1b7494545c19bba2022138c5c1209e4afc138468580a24082318d25325621294243460f834a0baa2fcc4e70bf2136430784e709d62d52307c36727561b2441a8f8116763b5457f45fb8b6e0a6c3ee85e48bf3139c2778b688bdf128c0f888148b7304a48c34599887e39ec7b8457b853625ca291c2a70a45100e97484028a471a6444d92cd1315100e55285b90af6148c57d85ef08060d7c03a82c70cb62c744be84e104ba1b1c41b88350f721f0477488fb068a18441d885e91649100e2f7857b06be148c269915510f216642e3840309b238aa201c97d15f610dc32d8b2b0c8a187c152852f2656297436388351dd21ff40ac84cd0806132a2f7c57b06be01d458945e98dca4f8a2dccafb0cb6148c7b488390fba3ddc4b9457b8a462bec32d857b0b7227bc7b488390fba3ddc4a445b98af6148c57d865b02de15a426a84d313da27944f489e70ba63e344a4877f275220d412e87bd0f863ba41d88611068915ee2918afb208a196c15485b90c3e10ec58584d302de25d42bd8b1325922c3a2dcd0450c8e2c3c2bdc9750aca51743c08b108adb0564389452386ce4ba4552410186ba040225bc3230c8648d41c4857b21261e1a144d26b27b20a22229c6d903e910c621c84dd1e79104e32c940c880718b450241af89a244640d743f98566432c4409288879f3f2425843b189b610ec7cd84932662114a1cccb5b08322bf215dc65b1ea6138421d8ef0823b030442e40e381c609dc28a8503023a134487584a909461244209837905760e645af8b450c8210e49d788290f7211445849411075e05645b885731b210e662e8883307322be44928b368733190484a8439156a2bec73b836702b234546c8856d16990aee5bd8f2b18323a9208ec0e304ee140c08e82bb02ee4d0208ecf2709a2038c13b84a3023a16cc1cc83b1079e242c56843cf89460ec45618365055a19041e7886513510ec62e8891b0bd221dc492904915890e6653884a30ba20e6432093af10463b5c531865b212a254c7b4439994aa29d44928a72823b128c08e839915ea2e744328bbe873324a408ecaa114f62a1452e8a8f0c8224c2071c569023a12a407184ab1bc506c66a191891b41038e08e81b10a261b9c45092e10dce047428984ab03623b44348856f0d4e038c1cc902881c719ac3539029034a0d840d382b305d6038c79981d306350e660d28de6869b423c7ec42bb82d60dcc0ef42898c6e07720d8c11d095612a46f1811d0a0612ac25185130dce165c342867b1da218dc98e80b524e10476373817110161b9c0b881b10a56109c212893b1da21b9c0d8852b0c0a0cec21284270cd640a40d2811d0d7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87c6b640a98152086e163802100de4eb46a982c90436356a054c2f305f601446aa80531aba0bcc18a877501510c5602a8d6f1ae20f6c02980510dc221046aa84651af611846ba8d5d047e04cc00285f51f623564286888f0836221a17dcd7100aa35bc028805306420c546aa84651af6357411f81330cd602a418d8775056620fc2fa81c51ab10bce02a8d6f00a235542308d7500e201b422b84651a0235ea177c0531aba07f40288d550dc20bbc6a993ad058e48a43a6875508950bbe1648119a2020462176c23f05ee241a143c6911ae907ee00b8f0c82f30b7c7134155a2f6443a0a6c55922c102be39b872d0f9e1d043c0849e80c302bc6b0814d1cc603540309366829b24b40a68fdf02aa39941768db710b637b40bc8dcf24363eac22b846111b905e60aa8e6507c6216c6f684fb125a34f406182ed1b6e02bc6b081cf1cd6117c03c414d85da36dc42d8ded0e5e05340bc8809233e24a46cc417985da36dc3a181551cca216c6f68131015e358403084611cbe3e7c73180cb24dd05363a1885b1bda34f4061814d02aa399442d8ded05da36dc09880af1ac207ac87284f703b239aa0a6c85b1bda34f4061872f0e86055473282ed1b6e04c40578d6102f207ac27b8e6b039e07646e78e5b171a170404582f106ca33540a6415590b637b41768db7026202bc6b0828702aa398c27c8e691cd6073c0ec8dcf1cb603ac177872f022a07ec69e808b171a0d940d2814d8ef2053439e42ef9cd20bbc0d182ef1fbe02bc6b0828710b637b40aa8e6309f239ac0ec8e5b039e0184661921b07060c72177c73b0e463f7c1768db7015e3584143885b1bda055473184f91cd6073c6e780eb092236648a587c90c9207ec69e808b1fd2225c783816083f7216c6f680af1ac20a1c0aa8e6309f239ac0ec8e69034e2e320aac85b015e35840bc8eef029e055472690e51b3202bc6b0806103b239ac7cf82ed1b6e05e472f8465101244e439a82c705921d6c7108e27043638f40fd844a850f0bb46db80af1ac205e41438e631dde053c0aa8d991c9a0bbc22692091cb60bdc44042ef90b637b439687411caa0bcc06182ef1a790bce1768db710b645f46f6428790b637b41768db70262032c1438d990ace0bb46db82871b32216c6f680cb015e358417d81cd1cb60e0c726815505e639ac098806108ca397c0f583e911690bee1798e6b05da36dc1438d9910b637b406580611b9e472491588692492397c22b83e924ba0c8c72642f390b637b40578d6103b2396c1c186911c990a1e42d8ded01960bb46db8131015e35840308cc3050e39ac0e781d91cb60e0c726859f03d61d0c7ef88f524350a1e0578d6110b637b41798dcf039a0a1a179c14f10b637b41768db7026201841798d3d18ae4ccc22b840d1f5e3972179c2ed1b6e02bc6b0885b1bda05e406792191c760fbc72f8e5d08ca49f48b4919e85db02bc6b0885b03a60bb46cc8e690c4237b2176c0af1ac20754735885b1bda018407e82ed0196030c7318d3d12360bcc73293f309ee2cea179c85b1bda05e40a488a485db0bb40578d6110b637b409b81d51cd6074c0bc81eb21ca13dc27c81471cca3bbc73142ed90b637b409b80fd015e35840ea8e6b038e373c3a187450e46400c8a582ed1cca4fcc27b8b7711e10bb60578d61038e216c6f68fdf02f201840a48eef1cc60bb400b84ad07de486c177c1a71cd10bb642d8ded015e21246b040af815e373c1768e54850f062c5c6414d90b637b46cc813700c21c94398914b265e467c2e08493058e0c8c22b82f11cca39340aa8dfd095902be0ac885b1bda02bc6608cbd137a1c6438b87250e621cec143822505de36dc0ed8131233e17041b18663029a36648a5932f210e39ca0a6c14d1c9a216c6f689bd0e2e0a1c72a846923f238841778db70e321cc42e082f3233e198c0ac80af03b60d8c0ee84d901d604c439d808f017a011c4308e7302be0c8c21d82fa88d30b8c71342fb88ae1d4403080390ffe18a41a284970ef639943e08faf08d20f6472e414d90b637b44de87190e620bbc6db85c105e20532177c8a1050e216c6f689bd0e321c946cc8137265e0b1c17790e5028e491a177c85b1bda26f46cc81370e321c9499782c7050e05e418882ef1c9a48b47108f450aca3c82143c85b1bda26f438b873b0e321c9404780af02f238f4143837f06f222846cc813701d24cbc4308161058e395417d8db703ae0bbc7358e4d09b613dc26e83231cca005c54442fb90b637b46cc81370e321c9499787170e7603a48a5864902c210e43988cc1197a482417d8811213d05360a682dd1ca922864508e54917b0bdc2e0414d829a05e419e48118e2e1cec38c872510b637b46608cbd1b3204dc074914b265e48b40af8161087220441b293088b8304c4888431d8b3e39320bcc1790639159e7fc91ac830b0b1c2e0417982f2373c0c28e54863b05e46e7890b06420bb481441799262242c03e808500c2216c6f6813d126a34f40bc8e6b063a3e7c73184f926661034480431d9bda022c0308d61015622f20bcc31d02f239a218ec9351a7a216c6f68931047201847cf81d51cc636dc18e926682f3216c6f689351a7a242c09e89310642001481481a51b3208e403e808500c210ac73181791cba0f942b38f46926b242c42d8ded12be39a2498c975126a373c72f890b0642) (ReplayFast.packedGroup 6 0x22405d80e7025e119488e80b0804701040b58022801705ac44f92f302da056400e800b0326014c26a807521fd014e1b18041003a015402880530776144c24382fb03f9014e48c904906f22232005c00b00a63f3441780410726246487388be80a70a7c00e400ba5e60d8c020801d00d6014c027805100e20cf405183bb214201bc2028e431b8e35dc70781310016399c3038432880b010426e88e080df4284020801d0ca601bc26e905310e501be029804f00a201bc7218dc71aee383c098800b1cce181497843bb86c60d1c491871312090cf63fe8856814713cc19e804f00a2028c7088dc9017a04c42de4393868e23ca19ec041003a0154028851f090e0bec3fe885285f7196c40041fd868e243a020c04109fe0082020c021207e0102021ce3f05ee39ba020c021008213549f1906710fe24cc681886704223d5c433806b00de24fc15188cc8083007401080430a16141427380411221010e4a381fd1212008402780510086077448e81592822233a14fc06b00e205bc21641fd83e20082048c5bb05f5010602a80511591008614f801d8082008400e806b00de0a8c030829b109d0116272804280430cf401087f111ee310485b860900470d9c44f4021867a1fc447b833d0bc2010402a8023009e01c40518e9f1d360f6c0108da5072607f41db8e9680430244163833d00823a7c02a8e9b07b6013c05180c100a639040288dbf00421784036806b008a01bc0388037112a04bc0068ea50e421c9c7ff87a11f62443c2118421047637544868ea327da12f42b7891481230cf40208e9f004217842b780908727030421087ad0f5e3ffc7ef910f24f637540c48d468123008c0388d031c5a02441dd8e968123014c720823b0072015474d804f014601446df8045072602449d68da483fb103475181a31a8d02461ed80c1025e332c03485a90c821e8c7c783c480430cf42f0804100da01540298045003e008c027805100e2028c47985c727261fc401081111a060eec6c7841b1b7e3a7c7208e9b1b4a38b474b80c107b6039c09781fd04760e4c38280690dfe16a437787a3080a0ebc2058091078a4ddc499441b91e61fc42e38c410c12227c1b388f6867b0cf426c928d11ee106c47084dd09be167a20dc4d9251a23dc40a88d709c2010c46d433d867a0dfc47b4021a7260084011865125d50cf62b4833d10721bb42b788e511723bec469433d9f7223aa020c0410836156419e86a70dd215a426c88eb11ee3ee441a86f710621fb470245859dce3ee43e988a2867b010427686dd00821b3c2ac86a7083601b403784ef0c1e161417885d506791616020841b0ab21b3c36e84ef0c1e1a0c36685db00d6014403888ef1116236c47588d70b66461c69f85850a62197c21d886f1bf2227a307d13b111644ec35385db11de236c47088eb11ae19842b0886f0bab4c943fb4561a2b6190c15388c28ab315644798561003b008c010801d003e519a2b0c41b11c21b6485e85608acf200c9e745618082136447b88b9109e17442038f65113e200c9a58ed71f3a222a2acc6e311e5106e020841b09fe1b942ac84d909ca24642e9865911963dec482455989b23ee441a86f70ba913fe36f8558883715844754371a46e200c7bb404180821b7c02788e10ace23cc020806d00a201c498788d70c2a0dc444f84ff11b605b446984ad1172124c75a8d731bb6370c20d867289ff0154028860f02b212cc3ed87d91eea3f3441687e10c424bcc0f381871d5e13fa310c36310350dc600f804f06ee05ac1b8902c8c2b23cc26d88db02da168c46991c5113e0df4432888a8c1f0dfc8e240418ace0102021c04f00a207c49eb4041803e0074010802311ee23cc02088e10086236c30786e728cd183e46993bb11ae196c32085d10b6650b444f8fa3109e0d8c9b0404380aa23dc02880432536235a021d09511a5010647988f70082010c46945d58fda213a021c04f00a2010c46b909511b2236c0f393d6808715a494b88eb1c96236a020c8f311ee23bc46986410086010426e859f91ae4a5c46d40438ba21904a0980411046010c46b8ed70cae1974364890311160d8c62445678ace1b6447b45618cce15822b3c6e500aa014446988e10dc623bc34584870ace124c46b456780aa014424388d709be42f475a4559868224222a6c05500a617549544497a11211a633286d92199070688c81c1039a06a222fc3652321112e3278d050a6d0ef620c8f6486ab09746dc8344863b183c17343158c924d120c1cdff0306351217dc43907f641d2179c4dd0fae20e445b84b085df09dc29242ed80c23cd46f04287802e185210dc5df06ea4fda0c5c3e90a06454a08cc54d24660b62054c0ed02564a943a340a39ace028c0cf8d788147359c0518d631846356408c80a906aa354a08cc06f1bea032490b809700c102a60288d5501ce00dc098811905e2451c9988115058e02a439941198146358c02a8d6f00a23554036806f067a0b1c89c8461050d02a60518d6300a6357401080a90d2208ec6ba8d5b089e0bca054c0551ade01446aa812f0146358c0028fb107ba0a1a051c05300a2355437080a90436028c08c8d5281470bec6958035015201546b78023062a028c0c583d91ada45341de8d5b0a7e0bba0c5c0a900a601446ae8d5502660bb40758d570316359a18ac1991af10bee0d08d6685e7)) (q (ReplayFast.packedGroup 6 0x37406c8c6f180a13ec206841e80c7018c12486e1193a0c2c66290d30486389c64546e1849208fc16fc691198909260318c2d006e052417880570a6a14c41248c9d009608b43aa874105be31bc09486e1182e02f437a83d7095a13cc02b937e8dc304a416f8c6f05e214d42988249193a08b43aa87410eae012c0318c2d006e052402b8533038e316c07486ef0116301406781d303aa335c676805d19c20fcc256806b0a3e22421c0c3f3229d0c069488c1685bf0bc429a85310492327411687570096018c61680370a6606cc62d80e905be1bba124c30b0622331466b830118de06cc62d81490a6614c41c08cad01ba092471d84870376337c670884b182d1b5e1c08cac86030c4466b830b02830e0c6624133819603246708cad0492121a096c21f005e4532085c23d020632b2031c10b00c61b54637410b80b633140a48bf90472091411f8243195a32746458487061e0c4c729811907ee0b646708cdb009e34c423780d91e1a305c0858c0509e60c0466f40639ca6016c66282f10a6a14c40318755045a327418880658706335a031c05b001e33140a480570e820e1c1c18cad19ae093c24381d719c233b402ec0cb11bd016e184830b22ae394a02bc5350a62018c02b8c6f026e04f40988c2d198a310c02e82f10616394c64e913f00b5017602b8c6f0262310c09b8c2d027a331409f8ce5025a2fe4054405780ae06cc621812f030230b202bc05700ba01942998c5b0dae33140a08139026633946168c431c9206ec22b8477182e055466f46d78daa30b409d869119c90b7e04781b58376305a02dc5350a5e016a02bc05719ca04ec36b405b858e0b7c38940578dc2310c0998cc5025e30b4178805b00ae14d429981b5193a092c2108181032a0fbc1f98c5b180a336c67080eb01161c2c92741b5825e30b402d805700c614d42998531045a1d5c3ac87190e0a305c0da8c5b01d61bbc39ec08b0e6b06546024705825e30b4382808f0e3b060462d4713842e322a382c05d01611b86178805d00c614d429881b30376316c60b808f0dc23274116871d01611b861858cc502721b5e61686d5833233a2366c5350a6208aa151d00d05451afe2e88b7c8d2b03fc5ca45dda0ce262a1e5d40504924802196c32d03d20e2a043c17f010d0eee2ee82351d9a514414883cb016e0eea235d265027e04c42354683856a1582177c4a305dd19d633a8ecd28a20e7c9614657a21a085a271c4470061117614d8b7a872b1bc490242ab8d0a2e7a07fcb090d062804323852f0d360fec5a284391dfa0ebc3c78ea91df61b5c80987eb0fe610647ba87bd2606238c04580ff2856138c22d845d072a1c1c15482ab27de249c4a281011165138e5a28a010d0610e475490130c8e0fec36b841907c63bec3f987bd0cae127c27187c48d0728043418695173e31144d046958d0614fc342d2e90b211a0e3418b0880ab1b8c0b7807500aa06949f8468388722804323852f0d360fec3c78ea91df6404c36b87eb0fe60f8c27a8f750f7a4c0c4718657011603fc34187cb0e7e127c22e948f02bd1a0e06387a10845195e21c83af11c604ec22840918a4e14a424884150121195612e82a9075e3c943af8b930fd60e049bc45798ba20fec2bc82f28c2b0d8c7e741f583ea1b6456085df06fe41cc9fb84d90c2a2ada310c5090a0605c230ad09b1565183e99487bb11c5181e2018b268c0b0de453f40338b6a137420c80328bdf1374771877e8bb7096422a45d58d3e18f499090d28b7b19dc31e45a989ba2d6a2cfc4f328d22f5c26d8bbe8b33100c599417b82da05ea202c359080916161ad8f3e80db193c15a806d28710dc62e883708af310648f6427184ba09c22b6d04912b514760a484868a33083445445158a0e146428e851505dd112e28480e281e303c48e0400b8016112a177c00b05dd1586005856c8ab3002c35f454d801617ba288c00b0b3109de005827682e3002c0b840e38016038a014c00b0051001e00580068a17002c75f4505801621b2253c00b094d0c66005831889ff002c36a44c38016378a25ec00b1cad07ce00581f2896b002c7f344878016247a081c00b0205110e0058cf68867002c768442d801639ea210c00b1ce9107600586548837002c71b4405801638ca135c00b04d50eee0058e1e8727002c70c433d8016107217dc00b1c2d0ae60058772853f002c6c841fd801636320dbc00b0571061e0058d8a8307002c67c40ad801615e2051c00b0985021e0058cb080e3002c7da406f8016110a036c00b18a501ae005893a80a7002c49c4051801624da018c00b0061013e0058086808b01440229139009d014642e8d86809f36cc27d8dc0808b36ac89c8dc48083198c2b04021a076106434a401f89be4ffc7a7401d989e13f2005c00b11ae1a14010400b8042007400581f127890076010801d0a0a1444287804500160104027805111a6236c84a81db11e60d8c9f19067003e014a022c045004101560b7819f00e9014e44f886f109e0c5c472401f80da01ac00f835d27c602b2005c01d0016014c282850f03a205ac44f804106ce3a8a029c16b02da002c26c81590082014c02a88a31dce246202ac4d9072622bc25a87d30b0a22aca138abd0a9a220a029c01d21fe008e0b7819300e9002e00581e70302061c01181b700aa013c02881831b463a846de8e991ad2) (ReplayFast.packedGroup 6 0x55466f848308fa167416c82d519163314121865680cb127c66f87c50f3a11b2025cc6f0002336c01d806300ae0524025885918b6019467681d5182e011c05e808f044101960a48063009631bc0008cdb00ca496c66f406580ae14cc29883d919d20e04670805d24161d02025cc6f0002336c298845708ea11dc6768cdf07b211b43ce8741009633a202cc00119b60f64298846d0f1a31bc0e3828f182d012e02b81eb00ba02e484c8ce080030194656800119da06fc0eb804b18dd000608c800119c2016467284f507c6015c299929f08b61e743e2849e80b30194656806317f205240388c6f00b2316c0698c2d0152085202cc00119c2018c29980f51c02071c02c8457182e337c92591790165034e0388c6f00ca32b4069808f0285034e074807118de00dc0008ce100ae14d429980d3182e0754676805d0e821bac0268119a4a6337a069c00119c201946568463045901c60008ce100c614d42998531036606ec62d8c171096011c0478cdf0166016438b80e501da1bbc01b8c2c8003000401ccce5005f1a2c678400180e231bc0328cad00c62fe41158001193a081c66f802f045e09141208cc5191608042a5876505a500be5fc8531006e00e447380d3185a322c2ad802f0232087a117c04d0192015c29985310dea1e741e3845b045b33b40eb804a81a700e40694207872e4a542a38206800308f4000422b80ca32b40388c6f0192018c02b8bf900ce0f7466f839722924a542a38ced09ee081c64e86cd0eaa4cd2103d1cf0aba081c1ce8538842b0e1c66240018192015c0008143982e074c025c38519ad000602585350a6208ac3aa87590dea1c6400080b081c3023c375407187da343c06f81b318b608e40a28065195a14d429881bb182e02fc88787190eb208ac5f48c9c80cb01940388c6f028a02b2038c0650126331403180711c9230b40708ce50a3a380411c824f18b6085464540e180ca018c0f38ce9092205c4421407180ca024c66280e119ca01c4279830319e103860a480ac81270954070407180ca01c422b80930286015c24f4143985a019402b8bf900ce0f7466f83970a8e360464582170e9e1d0c9bf8d3504f2305a049c49100ca01c461684570f9a1f143a9879d0126019c1ee8142812730b40f385330a62024c1e3805f0287337c10b839701a745346454071828602b2032c0d300e2019422b8c6f19c2339427d83e30196024e672807918dd01960328c17008e018c7248c2d006e034c6378ce100e2339427d83e30196024c662805722de015c3148243047e322c8da8c9c80cb034c6378093198a09fc03242218a6a14cc09580e50dd64cd2038cce100c62fe40a483ef04ae37c40388c1701b23014110853d02550886299845708ee337c910917924950856394821681a703740a283f104ae013a049c147096a338402b80dd01a603646378c17180a085467283e30126088210ac08900ae14cc29880ab19da072c23a8c5b109606d683c8cde8127019c06c8c0501a6305c04480dd18de338427d8093231230b2049c06317f214cc2988e4908ae394c32782d50b3a337c1e391792571018e02b806319ca024c64e8249028e08bc66d81b5047208f46568071015a037406980d919c231bc60b8c0509f63bb20dac23b185a00dc1178cdb0492024c64e804b00c6339417880570a6a14c4116875b042a09441238cad01c233841f181b50e0103861f680e108a9091e124821504a20bc429a8531012632741168755047630b401b822f19b60c2466b804b00c6339402b92a119c20fb4687838518dd085617885350a62024c64e822d0eae1d3c1178cdb0492051c0318ce50a5e322c10a824707c633840568259195a17ac1378c04848f0bc429a853101263274116824904761d6c6168037045e336c0a3804b00ae1c0405c84b4847709240498c9d05e214d4298852f01da394c8b682c7191608ec8a0422f8492024c64e822f185a03b4123823b22da322a117c06319ca0f840498c9d05e214d429881210f321d6c1174249812632740318ce505e214d42988cc5047e08b43ab8793049230b41268cdb05930f84090424d998a024c64e823f05e214d4298822d0eae1d3c1248c2d042e322c869812c842f14d429782c9042d09266628093193a08fc5fc824719b6394c007866b0231091e17885350a62024c64e822d0eaa012c0318ce500ae00ec1f086f519d206640d18c6f024f030c60241218a6614bc22783b481270c4466b830b198a1b5c1978127024202b4670824708fa110466f82490182031c60b80931809091e0318ce5065e04840568ce107c6115c123824d0622335c1858cc506260c3c5fc85350a6614c429785bd0a6e394c2af8c2d19160b2410b874d0f3a0f1c66f8383125e0374637432f848e0c2c6628313061e0bc402b8bf90a6a14bc20f85370c7a157c7298c8b185a0b2410b874f0ee20cba20fc313061e2fe4312841f0492337c1f5889c883f107c67081b5819603040da8c6e883f09341fa8d0f18de02f413e8c168493018c67283dd009a091c1858cc500ae14d4297824919b646d40078c8b1ca600e461686ff0592489a124c06319ca0f7402682f100ae14cc297803b244a01a43ba8783076a113c1978cff1859091e1858cc50486322c1228cad236a336c02f830f00c63394100824d048e08740a185710a6614bc056804f19c2))) (q (q (ReplayFast.packedGroup 6 0xe6017803b000e336c0008c4319ca018c674922319be0f7401c81990f4631bc39b919f009500ee01d8013806e00d40098c2c807733840388c6f0196001c66d80011886015c299803b19da13e40f587410f3a477408c403b808e073c01d4047807633840008c43182e011c61680e700d20224602819119d100ee62d80b30116301406887230e7601c46378001188633840038cdb007633941f7858b0c1a186467481a324a630b466f914b07b60164228805f08ca1edc6768f751e0a140c258925d01e633141c1861a81a301c46378001188603ac67080cb007633940038cdb0092015c39791f10b82115c83c8cf119be1a3c1ed8cc5064e1bfa059c07118de000462180eb009214d429986ef0de21d0c397873f0b8201c46378001188603ac67080570b1618642c6805d02be05847df8f01096101c60038cdb007633941f78ce10002310c02480570a6a14cc0a9807118b603ac0598c05006a031c04586ef01a6305c068804f04721bfc1ed811881a7000462180eb00d102ce0ce8ce880e3001c66d803b19ca0fbc0008c4300e2115c88b850d19da119408c40718002310c0038cdb030230b4670811900b314cc298884c807700ec6378ce100b230b40008c4300e203ac38e407199c200ec6378059185a018c03881810e7a316a038c0011886012429a853310261cbc37780350e6901a60608001188601240384059800e336c0008c4300b201a2038c5350a66412a034c06919da000462180e7006e012429a853310121cbc3778ce9033a3014044808b182e073c62d406980021514621406580ae317a031c00719b60004621805988ae11840da403b99c213ec06583e3000e336c0008c4300ae07ac3a0879d023200e6299853108c20f1a003c5330a5e001c0178ce507c20b241d98c2d007200bc672800719d20b246168001188614c40c68c5b01d60664637805919be00ec279817105e2068c093922a80b348c48b480588077001c0178ce5059230b42998ce90002310c0c68c5b01d600ec02485351f3e419460b8c05011e1bbc664405f8002310c06585330a62115c82b924919be13e42388cec8097063462d403999c21034009cc05034633a2003c7990f221e0c3ad8fff0e56001c1eb806707c20f7c6728ce1002630b401c80d501b6305c9218c0480271cb400940398002310c29a8531029e110c8918cc528c23272009c00118864824006832305bd001e0098c6f0f221cb40008c430072339402f8c2d029e018c06480cb0266012c6568ce1193a316c00388bd1989018e01d8783007233940008c430092015c034806300ca32b2031c0011886012402b8783007601a411c803919ca017c616814f090e33840318c1707ee34c2031c03919ca017c616814f0f2a1c3c3c8879d007601c466f806301b21d2460240718a6614c41e2405f80761e0c01c8ce50f221cb43ce80011886012402b85350a6614c407386eb00be01a40388065182e32b40448c0501b202cc662818307d20f1466f40b38002310c11f844d193a09ec66b405f802631bc3c1872b0f321d4c0008c4300be032406180cb195a30146708007001a33141638217171e322a038c0011886012402b806900ca32b4038827f19ad01c60008c4324120be413e8c9c80cb091416f4039802631bc3c1872b0002310c01c8c2d01ce113c95a405988c234ca025c0c30312301201cc03b0f22004c637803918b6011e0c68ce880731cb40008c430092015c29a8533233e03ac7c9845708c204543758ced19be0bc40478c1703b2335c3b68f291939004e3c8803b008e004c672844f007230b2009c7990eb601643c1879100760004621804900ae14d429980130172037406880d700d232b460b8c05021609141208089193a331464586eb02f2039c6164013809633840a987990eb601643c8879d00760004621806319be49f40098cec80c71e0c0008c430092015c1f48e3b047201a406080cd182e37c4656404b82a61e643ad87910f3a0004621853101be0fcc290911708ae34cc66f85052246012a02cc001188614c41f083df07b233946708cdf02a6037c2338505009748fc64e8cc5227a322a023c7830e560004621804722a230b2023c791007600e60008c43009214d429981950302301462d808b01d61baa009c0011886012429a85330372070c62d8c1701d60382000c001185a1b5401c4001807206cc62d81450002336c01d85350a6603a40dd8c17008e023c37586ef0f221c5c1648ce519d2004c1c092bb19c1004e0008cdb0a6600ec01c81b318b603a40dd8c17008e14d404786eb0f220b2467280130f4614c422b84771a66337a01cc00119b600ec29a853318de012c616803919da07540e58c1718b6011c05e808f01d21bbc38b910e809731bc0008cdb00c614c47248457007233b423a81d5039611fc6728c1718b6337c1f080bd08da1e349304039809631bc27b80388097018c0328c5b0392335c0258c2d1c9202cc22b805919bd012e0328c5b038e305c0008cdb009633941f08c6f00ae04843c9874326fd01960008cdb009633941f08c6f00ca30b4227812122be452a032c00119b6012c67283e100c6015c2988e4908ae01c460b81d319ae0194059c0631c9231bc5fc8e530c9e167416a814080e3018c72484570002336c0258ce507c231bc01d805717f214d4299852f008e02f472982c70c9e) (ReplayFast.packedGroup 6 0x1cb40e6880924123a0422b82f5007100d600a8159035237ec00a8da1005a3a2c06580051b76039c0978037006a115c08b92490e6613e438d8e9308e23a1495d85f51ace08e406784a6806b00546d080051b76497401a933120520b1c5c79018806b00146dd8dfb1cde0e0c029402d802a0fcc016803503ce00ee8ea81a8807349747374035a47237ea016c02d1c363a42016d28300ea49a200ac03b0029009683c8e82802b00540028dbb1bf600e46e9802509e6011c91582f10c423a42012cdfb002a136402680391ba63a440d18d4300b23a3c8178025000a36ec67a803508ae118474283d307ce199c1e6802d073e0b8473783871086395201ac08b018600d40028dbb026201248cf91370e5e1ccc2578fdf1f62480c14a84d71caa01d47dd40598116030c01a80051b7603ac747813100922cec99992b718ae48ac0f58459092a01643a092651d061ce420483a702c2057c37584b104ba0ab4113820f03fd016674780051b76115c23090791d09013600a804d0a063a42026ce91029e4a246fd80051b7606346e98015029e062c742813108ae467c39981a30f3e350c0459137095e135c78a934911aa3a0a00acdfb000a36ec749804d09e613e427b8e8b1d223a3c1f9818d029e12b46e98457224200546b3404d9bf63a4c0268e91000a36ec0c68dd30346350c0618c5710d248ac22b8e8500870bc40028dbb0d223ca4021405385ee3a044108e3e809b00147038e8f1bf600146dd8131015e467c6e98039831a3a42002c04d000a392402d8052800b01c46d080051bf6016c747813f00b200e40448d6726fe18cc7a14089800a446485c4071800a01a60238dfa80b7016401c805b09522cea02dc691000a37ec737813d070e39540a480051bf6016c74980ad1be221ec7458d671a8602240554059809a00146fd805b00b23a4a01cc04d000a37ec02d8e930072016627c84f71d163a447478149070100e602680591d1e052494480591d1e00146fd8047029212a43488e6f027a0e1c0f58e550e8237c443d8fff0072350a02cc0051bf604fc248804d00b63a4c02c936320f23a141ee845b16ee1f143ce83c30722495202cce4900a7432c729404d99ea014c02c8e85090611f4034804d26c6394c076864f05c21a4a026c05b1d2600146fd80531d1e13dc0268b3a80d301c402cc45700a63a3c1ee80051bf604fc02d8e9309ee127c3e2879d07860e4446a92551d05014e0028dfb00b63a4c02c805309f23a2c0a480051bf61a44056902680b304a4049405380a63a2c0a480051bf601a40268dd310c201646b34069800a37ec0e38d671d2206340c881b080a7115c23b80531d0901360028dfb009a368409b805b015214ac23b8e851d16115c029c0051bf6016c749805d0e821e7493c8069249501360548e8b00b6001429584771d0a0f6c026846f08f237ec065852909e633d407682e11ca6068c0948e6f05b2350c0498e29006a014a054c00500b601e40948558812705240028dfb19ea04f409b8e6f0152368203cc5131d21016606a84332531011e06180bd00b2350a009c0cb07c601e2002c1b31ba6004c747805b1d2606ec0028d670076368401b813b1d2207c40238e8b01be02c46d080e91d1e04ec082872500ca024c6a140b18f624d8a049c719248501c69298e84808f13d41f180c1221e067438c871f1a8618a43da801b0472108c14b85e1280a3952009c1f100260fcc68781b31ba606ec0238d67011e040c03080bf01621c64392850504a639bc9168e28802706cc6e9801308ee3a1422b8e8b07b606ec6b380c1241e0554034ce830722497a009c14500b606cc009812b0376011c0328dd301d2359c047923d1d26350c80881611fba1cfa009c1b31ba601946a180ed1b42051467a81bb024600146b380bb221e1c640098e6f0d1219fc35d4065833a3a42009c037064204e4009862907ae12b202dc1bf00b5004e737823f048a090c02b8e3f1caa38a40098e8280c7494c9b1405b9bf6016c034902f00c6075c7408147070a02b472a405b80ca37ec03181cb1ba607546b38861026e368402d8e4880d3075c74086911121015e737824300ad01966fd806508ae11d423f84811d1e3a1409f804d07ba01a46d0803700e239bc059809301ee126c3e3832b0211015e02b8e28816713cc81788432051024e586936280e301a46d084751d1e11fc74283dd1bf6115c03281cb03ae374c740807901d20e148178e5501264d8c24e4069890211ec67a80ed05c2018a032c0bd03aa359a031c1d71b3d00961f083dd004a3a0c74283e5250a158c214405f84ee149a02cd1191acd015e737823f236a38fa029c24324c9012e7458d4302a203743cb8877096a040c7428e831d1e10348b380479b4200ee0cc8e908073490c6b3402f8a92510a012c3dd07c23a141cb8e82802703942af83a5049e33d406e81031d1e0f840128da126c6004c737815110ee3a1401785951b7611840c28686805f0c343b2402582063a3c06e814b01da03bc91f80ad1b76374c7428e8b04fa11849078d6680270c84012802d097a389a003c24f00a50006009802f19ca018c0008c43007230b4073800719b613cc409873724a601941ee8cde802700046218039185a039c0178ce500c6204c39785330a6a00046218039185a039c00980490dde001c66d803b07da471c60280890601)) (q (ReplayFast.packedGroup 6 0x42e1b58ffd1dd61f9a083c4ed02da134c1bf8fc0802b005455c41018d323b5c84e870681ef4ba456840f386ce4642048c6e50122199426a93f50b2613a43684091a7ca03cc2f4809101121b947ab80bd080503d6442877b20fd024626a80f7020e03cc2f493e5012203fc5b840918dca17a407993e501ea28ec08081f10122101c14d89d528122b52048ca3b1316259c322809106ce136444c40f58dca17a407993e5020205bc32580f5142a28c42708ea881eb03d421c865b23461f5c3ea87db0dda3f340858f25124225b2085c5dd28ba2bba07bc6e501ee042640a80bc820f205437280bc81ef17a49f280f30d4e0aac97483fb01ee136402d816f020e04241b3840704ba2e04504926d20fd042656694031589041e4ce94031329040e1b3831681ef17a49f286a7055603dc07985e925d24f9437284d51d8a1384562899516fe0b2c50140f78dca13540f88e1081eb2ed456b865513490216042830681e71b9426480f302022b949f28bcf0dca4f8c0f889b3144a08441658f5717ae0a6c17640f382021b949f180f31eae4f9437284c90dca02f42018b3906ce03dc2038bcb01ea288207bc367129a41144d140f58caa4b2458e40f3a7ca17a47ab80f30dca1322079c6e513ae2b7c57084d5224e25a42c9859b0f664b3414d8abd149201842b5823506f23b1c6f8829081df174c2e88565172d03b65f88a6900922ee2073c407080503961b38cb480e31b9c03840e19b523a9c2278eb681af19a428840d38bbe3d7a068c2e51cda0e1472340cf883a132a01ac2110069031e5248a4b09ba2942062c401006103062d284ce817b128c03240bb8bda17dc29c40b98c02432a059c1970009012602494511d9a098c13382bf1b6902c64148837210902be5eb80ff17e502ae1a683be81531454374409796b6136c5a7409384ee14b2044c0ff165901ae37381f100e2109c212806b02e202242ac401b80363592044c16f0b2e13fc2b4825920de02240d681ab012e0d8488c8fd4811305ac0e781d105020d846ce40799eae145c071807909a22d0c248856f160e2dbc40e8b5c80f301e428b80e3102a13445d740798a2e038c281928d16f901c6296805b0a5501a606680c51a95019e1b5871080cb07c4273805e80c7144c28d827680bb0aa418a405b8c4223e4016c44b00b6135428385030c4213442848277219615bc016405b8896134402d8b390c421424281850709a2135458f827721d62b8c4d890cb0ade288c32a8bcc80b7112c26a862109b2139c5838b510cb62d0c99390eb06ce2b0202cd09515f1015e1b0800480a719a4318404b867e3b62024c3790775011e40a82ee80870acc33a403786d212da01ac5bb021900be8688f0e805b2fd407f8bd8804b040c19d401589ba2ada006c5e11835001e33480170d2500160068069000e001400a8e07006a003405d80651a85005600680b9000e00146dd80151b42450c7489363033a350c0638e8b0a361ec2006c0071d1e00146dd80151b42039c00680431ace011c8178e91004a124c0ce8d430f16204a012c0051b7600546d080e7025e04140038e8f000a36ec01284611d0a115c0238e8b07c600546d0812f006e012467a87271f6200b47378107047e09147148e3f1caa08042ae814d005e3b2c13a8538805b00146dd8049002a368401b812f000e3a3c0238e8b07c61c9c7d887210e5a00942308e8508ae0034748902f005a018411e8e3f1e463ca2023c00d09e6001c74780051b7600546d0804700ae3a140218d67001a13cc0028dbb002a3684073805300b237ec95a872120ca012a02cc00d09e6015c74283e723ad015e0218d67001a13cc0038e8f000a36ec00a8da107ba118444a8e93004a014e20a80071d1e00546d09363089e0fb48e38e910856444c06f8f151cb206a2023ce931c0e13dc6fd80df008d010e0038e8f001a010c74984f51d16035427b8dfb000a381c6dd80151b42039c09780370092204c39787330e46014c7d8805726c6041202bc3ed00ad014e0038e8f000a36ec00a8da101ce04bc24c81048087003400380431d0a014c0e1902e80af08e402b8151009d014e0038e8f000a36ec23080d509e6001c00a8da1000a36ec023c0b12285010e00684f3000e070c7cf902e801b001c74780431d0a0f7400a8da1001a00146dd80e718e9010e0038015001a018c012c0051b7600548a18da0801b001c74780051b7600546d080e7025e012422b84611d0a00340828727008648940124043800a36ec00a8da101ce04bc00681050e561f3c0038e8f00ce1282006c0071d1e00146dd84611d0a115c00a907926c5001e0028dbb002a3684097800709e601646fd8047008607ac3a087430e5a1c8c904800d064a014a021c00700b237ec02384f3000a36ec00a8da1025e00dc0249265008601e47454043800e01646fd804709e600146dd80151b4204bc1ed8e8503d61d0439688092412115c021405983e2001a029c6911cdd012e8fd8d42807330248a540358386359a003c3f7000d00b60ce804a800f00b474580051b7600546d080e7025e00d488b8457022e1ccc3489139058e00146dd80151b4204bc0248e6f2032001c03080cd048a49cc0968e82806b3a4401a8dd31bf606446a180390d2222440e88e80809b0f6c08e4039805a3a2c0028dbb002a36840978e9309f201748c487411ace) (q (ReplayFast.packedGroup 6 0x43ec54741558ade2e1a091c4570ade1594201801f085e40ea082c0010cb6137c22b83670d8e20d47c0815f01ce2ce400080ef003a039c2d081050ade2882077c01d0002115c201835f01ce01d40918b3901de2492091c4570806196c26f8493086e245c0aa8f551f6e1f641b3883b2852048a0aac35f00ea039c0aa835315c105561af807501ce26bc1b3825d0d8e042c41b8835151e1ee477483330cd60d1430885d4803b4ba400e800109be1a7c0ab815527fe509c7dc8abd0ad227740218a4c82ab115c0738837106a1ee47c0816106be01d4201805d207605520b0c8351f02137c22b80e702be275a0abc01d0002196c26f845706ce1b1c41a8f8102ae057e21d8f550805055e32d84df06ce1b1c41b87b908ae039c0ab85c70dc64e4c20181551439055e082865b09be0d9c36388370f72115c0738bcb080605568268b38820b115c0738b39122e100a00ec0010cb6137c34c80e7003a0414154836726d21b1c41a8ee928ba262c44d843b16710416000801d020a4ba40738b3902470feca01906b0ba62af42b48abe820b115c201405d931600e4577404f81d2503c082401d88ae100c2d084370926196c26f8917009e192440e84311e0e4c9c7bd801d2106262c1c2840b081a1624246404f81ce013c03b89af104a2f2a027c0e712d2209456f400188ae039c0488b3b0002114c027809b024601dc303815300ba26ac5e0865515b9017622b809116760004229804f0136048c03b860702a615a434c84e123463aa43ea8ae700ba2f6a0a9c0e70122286c5138a111d51048e22b815308ae039c0488607024626ac5e1840702aa4d2c56e41238122468c51d87d7136e1c0c5ee409b81ce02445e380ff17c1013e229800101222cec22b856f009e026c0918457012228bc0a9c1530805048e0488b3b0ade1724325845701ce181c9ce85650736048c0ab815f25d22bb20afc0e7012228ec0aa863915b9055e04892e915d10556073809114762a2a0a9c0e7012228ac50d8a3b145d048e32484570122039c5d0869d055216844dd8be70a62197c3848beb0b6e048a0a8c09115da25ac4ec8ae9259a292a04dc0e70cf2207a027c09108ae0004325809b0cfa17249ce866b20ce3c540cf80e7050615bc2298151009e075c0958ec70b024072027c09101363c54229845701ce419c141819f0cfa19ec2b98571034a055c02780b509e207720a8c66b01ce02448b8812b1d8e051c872409ba0ce3c540cf835d01ce024414180010ade114c22b869f103e15c405583b7212215cc0a881530676026c872415381ce024419b830509e207920a8c4570002039c78a8571103e0edc1ae869f01560de4848400188a602440a989bb01ce2f1c0a884570c0e0d7c59d8ba10b0a2bb4000815517c21914307932b01fa438454c41558122039c5e3860716764e6c09187d70b023b52091c09113760a6c3ee8565024617920a9c09108ae181c59d81511476039c4d584070b0a2b720a8c09108ae181c1af80751676039c5e18beb09c2196c0488beb01ce2f0c993836321f20ee20a6c6630297191c8db409b8122026a068c2e501a20e0c1c38e4e820f1a7c32586690a6d039e08380e702964f5457d88171de62ad20a5c0e71fae4f545a740e789a6205c083865b0296137c22b8fd70806054443c814d06ce1b1c41b87b901ce245c8268b6c81cf3f5c073810682a3115c0838403102e3f5c0a5814d02a2039e4c180e71681054648b85a113f905365598917157d052e26993d5012205bc0a581071312039c5b2414b8122205c55c410788a602445b493d509a6041c0488b4516a6124c0b784291536052c7598e6101373c3404d414b88ba264a0a2c2d10675050e75c86cf1d39050625f842c82731b6433291f6826f052431b413397d626dc0818bdc825b021c9b841238b9e2f9a047c953242900e61b880392696023c048829b0ba22b9c9e788030fba3b5c9ff8ad527aa2b7c1fd82f2811f00e496e8aac807300e42e88a6925b20da441c88350fba3e049b6808f024602442e8841915ce2cec40b8bc11dca4c0c5d581590679048e0488403155a2c8c57c8f5d0cd20ad42b08b1a811f4b6441c87dd259a024414d85d1144e4f3c4f540398ba2023c01c812314d24b349d48a3306ba276a091c37102460d7455d403986be00e4091c08f25ba0dc4578408f8d4e023c1b0816b024643cc5344123a5b203ce41a86f710f9023e1ac88ff157500e67288a688013114c04881230d3a097400490671e2a067c0c981a7034a04b42db829b00c203842b28fbb1b6203cc58484191c1235c46ec8d491b52490c04780e900721c6438b87310e7617040b08dc107f604c454e83791cf215c40948091177a124c92e8e868263173c3fc856681e70a6c325840701e6100c097c321000d04b65bd836728ba3f3441e8f8d170d049e298874a80130024030829b16d900265b6812305260384534800508a60022070c32308bd002604883791afe0b1c0488fbb1d763a7c0cf81a506ce16448cb8d2f01c2095400b80088247114c091829b000a018455d80911f76419c0c981a7034a36c404890df1a9236a46ec90c5011603a47b9412395ea2abc577906709a62b3457084dd1daa1f642b28121907651aa08cc6d9058e046208ec1f51559046614d80611016045e7639059092d045637185c71fc60a32086d44b1071) (ReplayFast.packedGroup 6 0x13642588ea90fb629a47e680e0803f000400f80f508724ef43ec883b0fae1ea426e8fb7006a0a647a740358ad2199c01a40f588724ef43ec883b09ba16c47ce8a68806b0fec01a8369150900d61b186c101220e4c7f8840f06ce0ebc02e401f88724ef43ec883b09ba17242bc93931f721b8c5c3401d8022002421c801d09ba4ef43ec883b003e00d468c8a691f7215e40aa401f802200740048fb70156007c2b7857925d22732055c4dd1d51007e1b48a68803b00740048001003e02ac4fe86650db221c42b7870d142502ae0ab856f1479007e0048011006a192421c869b0156007a070c8fb03e902ae22980770ad215bc5348af317e223ec87d877a803f00742298b7a803b007400f829b01fe055c53480e125d22bca00ec01d003f178414d86d9022e018200ec011001200744e8812325d2278200ec29b0ca217242e183fb08721a6c2b280f70ed21e243dd87d71eaa007454e813104ba4ba4528401d8c920c8c892838f041a13dc7f7854e802300242e1809107f610e434d864b0022114c05580f50c92007404d8a990b9215bc2b282a717d62f9c29885cf21f6198418f909f0f4e083486b826c803b002400884530156007c1ae801d012203d489686490b860fec21c811901222d8208cc0910ade15940a882c517c5007e0048353003d03d60488a27145e15bc515840725d20542055c0ff25d214bc21c869b012202ac4ec8a4b0cba052a055c6450a5e195412e893d139500461af800908a60044983801f812201d45b2801d8122101c2e88e2f149500460488b68801302440048011003e27a4555835f05322c940558a5b11f63f3441e92d9003902ae12e8091218e0ccc106849711522c9c3ae83670ba21b1200fc00913c6000457d8bf7003e2c240089293180220d47748aa511f6294a00fc00900022bec36c870d0d7200040488afb0db210a400f89ef06be13bc379401f8db215ec24b880b000a01841af905a80230d740008afb0012007c54a80ab002227c2055c6690d06278a01cc1590c29007e000809115f600244f4801182d60cf2004d2e90c920b1c21c8aa505520024008801f08a615bc044803902062ca200fc2a90c9210e400f8b2f0072114c599403989ba349200fc11906e22c22008caa501220044591856f164a0dc400ec453164d004600c8aa480132a94004856908a615945968039165500262b48b05058e0464964836701fd0006000801d00121a6c21d80ab0022007c09386db00ee1fc41b180f502720c5c0fa8715148103d600880770ad2000400e80090156007c32380f515f2266c08e896481eb0044000801d0156049c3f8836300ee15a4004801f0876136c754897b12c2197c154892101e9049e00f82c701fe002200fc01f08a615bc596411d8552049a00fc4530ad2002434d903b0faa15bc5f8807715e60aa418a8b94802302ac1638001003a00242298011029a007c5f980210d09007e000801d029a114c055899300121a6c81d87d5087601cc3eb8011003e04749a58aa0803f0a6c00f414d80020074055845300220b1c0448008827314bc0a6411d93862bd400c8bf28023004422b8599023a4ba4558411d93020aa4004843b0d36159459885310cbe173c2fd87090c922be2008c00920761f543eb87ab07f61724163843b09b61a6c22b80e70d3e03dc08e84930c923c1c0aa90fb074a2a843358010823b00241fd87ab20761f5c5ce80f78ec21ea420c91ed081e16242e783a50aca270428c9342815703dc0558001003a002408e856f0271055e07f8a348273278c24984db103a27ea08ec001003a02ac07b800908a627c40108a3c81ef03dc36c8001003a002432580ab01ee42241af90e909260474010857b027211a4030833904fe1fa46ba92b31a99008624984db004104761af8f15092610ec26d90cb023a25f452e8b2b0a5e19149958156823b40ec40e87db131629a47e688fb264a047207bc35f00ea000400e809101562a6c00484930876136c22b84fd0fca1f8c3ee8f811eaa1fbc4c085990b0e4db2055c001003a002457c903b0fb63f3497480ab02be23ec0fa80f682bf114c4d040ab800200744f9815f092205e405589a102c2256a0bcd2e901ee29140b0c6d9219502ae000801d00122be44f9835f20761f5c3b080ab0db209740b0415f80122be481d8f750fc2002457c92e920761f5c3ed87611f9a057c5068ad113420d7c12e8fbf02c301d453f8b9d0a32431a0afc64b09b613f420c89f306be43a45a04157a64a2aba00fc7610fba40942c493ce8013007c00480e70dc61b645eb89b316422f3c20c8b39209a41dc3dd858701df1f749b6401f88a6002407380ab003e2892055c35f0009007e0738bcf164226cc04882c70422007c5eb8419053601847dd8f351c69007e07389b3058e2f3c03b8ae50caa1642004c0e70a7e007c19f80ab01de114c4d9856f001103be36c82a90d3a039c4d98b210dc62f5c077856517a60c5459c40ab88ae007c19f80ab01ce1b8c36c8bd713662c84512829b04ba0d7c0918a93218e08344548763101a418a091c25d05363efc3be81058fba418a055c5c901ce1a7c9c98a250cca15c440f880b033602aa045c08b171503be14d880720c5007e97480e715ca07d4554401d8002007407781050246039c59c84570806245c21b86990ade15940aa8a2115c2007c324934b106e))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc0dd80df08ae3b047628ddf1af23aec27a92bb0e3202cc8018dad02763e9a06fc66908ae037c1108111044e1894326848507ca03a67608ddf1b5a03a4755937307c21272113c5050d2508861fa850a843f0d64135400b8d46138c0054217a092298a054c4c10859000600080a8842b000435f420f800251da103c001278102560008094840b0004a1a404b8002012a100c0011a6d07fe000901e83d7000480d41e580023d420ecc0011fd907560008ff6839f000464741cd80022eba0e5c0010dd1071e0008bde836b00044a241b180022fd20d6c001128106760008a4e83370004548419980022a1a0cac0011581064e0008b50832300044ff418b80022f120c4c00115b1061600089de83070004571417980022e9a0b7c00117a105a60008b9e82c3000454b415f800228b20aac00117c9054e0008bec82a30004537414d80022a8a0a5c00115d504ce0008b66826300045ba412780022eea091c00115ed04860008b78823b00045be411980022cd208bc001138904560008862821b000442f410780022d72081c00106c103fe00089ce81ef000451f40f58002285a077c001144503b6000895081cf000451b40e18002135a062c001160d02de000897e815700044d8409b8002269a048c001132101de00089b880eb00044b7406f800226fa036c001179901760008b6e80af00045db405580022bc2028c00117dd01360008a0a808b00044cf403380022b3a011c00116850076028826906320d5c1ff8401058600c2004c461001100561d084470189004615e82fe8013013487a90a88007015c000c4530012000c00089848013002400180e7130d002633480090006024400a8b3b003a01b414c897912d60d9c3fa8010803b024459d84390d32253c324801d136e01dc2b4856f12d626d44c58979055214c432c9300803b024459d894f0872178400e810700464b744b585f900a5008e0488b3b0c921a644ae865d25b220dc87d85230aca26d200ec091129e192421c92e9054a02444b583670c3e196432e89b50092257200ac009002a007457c86690006008c03b80750ad2045400b899b12ca231c1b385528047000c974899d000600cc1b38964803b002400a8669000601b457c829912ca26741b38032802b00240018015003a4b74011836712c5008e21c84dd0efe30043ec883509623ba42c792dd129641fc4b1401d800600741b38022803b000c00e80239f6e255c68c8948803b000c1b492e912a9005600486690006005400e802306d20d9c4aa40239f6e25ca00ec669002a00744b9401586b61a0a008c0911f6e22644db40099326000e001800908a62d12004c003002200240738b3909ba005401180e716720d9c5cd836704ba039c59c83450c3a231c57c4023a5d22b344e985690ade2af4565810d1f710056004800301ce2ce426e801106be2be403a8014803f09741b388c718021874894401581ce2ce4974869f159a0d9c3fd810b172e010c53d4011800600242e880e716722be41fd841901de0bca004c00301222cea001c00300024ba400486e301ce171c9c9816f0ade465c03a81a5004615a400889e713ae287c5078a1d0b860ebc12e870d002e28941b3937700aa375c6d383fd17150046008801901ce114c5e780e5179100460738aa915be0ebc10891991c610026001800901ce2d6a004c00325d20024073801500222bf200ac0e70ba2114c5af401181ce0e6455b840726da2d7c40286d9270a0f42004c0e701222c6456e8bc3080e114c5e3400380124d2c0014009801210e400a80111f6e13749de87d910760d9c7dc8abd0aca15a4055805c8023004456180030022007c07f801500120004022856f16e1011612e80ff05e201142a8856501d9011607f843916f6170c1fd869b053604c44688bf1096203dc3eb401f8012000c00a801d00220fec21c835f008a097400f88d109621f5c3ea87610f720a6487090c701fa083447188a9170e2fca00fc01f05322dea029c3791f2208c40378169016e3bfa022c00900060054008869f008a010c55e4045803a007c14c8af4803f0a6c070401d88721a7c7db84dd277a0d9c3ec80430241005600480030022000400e801f002900d67bc8f8c802b024457683fb0872039c00a8049096241b455e401f87f610e434d8bf70252024400f86e30bf2014c01a809b080e28ac32a8bdc806b19ac2e4933b26860814100868d0635007e094801f0ade159478a85710bf2005c7c3401f8122026c2038367003e04cc515401f84ba170c0488569003e289c514852f1df6174c3cd401f84ba192418b82a90fbe2f6a00ec09117622b4c2038bad0ade1b8ca238bab0206054a008cf0900070024008801d0b86007c01a8003008a19a414c8b7b0536038454e806d02462af2070c4190b860fec34d85cf0262179c12d825d100a3e04981815915860d6c85640458b860fec34d8001177a0d7c03a8bbf053604c412d825d28722b6a001c035003a004400483fb0872000436c88272726164c2e4903d09b212c475487d70fb629a43ee8fcd00062ecc5da85cf0779000e36c80912726164c81e86650da6209c21480e109b21b6432986b9058e000487e85a7000606340224035803a4c1c0048011003a00d42b485c3003e15945b88b7b075e170c1fd8419081e1e947828ac311f629c201ac3fb08721b649c9908d0b92) (ReplayFast.packedGroup 6 0x29b203dc08502b2048401684f30c82072c35680051052208c04b8abf005a43cc04a84d90b3e43047ca86270c5e18ec2d4802d09e6072c09086410d2e2f5c5508a3d087243ec00b800716e612241e4807b0bb502568798ed70242190434b90c1012a2f5c5508a3d015e10e487d8b86812b43cc04a4097824200b432084f30d5a208c76b81cb000a02140ac86a322ee025c57a94271f7229345b980430205025e090802d0c8213cc356882d0df243cc47e8097177e2a6c77a40978242190435688231dae0256a138a6c810b021401684f320e6072c0028abf005a13cc83981cb26e205dc1b982c11c1a05fc6ea81e7025a028c47e802d09e6067c0d38dcb085202841c18d6b006237447a6925c810b02145ad4087824200b432086ad105a1be49878ba5012e0e6477a4085824250440168641010a1ab44118f752186136426e821b16650216090802d0c821ab44118f750966430c56b84dd261e2bd2016cb651e4e00b40908641010a021c04a84d102da058c15c8abf06ce3cbc3548b72812b07c404a8b5b02422d3c96e8abf23360d1a04ac121212a2d6a043d0ab024102161a08f27005a07c40428379010d02160f884d109ca05b4293852907e6021414f402d83e200b435184d109ca05b40b190d5019a189421a862d06c602541a0805f051214a204ac1210c8243444118ed7169e048432d8fa5222a29b41569176805b04840168a6d012a0d0457a8865017a2efa04ac1210c824dbc55f402d94da05ac0908b5b03e20dcc7ca9307054a02541a08a3d005a0c8c0718e7c812b0da432e88c4810f04843208bd7166610e484d8e77231a021a044c0d90355021e7958b7a80a7139c0f8837900a501ce15a82e6805b3e54317862703e21a9405e921d0d6a077c0ed802d2232037a029c2b3031e04a433b8f9100a6092c19881e3091e122405a8e3a806f189c317862b067500760b5837304d20074132860302bd007600e808901c20dcc3f8803702d63e5431786a5260e189c1a98269013e025403980870326005c003919701e203a204ad30702d63e541b98269013e18bc352863b0c4e442c71c408986e61fc401b816b1f2a18bc35293070c76189c134809f221607c40b88815032638e404380738362045c10880f6807b16042788e7e806f00dc039930702d63e541b98269013e0a94132803d14d227eca138323046900f601e9419284d00f64ac8c45138d00de039930702d63e541b98269013e0a941328089007a13742708095006e299c40a8a62806f0da4191803710620a4c4148fa90ede42d204aca690be62cf201ec16b06e609a400e93071f2a027c5ab8373011201cc00e8265007a02547d48225117640544184095852600da01ec95914b200f459c4089a60e00744fb8073260e13844fa84dd102a27e2039d30702d63e541b98269013e007431785d900e613647cb8b5f02ae01cc2ec816b1f2a18bc26c8f97003a2d7c1b98269260e0a941a9809f0d2e04e40448993042620a43b382650c4e02540be8b70827310ec5388993140204e45b84213a60e05ac7ca837304d2027c16b86ae80e70074983816b1f2a0dcc134809f0c5e01ca04ac321000e205404a815f8ad24bbc7d44089943226a45448855177101ce1b9807316721fc434a40738d7a2d7c84d8088803b0d4c983816b1f2a0dcc134809f0c760a940bb85a31c1600740c382131c1a23f426c81a70b5e0284018815f0d5620ac41488230dda3b5c0398afb047228645c189a9007a2ee211ccb37284e25644e48f2514d101ce76b8a0700e6196c0809427086e2982039c7c10ece1ee45038697047610dc11c8a99145e01cc5f0423b94fe26845068b95064605f211ccf59074a0e8c1e08f0b0cc629c20afc8fd0b46064c08e808788ae021c0a8409f8c4e0dcc2ec82651a82158c2e292ef0426182404f8290810f0da40b58f95054a4c1c1b982650472057c11a87e709b2021c0e6415f8646057c37381f102e23a8a11cc36902d63e541528373260e099426f87e7046a0c8c0c8423586d220dc41e876f0df60bf41c4822505263ea2117c419018908b608f81de82e301e40b8422b89a24c32113c5ab276508863738e7d00c20e1c70881f703f210ca0f3c1750039074613182670015049689b90e281670c8c09280b2838b137408986c3106a51aa067c4e5019e43520dfcf27132506ee3ed882f0afd06e683989868287050c75d41b3841e268209fc62307f104ee2da83aa826b18348524125a0fe0e2c12f81e90729044e7c086f70afd037e1a880f103550376340841a81ab190457c40cd8d4643540b686250c5a111c0ef81371eb604aa064c21104ba4af48f288ec81670a9c1664009802e002476040ad8bc2072c002401395662afc55a8ab714762a92004c4f3002604d400481e728e2175c009845710860184064936701aa35e41c28ea303a202ca004ce1109e6004c08980ad01ba095c42881c3108610841f58eb11af2002475d40ad802604d422b8061015a141475d84f5019a3b140e181b91af202ce88f8dde815b004c0898fe51cfa07146f94013802602cc6e4811f024a38440568e7d02221adc6e4845703ae072440780e8815b004c7f18dc8802702cc3348dc9023e3b04708813f0026088405680db01aa01846a78d79070a3a8c0eb85d71dd9004e7088ec108ae51c40098eba81673724092811f037e)) (q (ReplayFast.packedGroup 6 0x7dc09f40638026000a012c16d01c1001e00192dd05360184052905900060dcc0bb835302d63e5431380a5000e0094095815f03b5013e00180131e4e07c404b8069008e013c0258e9f0006004c023804b00c63a8a034c003002600c4320806915864ebc4118ed711924e9496c8a4680d3038c751806586ce0d94538404f812e000c00981f1082a024c2488f2709e6011c0258e03023a032c02585d106e2043408a809b12b202ac32d84e105760ab447483db0f8611ac14e81ae808f048c03a8e51033900fe2738046806300c4032804f12c900c60298031167201945688ac50ba200fa027cad125ae013c5224065968a23fc2b685d100a600c44ca8b39007f249457c403189ca134486a816d0996111c0bf401380d200c41bf83630c9e0dcc1bc80130202019405b864f000a02fc3208a4512ca00fc00340bf800a4abc4958287018d02de4b88ad1000a190409782ae80cb0dcc1bf801306f201a434b803106c601944b88ad114a22b6c576864121ee198c21b82af1056208c10983210ec203f405b85890b0622a46fb8706816f19048d940658ba2030c30586411676259456284df1d9d004e1bc837300d200c41bf836300ca004c00080b7017e05b4067863f018717442d9907d255e196c52340bf86fe00c41b9806900ca02fa009c03106fe01a4032837906e6025c00940bf956a3874561401380262b0a04bc1f109ca13440c3816d0ab214a401581ab02e206b2032c09706e6128c0328963017e190455940bf9ede174405bc1cb15a1025e20a84e7012d01a6018837f06c601a41b9837900ea013c0ce406986e6048a018c37f06c603cc0618379006201a405b81530832046205bc0b70ba24ea40a840b780ee106405b4069823a17440348959237a20e43ee82010bcd01a62e885b70bce48dc401403186fe030c08080f306c605a4257816d24c6046c6ec80312232074c0348d4b1b8203ac899403186fe030c08080f306c605a40b69263023637642578031037a35c46e080bf0ce5046e2398371207100c6061837f01e604041b1816902da498c10a84af006213640eb811b207211cc7bc86c8823738246b88dc11bb217c44de403181860dfc079836302d205b406b837f018604041b180f302d205b40ee802906f21a8c149864f1c9206d431692c102e6089c018812b00562112018c0810236051c1048233006106d678e8636835b04ac0ee4169853604ee08b8077008a02ac7db80b68187084414d821104ba16dc27980f306fe0d8c10d81b5035a0de40a688fb0dfa1ac43be8f050f521d843ee878504e60e24061832904860464932841702d2179c2c3813a84370dc4108c0f3012106ce04d8a3b016d06be89583a881f707c40b684e5035e0772079c36306fe03ec0d985d101e506ce1b18379053616cc357882f0df6208c782882b0fba193c4d08959036606fc98d86411f7e21ac00289bb02b216242c789a901ae001c5af832108720f3c1c584f90bc503ee1bf83630c9e03ec10889a10366504c002882f06f21bec4ac838910d60c8400389a884230dfc07d8363108e09743c3821b00c2001413d827f0fda0d54411861105620ab47828271069208341c68389042238540d28e45045235e210dc36306aa0ab40e5860481f717441b180f381f6086c07991bc84370de44ac42198cbe0ec2109c641282641ec8814211905e1bec4118f05068a0e241529034805b4efc01640418bc2010200ec01d0059083e110802c8027178400941b38bc206ca02fc5e100bd00062f08000817702ec016406b80d600b2049c5e1012501c6038802c8183030401641e9a0aa00b205cc0b9005901e603c802c80cb178403241e38bc20a8a031c5e100c5072e2f0820e8387205401641ab8bc24f620bfc5e1043105f62f08d5e813302640164175898600b20b8c5e124d5057e2f08db082af21d4016413f886600b209cc609005904d6946802c825b1fc401641218b2e00b2082c56f005904062f081ca81ef15a401640f1854200b2074c6dd0059037e373802c81b3180c01640d38c0200b2066c5c5005902f62bb802c815f15d401640a58bc23b1a04fc4270059013e7bc91bc8083224c132821b0bbe010476383cb261e05dc027816b21e604ac9a7404f9b6201061bb821b013e070c2d180af243a00b4027887d10463dd40528041053615ec4c39031130902965aa8aff16923c5c10d4041814a00b443e88231eea02bc90e8afb15fa12cc0ac90c121e603347c2804114a50296016887d020a20aa027c02d243a10a410080af067e024408380c50266064c14d85df08320814010843b0a0205ac76981e9017a43c46e680a51b36172c145804f1b2d033690e842902d602f40708e60817b37940578ec702ee43cc0958db1269d02be2ef866e81471b7ca3d401da5ba0072050c175043d027e1ba80d2805b00b45a0409783e2011a04ac379027e4dac001408581621a5c0809005104604d203dc16d01ad00b60428b5b005a025403d81210d862dea04ac08516b6048421c80950ce2190496f84d9214e0f3a04aca6d024201ec432930f169d02168398084810f0de41fc408580f62dec090802d0c821ab44118f051dae0d9c82494231f1a137c5b98b4f009229b203dc08520e601ea042cabf00f602140ac81210c8243cc8788f1b265a021c15284d90d5a15f44148613261e27f44898b4f0cc6) (ReplayFast.packedGroup 6 0x1054287804326da200c76b92d9008e013c029c19b1ea60662027c00d0042004c0e585d1020202dc20a936d10063b5c91b92dd03063d4c0c44047882a17449b688031dae4b6491b804706e60de40ce404783e2059c2a6819d02d6030c11681e102224c32021c00d012100d60d980aa800f0164006805f000e0cfc1b3800300c633f401a804725b2010c0b0404780b200340238f7900ed011e19f80438212013a01ac3670ba2004c0068043006a014c02381eb1ece02dc0068f79015500d602c800d00ee00d40aa404786ce174402981eb1ece20e43ee8f770365001e00680590042004c00380030296011c05b8053005f060c0c48a3b0091001e06192dd06e63d8c01782a5000e192403b8959016e4b6432e836919f602aa02fc00d0042045c02f81230186001a02fc00d067e029202cc00d00b20cfc052805906ce0cfc01084f30202003403180f280b300340ca802109e60404006816b018643cc1b98007022e25641b480f2808310e42f74021801a0104010403d8b0e163c15483670b9a0d12018c1cd023900be00380ec8027008c006c02f00b200345af85d10b66004c9d7882b10461f7476b92d914ca4b741bc8ab706ce1ddc354825b1f862d62009c6411671003600680310026028c00381be80630164006803110463c1400981f10b664c1c0518b451586190421c81bf267a23ec1388a71041a025c26c805f0922031491740318b661acc5a2400d801a00c40ac85b300c21acc1d6882b068e3d044b14031801a004c0f8803106f24c5401e909500c32acc47f8982807b261447f8ab4806300340098059007a250c018403d801a17442d9803d25b219741b4907d0c863de44a5403d92b223fc521400d82d64c1c879800d000e00f44a5400d9ec618ec317862702d60dcc00981f121e64c1c35280890a3e143c0be81e103be0184006848480c3018435a84e11bd502260b581f121e64c1c2e8803f00c2249402440619e722612009c5b30d5e208c76b8059015a0404009816b06b243cc003895925b2264a009c01300c2016456140618b661abc41587dd1eee258a01ecdef12b1004e02c801316d223fc4c4401380b2018400982c70b661b0c3578993168a20a4411825d0c821ee43e08f051f7e29c401e8617076216e45a9403d80b21b0c2d986af10463c14030899304ba3efc5388101168a00bc8c580890666063c01e408986420e0c0c78fc716a5018602c8101067e000a02cc02f0d2e0104030805901123c9c4fc8ab90c86456c154882b1052208c3b087671e0a4c3c5a4843b26162d8c2b28b6101922622044cf2716a901660248041083213cc030802f02060162030c013008200bc2d985df261e1abc4118f0500c2022459c81b90c820a6c55b8b4711f609c41098a65041a031607e90688113177c00980410d424fdc26c85b30d5e208c7ba88290f821ee441587dd0112031459b8f190fdd03162d986af012f208c7ba882b0fba3c6476e4089858e258c4c189850c824c644ac821900862632030c5b3243a1abc4118f7510562cec9fb84d916aa3b747a0898880b303849318e88805f41cc01780b7020202b404b805901120314030408982da03540098089032e03a412b8ffa81d3058c05b816d016a076c1fc8e488113078c0f7808881ab18bc31d842d0999031614d903880b3025c05b810100b1025e05b8101005e02b4163816d095e067c0d381a5012e498c045cdd91c12352c0458da8812f012405b80ad020200bc1ac8095012e1f44824847280b302dc02c402f816e00bc0019073020100be05b816d095e010408080ad000e0dcc0f3819f034e0694024802f24c640e44158d4b1c1236a46ec87a90fba10448ae40c3802643e2052c0210239024e0c086ca8043024c793930f00920dec27681330326041c0108022812741cc79380a503164c3c0bc8205009210640cd809303050296793930f014a064c26d813281270d9404940a582a201240fa8f2706ca030c04940498092031202cd2631d75012602c80491611016602c812d014a0df452940a580b203a40968135014a13bc57d40a586c62be44358893154901660208aa50b661a847938aff261e41cc57d8afd0876136c35781bb022620a441187630ed63f343df87b91eea1fbc2c78fbf14a601644f1804315f22c0c320821880b31a5c32182a926162c0c2b28b01019225ca024c049003a012496e805906d2294a02ccaf9018a190402492af25ba294a024c0fb00921364052811515f6138457e4049809203ec05b8afc809301245818659018a420457c404981aa012457d8059018903ee552836701f50216320865b086e137c04240fb81f62bec08ac0d515f204540248b02822b031455285d3082503ee07d84df15fd03ee0628af90cb6502c36340d5954a031407d895901aa4dba07dcaa514a60dac06282ad1f8a2be2079d26301863a7a075c05b01c102ee05d8692819f02d40ee40c7829a137c0cc40c3845e04ca05fc64f028a14da05bc4e5014b07c49dd82fb04c600ac26880a50d4605b486a81df03ba189431d862d050a082c05b80c3022218ac29280bf0a4d030e17180fa816f05b411540a58d46061c268816d21aa189431d862d014a030c29280b7026d030e0c3802b016e04ac05fc1ab01bd02de34688ac814b14a429383f3026e0de414f82310669025e20c8a6681270384931814280d3))) (q (q (ReplayFast.packedGroup 6 0x4006801f246618b402485ab01520504262905d01ee00a431a800880170004006801f0092002c26c84b9080a03dc004800b0972101426c800d0092003ca15802114ee20d4774801880170004006801f24660124050800b01ee004401483af2856008474a4011800203dc014800980120172005c001088a18b431d8435003e012432780030d1a1a8c007836302da074426580bb063a03dc248820d0015003600080030c5a003431d8435003e0124327868d0d46003c002831d02820834799821d040603dc8ab80bb06c61244005c0a700ba00945b5400580160014001862d0d1a0054799801122ae06f40e4931e802b3f4c005c005000618b4222863b0d1a002c00a944320d2431c71281970d160004327868d0d4602e405d80d9013a04fa006c0010179001600080030c5a18ec34686a3013200340028f3322ae0c6c0de802703ae07f2013c62d0c76014c0138f2d1e1a40ac2fe402b832a054408580908053003c02984df03b22ad45a68065004b19047c7400f806e009486888290f72007c007805300924134014400f801e022a00fc0010209003e00180070006003c00dd38302da0372007c049002600dc87388231e0a018c01688fb0111000e000801d000500160d181a71e61000e024800100360014275800301ee13640078009a1ce208c0048ed7216602241b280628013208c76b8a7701120094045886500c5000e001801b000a13ac043400580a6001401580e10011000e0008002802f00dc020803d0321003e000800f00070074001400f8002193c163800f0242007c22b86690036005c349800505ba02fc23d80eb00b1005e00f80170009007e015800f800200740018001006e03dc0078363040e20d4774801f2196006600c8036803f000400d800f03ae13ac3488f0d003e19ac082813f021e01da00fc001006e03dc0078363040e20d47748019832a02447fe8150801f000401b801b09d603dc26c83f9032a02440a880670261003600781a11d85001e0038037001a0124a158024801b000400381050051001e000801901be014c34680f7017a041434580d3003e0034055800703060ba41ac8034800f000407b816f0ba6041403692370fd6001a006cb3921a2208c76b8f05001a0d6401982b309162f2455e88b12846065c0d284d90bf9003659c90d110463b5c15b800d006600d60399173031a024a019c3d500650036007848b041a0032019c08f151a44145344007800e2ce200fc001020a00e407b80df00a6010c02984dd009200d400f803f1d5200ca01cc0010032037c02986790d1a02f408282b506b216b41738435288645cc01c834e8033000406f805301ee02bc082803b09ba010c0ff80191f7220d47748047002613747dc88391f9615542ab883d0df620d477486ed106e19642e9804b00aa03944c5404b8ece191c61d8075021a0d9c15490071242244c895815d02b610f42a180b300fd011e0768013030a23ec02780fe8033010c00c80e68087000400e81c48033000400e81c5157a01bc00c8050807700ec16b8043008e287c5e48c451359010e000801d0085011e32c85d320fa44148834043809e254a01dc00101de01b40558019003a060a015c047003500860e7804b0075006e000805300be01a40108b91003619a40308129023e0fd40ba842b00fa02d407b81e90392038440c91b08037000400e805300d200845c880010036025c0b68083012a010c03e80b501e2036c0678e49025603dc0d4802b01f2131c11b82268087014c010806926ce2e4200dc02100a601a45c88843003500d601a8042807f00d401f4031806a00c2032c03500c9023e01a808e809700d40254097806a1602046c03525ad022e01a8b52811300d45384063806a2b0a023c03509e100ee01a8122806f00d408e402d806a264a014c03516e1009601a8b448037017c029806900422e4400080af23aa02f4082808326ce02d400d802502ae510c131802c804b000409080030c9e038401293d7036e18dc33e831c803720cc0008105172202e408182230bfe006a010c06300d20004090805302da0084252801701ae10fc29d86910de600dc01d4021808e0004a00816d0d2201a4786813f02924f5c0ef828500be053c0e081a70052497c0828049095e014c00e8ef70182040c31d82c705d608340108089089213e40454089806a031c9f68a68808f0004031816d0112458c05780468113000407b817a80ef0acc9d18ec280d3017c0cf800480c7038402f406185b603dc7c3405f80a6017c030842b03de175c0fd800480c30004057405f8002014ca3981ed03de04fa02ccdc9227236b2029c03516d2000407b8b630266014c460898880a7000400e8ab8809f0de4000801d0006040c34680bd01b21084068404788420a7a01ac0010069010e03a813b06ce045a01fc1c70362015400f806c806b0dfc096402f83f201a2010cead1aa2103475e401380020072006d3ed1791001e77d804880030084009800d000e072c08080b703e2000401f80350042001c00981cb00b2010c02392dd005d011e2db829b0ba20d9c91b8f7d04ba101c3c28803225e0e241c6936d011a04f40658164805f008400980070396003408080b703e2000401f802e8087003400380210026072c08080b703e2000401f8f790ba24b6402940018042001c08080b70026072c2e88001001a) (ReplayFast.packedGroup 4 0x3600080090016439c07b800f020a208c76b800d16fe280ca268994801b014c26f83428017008c004c00b26d6000c346800b0012012400a8019001a003a00cc00f00a6137c32d86410b7e021485d80b1054a0d8c3e08fb32371005600081050016003c0298025002a015c3208fd110463b5c782936b003100960c98001004a003ca0f88231dae3ee407b8b4c804b0094005800909b20dbc081402582da002400780530092009401384d909be09aca1789f50caa2612013c049004a014c0138493086e404a013c00b02da00940078f99004e507c41194251569009e0058009001e000407a80f726d6049c0c480e5013500960008053001e05b40828015001600247cc805d21a2208c76b8f050032021455d82a913f50066a118ad4802b137c5a5400b802600540058009001e1594024802914ee20d437b8f8b00190056000800b019a003c1b182cf1c16079c25d81388017002400780130092002c0068f8b10463b5c0088b4b06da298a008d1e300a500360ca81930b420642005c2cf001d00267ae86a3001619b4029800f0012137c0ec8217285d0026351800b0cda0124327800f0012199c29b82a50056014c7c580851046298c4538ab480131a8c005866d003e012400480490d46002c33686450b760ebc2a0834b0fd63c1400c400b8016)) (q (ReplayFast.packedGroup 3 0x4c407280448023002c0048106801b00240ca400b8012001400184af003600840ca81d50322002c41b8835107a1dbc77486fb20a60d14130800508ae003c0298151065a1974092400b8002003c7c680f7026100260018005001e0024005801b0092412487388231e0a0d9c4e392bd12b1002e004800f00a61b0c4fb800f00a600241b38889106a3e3400086c301ee2d62004c003000e00040018005001e006c02490e710463b5c52180f707a9001600180070092004c0058009000a439c4118ed7001e0234008400580160024001868d0d46003c006866d003e0acc002831d21ce3ccc41191571dae0d8c008c011166d) (q (ReplayFast.packedGroup 2 0x12ac000800303ee020406f81c300e201ac00480b7237e016c00280068013000c000807100d646fc107400780624072002c001000602bc0f980e28007000400e8003000a002403d80068013003c0068367001a002c004800f00a607940088013002e0132009c01100160024006800100a6003c0f2801701ee) (ReplayFast.packedGroup 1 0x30002001405780070d2201e40ba820e800f00040018007013e04fa003c003000200bc03840058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30942 : (runProg 6 (evenMask 217) (s30942,get4 s30942 0) p30942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h39 h46 h64 h78 h79 h86 h87 h96 h102 h103 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30942 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z5372 u39 39) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1917 117),Z5982,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u116 Z2902 116),Z7458,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u68 Z171 68),Z4314,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1164 87),Z5473,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2234,(R Z6346 u64 64),Z2234,Z2234⟩,⟨(R u124 Z3090 124),(R (R Z7740 u30 30) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z456,(R Z4570 u106 106),Z456,Z456⟩,⟨Z1366,(R (R (R Z5657 u39 39) u102 102) u103 103),Z1366,Z1366⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6626 u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3352⟩,⟨⟨(R u78 Z679 78),(R (R Z5137 u86 86) u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1611 32),(R Z5757 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2725 53),(R Z7052 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u86 86),Z5393,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2053 u39 39),(R Z6098 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2931 121),(R Z7511 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z225,(R Z4382 u106 106),Z225,Z225⟩,⟨(R u87 Z1218 87),Z5505,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R Z2268 u60 60),Z6422,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7791 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z529,Z4652,Z529,Z529⟩,⟨Z1394,(R Z5686 u102 102),Z1394,Z1394⟩,⟨Z2498,(R Z6688 u64 64),Z2498,Z2498⟩,Z3412⟩,⟨⟨(R u78 Z695 78),(R (R Z5156 u86 86) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1703 65),Z5789,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2744 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3914,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),(R Z5419 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2123 121),Z6186,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),(R Z7604 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4488 u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R (R Z5540 u39 39) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,(R Z6491 u64 64),Z2332,Z2332⟩,⟨Z3211,(R (R Z7845 u46 46) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z566 4),Z4729,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1458,(R (R (R Z5713 u39 39) u103 103) u106 106),Z1458,Z1458⟩,⟨(R Z2581 u52 52),(R Z6845 u30 30),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3469⟩,⟨⟨(R u79 Z739 79),(R Z5186 u86 86),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1765,Z5817,Z1765,Z1765⟩,⟨(R u53 Z2762 53),(R Z7282 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4182 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5454 u39 39) u103 103) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2198,Z6270,Z2198,Z2198⟩,⟨(R u57 Z3014 57),(R Z7674 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4528 u39 39) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,Z5562,Z1330,Z1330⟩,⟨Z2413,(R Z6545 u30 30),Z2413,Z2413⟩,Z3298⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5103 u86 86) u102 102),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5732 u39 39) u103 103),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2665,(R Z6981 u64 64),Z2665,Z2665⟩,Z3531⟩,⟨⟨(R u79 Z755 79),Z5339,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u4 Z1833 4),Z5842,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2859,(R Z7410 u64 64),Z2859,Z2859⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z5378 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,Z5998,Z1931,Z1931⟩,⟨Z2909,(R Z7478 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4326 u39 39) u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1177 87),Z5480,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2238,Z6358,Z2238,Z2238⟩,⟨(R u124 Z3094 124),(R (R Z7755 u30 30) u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4588 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1373,(R (R (R Z5662 u39 39) u102 102) u103 103),Z1373,Z1373⟩,⟨Z2484,(R Z6638 u46 46),Z2484,Z2484⟩,Z3359⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5141 u39 39) u86 86) u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5767 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2729 53),(R Z7081 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u23 23),Z5398,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6122,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u121 Z2935 121),(R (R Z7530 u30 30) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4406,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1242 57),(R Z5524 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2285 124),(R Z6448 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7812 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z538 79),Z4672,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u32 Z1400 32),(R Z5693 u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2504,(R Z6708 u64 64),Z2504,Z2504⟩,Z3418⟩,⟨⟨(R u78 Z699 78),(R Z5164 u86 86),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1720,Z5795,Z1720,Z1720⟩,⟨(R u117 Z2750 117),(R Z7162 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4134 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),Z5423,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2131 u106 106),Z6210,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2956 57),Z7637,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4506 u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,(R Z5544 u106 106),Z1302,Z1302⟩,⟨Z2344,Z6498,Z2344,Z2344⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R Z5076 u86 86) u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1471 u30 30),(R (R Z5718 u39 39) u103 103),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u116 Z2599 116),(R Z6870 u46 46),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3475⟩,⟨⟨(R u79 Z743 79),Z5318,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,Z5823,Z1799,Z1799⟩,⟨(R u117 Z2784 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4254,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R (R Z5458 u39 39) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2210,Z6294,Z2210,Z2210⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7684 u46 46) u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4534 u39 39) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,Z5568,Z1337,Z1337⟩,⟨(R u79 Z2437 79),(R (R Z6553 u30 30) u46 46),(R u79 Z2437 79),(R u79 Z2437 79)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z5107 u86 86),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1560 32),(R (R Z5737 u39 39) u103 103),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u124 (R u116 Z2697 116) 124),(R Z7005 u46 46),(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3568⟩,⟨⟨(R u32 Z777 32),(R Z5356 u102 102),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u68 Z1853 68),Z5848,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7428,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z5383,Z882,Z882⟩,⟨(R Z1948 u46 46),(R Z6026 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2918 57),(R (R Z7485 u46 46) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z187 1),Z4346,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u87 Z1181 87),Z5486,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2242,Z6370,Z2242,Z2242⟩,⟨(R u124 (R u116 Z3098 116) 124),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨(R Z490 u106 106),Z4620,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1384,(R (R Z5667 u102 102) u106 106),Z1384,Z1384⟩,⟨Z2489,Z6654,Z2489,Z2489⟩,Z3376⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5146 u39 39) u86 86) u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1659,(R Z5773 u106 106),Z1659,Z1659⟩,⟨(R u53 Z2736 53),(R Z7094 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z954 87),Z5404,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z2081 u103 103),Z6138,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2939 121),(R Z7545 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4418,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1253 57),(R Z5531 u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2316 u46 46),Z6458,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7829 u46 46) u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z551 4),Z4690,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1423,(R Z5701 u102 102),Z1423,Z1423⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6742,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3425⟩,⟨⟨(R u78 Z704 78),(R Z5170 u86 86),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1734,Z5801,Z1734,Z1734⟩,⟨(R u53 Z2754 53),Z7191,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4150 u86 86) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),Z5430,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2157 u46 46),(R Z6230 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2977 121),(R Z7644 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4514 u39 39) u103 103) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1315,(R Z5550 u106 106),Z1315,Z1315⟩,⟨(R u78 Z2378 78),(R Z6518 u46 46),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3258⟩,⟨⟨(R u68 Z589 68),(R Z5086 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,(R (R Z5723 u39 39) u103 103),Z1496,Z1496⟩,⟨Z2613,(R Z6882 u64 64),Z2613,Z2613⟩,Z3491⟩,⟨⟨(R u79 Z747 79),Z5326,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1815,Z5830,Z1815,Z1815⟩,⟨(R u53 Z2808 53),(R Z7352 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4275 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1098 u30 30),(R (R Z5463 u39 39) u103 103),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2220,(R Z6310 u30 30),Z2220,Z2220⟩,⟨(R u121 Z3038 121),Z7699,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4546 u39 39) u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5575,Z1341,Z1341⟩,⟨(R Z2448 u103 103),(R (R Z6565 u30 30) u64 64),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3323⟩,⟨⟨(R u78 Z633 78),(R Z5114 u86 86),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1592,(R (R Z5742 u39 39) u103 103),Z1592,Z1592⟩,⟨(R u124 (R u116 Z2706 116) 124),(R Z7026 u64 64),(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩,Z3582⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5362 u102 102),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5856,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨Z2893,Z7438,Z2893,Z2893⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,Z5389,Z899,Z899⟩,⟨Z2044,(R Z6062 u30 30),Z2044,Z2044⟩,⟨(R u57 Z2926 57),Z7504,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4364,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1196 32),Z5493,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2253,(R Z6398 u64 64),Z2253,Z2253⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7778 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z517,Z4644,Z517,Z517⟩,⟨Z1390,(R Z5680 u102 102),Z1390,Z1390⟩,⟨Z2494,(R Z6672 u64 64),Z2494,Z2494⟩,Z3385⟩,⟨⟨(R u78 Z691 78),(R (R Z5150 u86 86) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1692 65),(R Z5782 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2740 117),(R Z7117 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,Z5411,Z970,Z970⟩,⟨(R u57 Z2089 57),(R Z6166 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),(R (R Z7563 u46 46) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z334,(R (R (R Z4472 u39 39) u102 102) u103 103),Z334,Z334⟩,⟨(R u121 Z1271 121),(R (R Z5535 u39 39) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2322,Z6474,Z2322,Z2322⟩,⟨Z3205,(R Z7837 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u4 Z560 4),Z4706,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1435 124),(R (R (R Z5709 u39 39) u103 103) u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6792 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3441⟩,⟨⟨(R u79 Z735 79),(R Z5176 u86 86),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R Z1761 u102 102),Z5806,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2758 53),(R Z7244 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4166 u86 86),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R Z5446 u102 102),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z2193,Z6250,Z2193,Z2193⟩,⟨(R u57 Z3010 57),Z7657,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4522 u39 39) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1322,Z5557,Z1322,Z1322⟩,⟨Z2401,(R Z6534 u30 30),Z2401,Z2401⟩,(R u124 Z3291 124)⟩,⟨⟨Z599,(R (R (R Z5091 u39 39) u86 86) u103 103),Z599,Z599⟩,⟨(R u78 Z1532 78),(R (R Z5727 u39 39) u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u116 Z2645 116),(R Z6945 u64 64),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3501⟩,⟨⟨(R u79 Z751 79),Z5333,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u4 Z1822 4),Z5837,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7387 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4298,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1158 87),(R Z5468 u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2225,Z6326,Z2225,Z2225⟩,⟨(R u124 (R u116 Z3083 116) 124),(R Z7722 u64 64),(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4556 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R (R (R (R Z5653 u39 39) u102 102) u103 103) u106 106),Z1358,Z1358⟩,⟨Z2463,Z6578,Z2463,Z2463⟩,Z3337⟩,⟨⟨(R u79 Z638 79),(R (R Z5131 u86 86) u102 102),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R (R Z5748 u39 39) u103 103),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨(R u116 Z2715 116),(R (R Z7033 u46 46) u64 64),(R u116 Z2715 116),(R u116 Z2715 116)⟩,Z3591⟩,⟨⟨(R u78 Z799 78),(R (R Z5366 u39 39) u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1871,(R Z5914 u30 30),Z1871,Z1871⟩,⟨(R u116 Z2897 116),(R (R Z7449 u30 30) u46 46),(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z843 65),(R Z5373 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5986,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u116 Z2903 116),(R Z7460 u64 64),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u68 Z172 68),Z4316,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1165 87),Z5476,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2235,(R Z6348 u64 64),Z2235,Z2235⟩,⟨(R u124 Z3091 124),(R (R Z7747 u30 30) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4574 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1369,(R (R (R Z5658 u39 39) u102 102) u103 103),Z1369,Z1369⟩,⟨Z2481,(R Z6628 u64 64),Z2481,Z2481⟩,Z3353⟩,⟨⟨(R u78 Z680 78),(R (R (R (R Z5138 u39 39) u86 86) u103 103) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1612 32),(R Z5760 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2726 53),Z7071,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z916 u86 86),Z5395,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z2055 u39 39),(R Z6100 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2932 121),Z7514,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z228,Z4392,Z228,Z228⟩,⟨(R (R Z1234 u86 86) u96 96),Z5508,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u124 Z2274 124),Z6426,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7793 u46 46) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4668,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u32 Z1395 32),(R Z5687 u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2500,(R (R Z6698 u46 46) u64 64),Z2500,Z2500⟩,Z3413⟩,⟨⟨(R u78 Z696 78),(R Z5157 u86 86),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1706,Z5791,Z1706,Z1706⟩,⟨(R u117 Z2745 117),(R Z7141 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3935 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5420 u39 39) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2125 121),(R Z6193 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z7627 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4490 u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R (R Z5541 u39 39) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,(R Z6492 u64 64),Z2334,Z2334⟩,⟨(R Z3232 u64 64),(R Z7847 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4730,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1461,(R (R (R Z5715 u39 39) u103 103) u106 106),Z1461,Z1461⟩,⟨(R Z2582 u52 52),(R (R Z6847 u30 30) u64 64),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3470⟩,⟨⟨(R u79 Z740 79),(R Z5189 u86 86),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1787 u39 39),Z5819,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2763 53),Z7284,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4183 u86 86),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5455 u39 39) u103 103),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2202,Z6274,Z2202,Z2202⟩,⟨(R u57 Z3015 57),(R Z7677 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z384,(R (R Z4530 u39 39) u103 103),Z384,Z384⟩,⟨Z1331,Z5564,Z1331,Z1331⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6546 u30 30),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,(R u124 Z3301 124)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z5104 u39 39) u86 86) u103 103),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1553,(R (R Z5733 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u116 Z2693 116),(R Z6991 u64 64),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3534⟩,⟨⟨(R u79 Z756 79),(R (R (R Z5352 u39 39) u102 102) u103 103),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u4 Z1836 4),Z5843,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7416,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z5380 u106 106),Z859,Z859⟩,⟨Z1936,Z6006,Z1936,Z1936⟩,⟨(R u57 Z2914 57),(R Z7479 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4328 u39 39) u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1178 87),Z5481,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2239,(R Z6361 u30 30),Z2239,Z2239⟩,⟨(R u124 (R u116 Z3095 116) 124),(R (R Z7758 u30 30) u64 64),(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩,⟨⟨Z469,Z4600,Z469,Z469⟩,⟨Z1375,(R (R Z5664 u102 102) u106 106),Z1375,Z1375⟩,⟨Z2485,Z6642,Z2485,Z2485⟩,Z3372⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5142 u39 39) u86 86) u103 103),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5769 u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2731 53),Z7083,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u23 23),Z5399,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6126,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u121 Z2936 121),(R Z7535 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4408,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1244 57),(R Z5525 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u124 Z2287 124),Z6450,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7814 u46 46) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z543,Z4674,Z543,Z543⟩,⟨(R u32 Z1405 32),(R Z5694 u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2505,(R Z6730 u64 64),Z2505,Z2505⟩,Z3420⟩,⟨⟨(R u78 Z700 78),(R Z5165 u86 86),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1723,Z5796,Z1723,Z1723⟩,⟨(R u117 Z2751 117),(R Z7166 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4142 u86 86) u102 102),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),Z5424,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2138,Z6214,Z2138,Z2138⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7640,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4508 u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1310 u30 30),(R Z5545 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2345,Z6502,Z2345,Z2345⟩,Z3237⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5077 u39 39) u86 86) u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1472 u30 30),(R (R Z5719 u39 39) u103 103),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u116 Z2601 116),(R Z6873 u64 64),(R u116 Z2601 116),(R u116 Z2601 116)⟩,Z3485⟩,⟨⟨(R u79 Z744 79),Z5320,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1805,Z5824,Z1805,Z1805⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7306 u64 64),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4258,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R (R Z5459 u39 39) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2212,Z6302,Z2212,Z2212⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7686 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4536 u39 39) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,Z5570,Z1338,Z1338⟩,⟨(R u79 Z2440 79),(R (R Z6554 u30 30) u46 46),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3317⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5108 u86 86),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1566,(R (R Z5738 u39 39) u103 103),Z1566,Z1566⟩,⟨(R u124 (R u116 Z2700 116) 124),(R Z7008 u64 64),(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩,Z3570⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5357 u102 102),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5849,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R (R Z2885 u52 52) u64 64),Z7431,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z885,Z5384,Z885,Z885⟩,⟨(R Z1949 u46 46),(R Z6028 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2920 57),(R Z7487 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4350,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,Z5487,Z1182,Z1182⟩,⟨Z2243,Z6378,Z2243,Z2243⟩,⟨(R u124 Z3101 124),(R (R Z7767 u30 30) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z493,Z4626,Z493,Z493⟩,⟨Z1387,(R (R Z5668 u102 102) u106 106),Z1387,Z1387⟩,⟨Z2491,(R Z6658 u46 46),Z2491,Z2491⟩,Z3380⟩,⟨⟨(R u78 Z688 78),(R (R (R Z5147 u39 39) u86 86) u103 103),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u1 Z1663 1),(R Z5774 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2737 117),Z7107,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3633⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u87 Z956 87),Z5406,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z2082 u102 102),Z6146,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z2940 121),(R Z7551 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z306 u15 15) u23 23) u39 39),Z4419,(R (R (R Z306 u15 15) u23 23) u39 39),(R (R (R Z306 u15 15) u23 23) u39 39)⟩,⟨(R u121 Z1265 121),(R (R (R Z5532 u39 39) u103 103) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2318 u46 46),Z6462,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7833 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4692,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1424 124),(R Z5704 u102 102),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6763 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3427⟩,⟨⟨(R u79 Z732 79),(R Z5171 u86 86),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1735,Z5802,Z1735,Z1735⟩,⟨(R u53 Z2755 53),(R Z7201 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4156 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R (R Z5443 u39 39) u102 102) u103 103),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R Z2159 u46 46),(R Z6232 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2979 121),(R Z7649 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4516 u39 39) u103 103) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,Z5552,Z1316,Z1316⟩,⟨(R u78 Z2384 78),(R Z6530 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3259⟩,⟨⟨(R u68 Z590 68),(R Z5087 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,(R (R Z5724 u39 39) u103 103),Z1497,Z1497⟩,⟨(R Z2634 u52 52),(R Z6900 u64 64),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3495⟩,⟨⟨(R u79 Z748 79),(R Z5330 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1816 u103 103),Z5831,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2817 53),(R (R Z7361 u30 30) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4288,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1100 u30 30),(R Z5464 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2221,Z6314,Z2221,Z2221⟩,⟨(R u121 Z3039 121),Z7702,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4548 u39 39) u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1344,Z5576,Z1344,Z1344⟩,⟨Z2454,(R (R Z6566 u30 30) u64 64),Z2454,Z2454⟩,Z3325⟩,⟨⟨(R u78 Z634 78),(R (R (R (R Z5127 u39 39) u86 86) u102 102) u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R (R Z5743 u39 39) u103 103),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u124 (R u116 Z2707 116) 124),Z7028,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,Z3583⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5363 u39 39) u103 103) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1862 68),Z5859,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2894,Z7441,Z2894,Z2894⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z911 u86 86),Z5390,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2045,Z6070,Z2045,Z2045⟩,⟨(R u57 Z2927 57),Z7506,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4366,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1197 32),Z5498,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2264,(R Z6400 u64 64),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7781 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z520 79),Z4646,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1391,(R Z5681 u102 102),Z1391,Z1391⟩,⟨Z2495,(R Z6674 u46 46),Z2495,Z2495⟩,Z3386⟩,⟨⟨(R u78 Z692 78),(R (R Z5152 u86 86) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1694 65),(R Z5784 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2741 117),Z7119,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),Z5413,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2095 57),(R Z6168 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),(R Z7565 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4474 u102 102) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),(R (R Z5536 u39 39) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2323,(R Z6478 u46 46),Z2323,Z2323⟩,⟨Z3206,(R (R Z7839 u46 46) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u4 Z561 4),Z4714,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1436 124),(R (R (R Z5710 u39 39) u103 103) u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6823,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3443⟩,⟨⟨(R u79 Z736 79),(R Z5177 u86 86),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1762 u106 106),Z5809,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2759 53),(R (R Z7256 u30 30) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4170 u86 86),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1023,(R Z5447 u102 102),Z1023,Z1023⟩,⟨Z2194,(R Z6253 u30 30),Z2194,Z2194⟩,⟨(R u57 Z3011 57),(R Z7659 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4524 u39 39) u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,Z5558,Z1325,Z1325⟩,⟨Z2402,(R Z6537 u30 30),Z2402,Z2402⟩,Z3292⟩,⟨⟨Z618,(R (R Z5092 u86 86) u106 106),Z618,Z618⟩,⟨Z1533,(R (R Z5728 u39 39) u103 103),Z1533,Z1533⟩,⟨(R u116 Z2648 116),(R Z6958 u64 64),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3505⟩,⟨⟨(R u79 Z752 79),Z5334,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1825 4),Z5838,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2843 117),Z7389,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4306,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1160 87),(R Z5469 u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2228,Z6330,Z2228,Z2228⟩,⟨(R u124 (R u116 Z3086 116) 124),(R Z7723 u46 46),(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨Z436,(R Z4558 u106 106),Z436,Z436⟩,⟨Z1361,(R (R (R Z5654 u39 39) u102 102) u103 103),Z1361,Z1361⟩,⟨Z2472,(R Z6597 u64 64),Z2472,Z2472⟩,Z3339⟩,⟨⟨(R u79 Z639 79),(R (R Z5133 u86 86) u102 102),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u87 Z1597 87),(R (R Z5749 u39 39) u103 103),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u53 Z2721 53),(R Z7035 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3593⟩,⟨⟨Z811,(R (R Z5367 u39 39) u103 103),Z811,Z811⟩,⟨(R u53 Z1879 53),Z5970,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u116 Z2898 116),(R (R Z7452 u30 30) u64 64),(R u116 Z2898 116),(R u116 Z2898 116)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R Z5375 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R Z5989 u30 30),Z1925,Z1925⟩,⟨(R u116 Z2904 116),(R Z7467 u64 64),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4322 u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1172 87),Z5477,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2236,Z6350,Z2236,Z2236⟩,⟨(R u124 (R u116 Z3092 116) 124),(R (R Z7753 u30 30) u64 64),(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4584 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1370,(R (R (R Z5659 u39 39) u102 102) u103 103),Z1370,Z1370⟩,⟨Z2482,Z6630,Z2482,Z2482⟩,Z3355⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5139 u39 39) u86 86) u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1614 32),(R Z5763 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2727 53),Z7076,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z5396,Z917,Z917⟩,⟨Z2073,Z6110,Z2073,Z2073⟩,⟨(R u121 Z2933 121),(R Z7521 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z238,Z4398,Z238,Z238⟩,⟨Z1235,(R (R (R Z5521 u39 39) u102 102) u103 103),Z1235,Z1235⟩,⟨(R u124 Z2276 124),Z6430,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7795 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4670,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1396,(R Z5689 u102 102),Z1396,Z1396⟩,⟨Z2502,(R (R Z6700 u46 46) u64 64),Z2502,Z2502⟩,Z3415⟩,⟨⟨(R u78 Z697 78),(R Z5161 u86 86),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1712,Z5792,Z1712,Z1712⟩,⟨(R u117 Z2747 117),(R Z7144 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3671⟩⟩,⟨⟨⟨Z88,(R Z4126 u86 86),Z88,Z88⟩,⟨(R u4 Z987 4),(R Z5421 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2126 121),(R Z6194 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2954 57),(R (R Z7629 u46 46) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4494 u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1282,(R Z5542 u106 106),Z1282,Z1282⟩,⟨Z2339,(R Z6493 u30 30),Z2339,Z2339⟩,⟨(R Z3233 u64 64),(R (R Z7850 u46 46) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4731,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1469 u30 30),(R (R (R Z5716 u39 39) u103 103) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2585,(R Z6852 u46 46),Z2585,Z2585⟩,Z3471⟩,⟨⟨(R u79 Z741 79),(R Z5192 u86 86),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R Z1788 u39 39),Z5821,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2780 117),(R Z7286 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4186 u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5456 u39 39) u103 103),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2207,(R Z6278 u46 46),Z2207,Z2207⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7681 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z387,(R (R Z4532 u39 39) u103 103),Z387,Z387⟩,⟨Z1335,Z5565,Z1335,Z1335⟩,⟨(R u79 Z2431 79),(R Z6549 u30 30),(R u79 Z2431 79),(R u79 Z2431 79)⟩,(R u124 Z3302 124)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5105 u86 86) u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1554 32),(R (R Z5734 u39 39) u103 103),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u124 (R u116 Z2694 116) 124),(R Z6998 u30 30),(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,Z3563⟩,⟨⟨(R u79 Z757 79),(R (R Z5353 u102 102) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u68 Z1848 68),Z5845,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7422 u64 64),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3832,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z5381 u106 106),Z864,Z864⟩,⟨Z1937,Z6010,Z1937,Z1937⟩,⟨(R u57 Z2916 57),(R Z7482 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z182 1),Z4340,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1179 87),Z5483,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2240,(R Z6362 u30 30),Z2240,Z2240⟩,⟨(R u124 (R u116 Z3096 116) 124),(R (R Z7759 u30 30) u46 46),(R u124 (R u116 Z3096 116) 124),(R u124 (R u116 Z3096 116) 124)⟩⟩,⟨⟨(R u78 Z472 78),Z4614,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1376,(R (R Z5665 u102 102) u106 106),Z1376,Z1376⟩,⟨Z2487,(R Z6650 u64 64),Z2487,Z2487⟩,Z3373⟩,⟨⟨(R u78 Z685 78),(R (R (R Z5143 u39 39) u86 86) u103 103),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5770 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2732 53),Z7084,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z5401,Z941,Z941⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z6129 u30 30),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u121 Z2937 121),(R Z7538 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),Z4414,(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨(R u57 Z1248 57),(R Z5526 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2290 u106 106),(R Z6453 u30 30),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7816 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z546,Z4678,Z546,Z546⟩,⟨(R u32 Z1406 32),(R Z5697 u102 102),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2506,Z6733,Z2506,Z2506⟩,Z3422⟩,⟨⟨(R u78 Z701 78),(R Z5167 u86 86),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1726,Z5798,Z1726,Z1726⟩,⟨(R u117 Z2752 117),(R (R Z7169 u46 46) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4146 u39 39) u86 86) u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u116 (R u68 Z1006 68) 116),Z5427,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z2145,(R Z6218 u46 46),Z2145,Z2145⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7642 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4510 u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1311 u30 30),(R Z5547 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2346,Z6510,Z2346,Z2346⟩,Z3243⟩,⟨⟨(R u68 Z586 68),(R Z5080 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,(R (R Z5720 u39 39) u103 103),Z1476,Z1476⟩,⟨(R u116 Z2602 116),(R Z6877 u64 64),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3488⟩,⟨⟨(R u79 Z745 79),Z5323,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u103 103),Z5826,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2806,Z7337,Z2806,Z2806⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4270 u39 39) u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1082,(R (R Z5460 u39 39) u103 103),Z1082,Z1082⟩,⟨Z2216,Z6306,Z2216,Z2216⟩,⟨(R u121 Z3036 121),(R Z7688 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4538 u39 39) u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,Z5571,Z1339,Z1339⟩,⟨(R u79 Z2443 79),(R Z6557 u30 30),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3318⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z5111 u86 86),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u87 Z1590 87),(R (R Z5739 u39 39) u103 103),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u124 (R u116 Z2701 116) 124),(R Z7015 u64 64),(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z3574⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5358 u102 102),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u68 Z1857 68),Z5852,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2890 116),(R Z7433 u64 64),(R u116 Z2890 116),(R u116 Z2890 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3839,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z887,Z5386,Z887,Z887⟩,⟨Z2030,Z6054,Z2030,Z2030⟩,⟨(R u57 Z2921 57),(R Z7500 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4354,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1193 32),Z5490,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2244,Z6382,Z2244,Z2244⟩,⟨Z3105,Z7773,Z3105,Z3105⟩⟩,⟨⟨(R Z514 u15 15),Z4628,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1388,(R (R Z5671 u102 102) u106 106),Z1388,Z1388⟩,⟨Z2492,Z6662,Z2492,Z2492⟩,Z3382⟩,⟨⟨(R u78 Z689 78),(R (R Z5148 u86 86) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1680,(R Z5778 u106 106),Z1680,Z1680⟩,⟨(R u117 Z2738 117),Z7109,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z961 87),Z5407,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2083,Z6150,Z2083,Z2083⟩,⟨(R u121 Z2941 121),(R Z7556 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z4420,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u121 Z1268 121),(R (R Z5533 u39 39) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2319 u46 46),Z6466,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3200,Z7834,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z555 4),Z4694,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1429 124),(R Z5707 u102 102),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6781,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3428⟩,⟨⟨(R u79 Z733 79),(R Z5173 u86 86),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1736,Z5803,Z1736,Z1736⟩,⟨(R u53 Z2756 53),(R Z7214 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4158 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5444 u102 102) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2161 u46 46),Z6234,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2981 121),(R (R Z7651 u30 30) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4518 u39 39) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1317,Z5553,Z1317,Z1317⟩,⟨(R u78 Z2390 78),(R Z6532 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3260⟩,⟨⟨(R u68 Z592 68),(R Z5088 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,(R (R Z5725 u39 39) u103 103),Z1498,Z1498⟩,⟨(R Z2635 u52 52),(R Z6916 u64 64),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3498⟩,⟨⟨(R u79 Z749 79),Z5331,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1817 u103 103),Z5833,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2833 117),(R Z7369 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4290,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1156 87),(R Z5465 u106 106),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2222,Z6318,Z2222,Z2222⟩,⟨(R u121 Z3040 121),(R Z7704 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4550 u39 39) u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,Z5583,Z1347,Z1347⟩,⟨Z2459,(R (R Z6568 u30 30) u64 64),Z2459,Z2459⟩,Z3327⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5128 u86 86) u102 102) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u87 Z1594 87),(R (R Z5745 u39 39) u103 103),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u124 (R u116 Z2709 116) 124),(R Z7030 u64 64),(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩,Z3585⟩,⟨⟨(R u79 Z793 79),(R (R Z5364 u39 39) u103 103),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5862,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨Z2895,(R Z7443 u64 64),Z2895,Z2895⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u86 86),Z5391,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2046,Z6074,Z2046,Z2046⟩,⟨(R u57 Z2928 57),Z7507,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4378 u39 39) u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1200 32),Z5502,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2266 u60 60),(R Z6409 u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7783 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4648,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1392,(R Z5683 u102 102),Z1392,Z1392⟩,⟨Z2496,Z6678,Z2496,Z2496⟩,Z3388⟩,⟨⟨(R u78 Z693 78),(R (R Z5153 u86 86) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1698 65),(R Z5785 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2742 117),(R Z7124 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),Z5414,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2100 57),Z6174,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2945 121),(R Z7577 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4480 u102 102),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),(R (R Z5537 u39 39) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2325,(R Z6489 u64 64),Z2325,Z2325⟩,⟨Z3207,(R Z7841 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u4 Z563 4),Z4718,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1441 u96 96),(R (R (R Z5711 u39 39) u103 103) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6828 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3445⟩,⟨⟨(R u79 Z737 79),(R Z5183 u86 86),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5810,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2760 53),(R Z7261 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4174 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R Z5450 u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2195,(R Z6254 u30 30),Z2195,Z2195⟩,⟨(R u57 Z3012 57),(R Z7666 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4526 u39 39) u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,Z5559,Z1326,Z1326⟩,⟨Z2404,(R Z6538 u30 30),Z2404,Z2404⟩,(R u124 Z3295 124)⟩,⟨⟨Z619,(R Z5095 u86 86),Z619,Z619⟩,⟨(R u78 Z1536 78),(R (R Z5730 u39 39) u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u116 Z2649 116),(R Z6970 u64 64),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3527⟩,⟨⟨(R u79 Z753 79),Z5336,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1827 4),Z5839,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7391 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4310,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1161 87),(R Z5471 u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2230,(R Z6334 u46 46),Z2230,Z2230⟩,⟨(R u124 (R u116 Z3087 116) 124),(R (R Z7729 u46 46) u64 64),(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨Z440,(R Z4560 u106 106),Z440,Z440⟩,⟨Z1363,(R (R (R Z5655 u39 39) u102 102) u103 103),Z1363,Z1363⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6600 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3341⟩,⟨⟨(R u79 Z640 79),(R (R Z5134 u86 86) u102 102),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u79 Z1598 79),(R (R Z5752 u39 39) u103 103),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u53 Z2722 53),Z7038,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3594⟩,⟨⟨(R u1 Z814 1),(R (R Z5369 u39 39) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1881 53),Z5974,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2899,Z7455,Z2899,Z2899⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3828,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R Z5376 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R Z5990 u30 30),Z1928,Z1928⟩,⟨Z2905,(R Z7475 u46 46),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z174 68),(R Z4324 u102 102),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1176 87),Z5479,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2237,Z6354,Z2237,Z2237⟩,⟨(R u124 (R u116 Z3093 116) 124),(R Z7754 u30 30),(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨Z464,(R Z4586 u106 106),Z464,Z464⟩,⟨Z1372,(R (R (R Z5661 u39 39) u102 102) u103 103),Z1372,Z1372⟩,⟨Z2483,Z6634,Z2483,Z2483⟩,Z3357⟩,⟨⟨(R u78 Z682 78),(R (R (R Z5140 u39 39) u86 86) u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1623 32),(R Z5764 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2728 53),Z7079,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z919,Z5397,Z919,Z919⟩,⟨Z2076,Z6118,Z2076,Z2076⟩,⟨(R u121 Z2934 121),(R Z7528 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z244,Z4402,Z244,Z244⟩,⟨(R u57 Z1239 57),(R (R Z5522 u102 102) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2278 124),(R Z6446 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3158,(R Z7807 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z535,Z4671,Z535,Z535⟩,⟨(R u32 Z1399 32),(R Z5692 u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2503,(R Z6706 u64 64),Z2503,Z2503⟩,Z3417⟩,⟨⟨(R u78 Z698 78),(R Z5163 u86 86),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1717,Z5794,Z1717,Z1717⟩,⟨(R u117 Z2748 117),(R Z7151 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4130 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),Z5422,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2128 121),Z6206,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),(R Z7633 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4498 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,(R Z5543 u106 106),Z1288,Z1288⟩,⟨Z2342,(R Z6494 u30 30),Z2342,Z2342⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z580 68),Z4732,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1470 u30 30),(R (R Z5717 u39 39) u103 103),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2598 116),(R Z6855 u64 64),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3472⟩,⟨⟨(R u79 Z742 79),(R (R Z5316 u39 39) u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,Z5822,Z1789,Z1789⟩,⟨(R u117 Z2781 117),(R Z7287 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4188 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5457 u39 39) u103 103),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2208,(R Z6290 u64 64),Z2208,Z2208⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7682 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4533 u39 39) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,Z5566,Z1336,Z1336⟩,⟨(R u79 Z2434 79),(R Z6550 u30 30),(R u79 Z2434 79),(R u79 Z2434 79)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5106 u86 86),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 Z1557 32),(R (R Z5736 u39 39) u103 103),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u116 Z2696 116),(R (R Z7000 u30 30) u64 64),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3566⟩,⟨⟨Z758,(R Z5355 u102 102),Z758,Z758⟩,⟨(R u68 Z1851 68),Z5846,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2883 u64 64),(R Z7424 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z865,Z5382,Z865,Z865⟩,⟨(R Z1945 u46 46),(R Z6014 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2917 57),(R Z7483 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4344,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1180 87),Z5484,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2241,(R Z6364 u30 30),Z2241,Z2241⟩,⟨(R u124 Z3097 124),(R (R Z7762 u30 30) u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z478 78),Z4616,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1381,(R (R Z5666 u102 102) u106 106),Z1381,Z1381⟩,⟨Z2488,(R Z6652 u64 64),Z2488,Z2488⟩,Z3375⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5144 u39 39) u86 86) u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5772 u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2735 53),Z7087,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3629⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z943 u23 23),Z5402,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z6130 u30 30),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u121 Z2938 121),Z7540,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z281,Z4416,Z281,Z281⟩,⟨(R u57 Z1250 57),(R Z5528 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2295,(R Z6454 u30 30),Z2295,Z2295⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7827 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4686,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1418 u60 60),(R Z5698 u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6740,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3424⟩,⟨⟨(R u78 Z702 78),(R Z5168 u86 86),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1729,Z5800,Z1729,Z1729⟩,⟨Z2753,(R Z7187 u64 64),Z2753,Z2753⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4148 u39 39) u86 86) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),Z5429,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2151,Z6222,Z2151,Z2151⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7643 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4512 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1313 u30 30),(R Z5549 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2347,Z6514,Z2347,Z2347⟩,Z3247⟩,⟨⟨(R u68 Z587 68),(R Z5081 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,(R (R Z5721 u39 39) u103 103),Z1495,Z1495⟩,⟨Z2611,(R (R Z6880 u46 46) u64 64),Z2611,Z2611⟩,Z3489⟩,⟨⟨(R u79 Z746 79),Z5325,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1814 u103 103),Z5827,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2807 53),(R Z7342 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4272 u39 39) u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,(R (R Z5462 u39 39) u103 103),Z1088,Z1088⟩,⟨Z2219,(R Z6309 u30 30),Z2219,Z2219⟩,⟨(R u121 Z3037 121),(R (R Z7696 u30 30) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4540 u39 39) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,Z5573,Z1340,Z1340⟩,⟨(R u79 Z2446 79),(R Z6558 u30 30),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3319⟩,⟨⟨(R u78 Z631 78),(R Z5113 u86 86),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u79 Z1591 79),(R (R Z5741 u39 39) u103 103),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u124 (R u116 Z2703 116) 124),(R Z7021 u64 64),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,Z3575⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5359 u102 102),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u68 Z1859 68),Z5855,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2891 116),(R Z7434 u30 30),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z888,Z5388,Z888,Z888⟩,⟨Z2042,(R Z6061 u30 30),Z2042,Z2042⟩,⟨(R u57 Z2922 57),(R Z7502 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4362,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1195,Z5492,Z1195,Z1195⟩,⟨Z2247,(R Z6386 u46 46),Z2247,Z2247⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7775 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4642,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1389,(R Z5679 u102 102),Z1389,Z1389⟩,⟨Z2493,(R Z6670 u64 64),Z2493,Z2493⟩,Z3384⟩,⟨⟨(R u78 Z690 78),(R (R Z5149 u86 86) u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1689 65),(R Z5779 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2739 117),Z7112,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z967,Z5410,Z967,Z967⟩,⟨(R u57 Z2086 57),(R Z6154 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),(R Z7560 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R (R (R Z4470 u39 39) u102 102) u103 103),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u121 Z1270 121),(R (R Z5534 u39 39) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2320 u46 46),Z6470,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3204,(R Z7836 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z557 4),Z4702,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1430 124),(R (R (R Z5708 u39 39) u103 103) u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6787,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3430⟩,⟨⟨(R u79 Z734 79),(R Z5174 u86 86),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5805,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2757 53),(R Z7237 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4160 u86 86),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z5445 u102 102),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z2189,Z6246,Z2189,Z2189⟩,⟨Z2999,Z7654,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4520 u39 39) u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1320,Z5555,Z1320,Z1320⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6533 u30 30),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3263⟩,⟨⟨Z595,(R (R Z5090 u86 86) u102 102),Z595,Z595⟩,⟨Z1499,(R (R Z5726 u39 39) u103 103),Z1499,Z1499⟩,⟨Z2639,(R Z6931 u64 64),Z2639,Z2639⟩,Z3500⟩,⟨⟨(R u79 Z750 79),Z5332,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1818,Z5834,Z1818,Z1818⟩,⟨(R u117 Z2834 117),(R Z7376 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4294,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1157 87),(R Z5466 u106 106),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2224,Z6322,Z2224,Z2224⟩,⟨(R u121 Z3041 121),(R Z7708 u46 46),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4552 u39 39) u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,Z5586,Z1349,Z1349⟩,⟨Z2461,Z6570,Z2461,Z2461⟩,Z3331⟩,⟨⟨(R u79 Z637 79),(R (R Z5130 u86 86) u102 102),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1595 79),(R (R Z5746 u39 39) u103 103),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u124 (R u116 Z2710 116) 124),(R Z7031 u46 46),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z3589⟩,⟨⟨(R u78 Z797 78),(R (R Z5365 u39 39) u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5871,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2896 116),(R Z7444 u30 30),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z914,Z5392,Z914,Z914⟩,⟨(R Z2052 u39 39),Z6078,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2929 57),(R Z7508 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4380 u39 39) u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1215 87),Z5504,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2267 u60 60),(R Z6410 u30 30),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7786 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4650,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1393,(R Z5685 u102 102),Z1393,Z1393⟩,⟨Z2497,(R Z6686 u64 64),Z2497,Z2497⟩,Z3390⟩,⟨⟨(R u78 Z694 78),(R (R Z5155 u86 86) u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u65 Z1700 65),(R Z5788 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2743 117),(R Z7127 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3910,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),Z5417,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2121 121),Z6182,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2951 57),(R (R Z7596 u30 30) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4484 u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),(R (R Z5538 u39 39) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2326,(R Z6490 u64 64),Z2326,Z2326⟩,⟨Z3209,(R Z7843 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u4 Z564 4),Z4720,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,(R (R (R Z5712 u39 39) u103 103) u106 106),Z1447,Z1447⟩,⟨Z2560,(R Z6838 u64 64),Z2560,Z2560⟩,Z3446⟩,⟨⟨(R u79 Z738 79),(R Z5185 u86 86),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5813,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2761 53),(R Z7264 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4181 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),(R Z5453 u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2196,Z6262,Z2196,Z2196⟩,⟨(R u57 Z3013 57),(R Z7672 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4527 u39 39) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,Z5560,Z1328,Z1328⟩,⟨Z2407,(R Z6541 u30 30),Z2407,Z2407⟩,(R u124 Z3296 124)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5101 u86 86),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u78 Z1545 78),(R (R Z5731 u39 39) u103 103),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2659,Z6976,Z2659,Z2659⟩,Z3530⟩,⟨⟨(R u79 Z754 79),Z5338,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u4 Z1831 4),Z5841,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7394 u46 46) u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4312,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1163 87),(R Z5472 u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2233,Z6338,Z2233,Z2233⟩,⟨(R u124 Z3088 124),(R Z7731 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z450,(R Z4564 u106 106),Z450,Z450⟩,⟨Z1364,(R (R (R Z5656 u39 39) u102 102) u103 103),Z1364,Z1364⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6614 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3351⟩,⟨⟨(R u79 Z641 79),(R (R Z5136 u86 86) u102 102),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z5755 u106 106),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R u53 Z2724 53),Z7042,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3595⟩,⟨⟨Z833,(R (R Z5371 u39 39) u103 103),Z833,Z833⟩,⟨(R u117 Z1914 117),Z5978,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2901,(R Z7457 u46 46),Z2901,Z2901⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30942 ok30942)
