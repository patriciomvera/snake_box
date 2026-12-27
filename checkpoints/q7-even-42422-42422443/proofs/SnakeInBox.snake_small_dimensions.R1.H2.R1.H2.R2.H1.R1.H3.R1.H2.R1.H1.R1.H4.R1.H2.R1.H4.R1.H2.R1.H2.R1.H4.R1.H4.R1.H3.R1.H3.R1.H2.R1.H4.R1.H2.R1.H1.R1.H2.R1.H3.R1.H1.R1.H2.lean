import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s25284 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 127005338427555) (lf 8855446063959214129210) (lf 127005338427555) (lf 127005338427555)) (node (lf 5167996939) (lf 14765260832) (lf 5167996939) (lf 5167996939)) (lf 132506789388489)) (node (node (lf 1646761) (lf 1080958477495304236) (lf 1646761) (lf 1646761)) (node (lf 26941189349391) (lf 124805576097828) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192781) (lf 13288128568) (lf 62128917192781) (lf 62128917192781)) (lf 17114718383)) (node (node (lf 12013723795) (lf 139653278638180) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 127552744914956) (lf 33538930286629) (lf 33538930286629)) (lf 12691900407449987383320) (lf 136905775456473)) (node (node (lf 6375612443) (lf 1144034163797213230) (lf 6375612443) (lf 6375612443)) (node (lf 140200551866543) (lf 5903651740395191353366) (lf 140200551866543) (lf 140200551866543)) (lf 843875) (lf 3227943))) (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 1144039663368699980) (lf 7046897705) (lf 7046897705)) (node (lf 12248998395249496195084) (lf 104464611000356) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 909355)) (node (node (lf 7453250302387237781643) (lf 98964972421172) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 124807857881148) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353741) (lf 14898937916) (lf 132506252353741) (lf 132506252353741)) (lf 1085498367919587504)) (node (node (lf 83573018345606) (lf 6641611587432091074604) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638441930791) (lf 738668408241160206) (lf 34638441930791) (lf 34638441930791)) (lf 121510733373595) (lf 1148555360443678942)) (node (node (lf 1318945) (lf 1035926877187260468) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 120956345876502) (lf 1613893) (lf 1613893)) (lf 134705812644005) (lf 3424565))) (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 1144046261780742240) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 990896382766727206) (lf 121509793800333) (lf 121509793800333)) (lf 2056395)) (node (node (lf 11745222795) (lf 123154362794038) (lf 11745222795) (lf 11745222795)) (node (lf 11216124826914660876304) (lf 6493893502061884063756) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5570600981) (lf 8560226107782356140102) (lf 5570600981) (lf 5570600981)) (lf 2023651)) (node (node (lf 14563942553) (lf 1144016571476688940) (lf 14563942553) (lf 14563942553)) (node (lf 66524279136281) (lf 14765113358) (lf 66524279136281) (lf 66524279136281)) (lf 1843423) (lf 3293449)) (node (node (lf 12013838499) (lf 1144039661758087220) (lf 12013838499) (lf 12013838499)) (node (lf 1468229558448218118) (lf 87971265249306) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 108203214782563297027211302) (lf 3195197))) (node (node (node (lf 598057) (lf 3441021) (lf 598057) (lf 598057)) (node (lf 90673421184014633310388236) (lf 124804502323220) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966939847) (lf 108863462883376) (lf 14966939847) (lf 14966939847)) (lf 15906676941)) (node (node (lf 10805715085) (lf 139650459451399) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 90169349013516) (lf 3959857203) (lf 3959857203)) (node (lf 16577716375) (lf 127558247841886) (lf 16577716375) (lf 16577716375)) (lf 7986798647)) (node (node (lf 14832378011) (lf 810743594062610478) (lf 14832378011) (lf 14832378011)) (node (lf 1126004372998078618) (lf 855765297222058004) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1585320401054597152) (lf 3211543)) (node (node (lf 99517413531813) (lf 139653009899574) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352521) (lf 90170691190816) (lf 5973352521) (lf 5973352521)) (lf 62129454227497) (lf 3490125)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 1035923583082487942) (lf 1144039662160740410) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980291) (lf 747687702123823140) (lf 13758980291) (lf 13758980291)) (lf 136905372803273)) (node (node (lf 1812045835) (lf 139649520541740) (lf 1812045835) (lf 1812045835)) (node (lf 25841409253391) (lf 16845668388) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716465226405969936) (lf 1802296) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 62129856913457)) (node (node (lf 7748434236364146507923) (lf 139653412601861) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363464596172608782372) (lf 7010438366023221690382) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16711885001) (lf 136905708437720)) (node (node (lf 4228128783) (lf 8486529190285791756334) (lf 4228128783) (lf 4228128783)) (node (lf 1556656) (lf 84672461881366) (lf 1556656) (lf 1556656)) (lf 1892579) (lf 3440941))) (node (node (node (lf 1597579) (lf 3228009) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 1144046260438564940) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082885) (lf 122056797306916) (lf 114912724082885) (lf 114912724082885)) (lf 13355938164704931299370)) (node (node (lf 9887797121270128132100) (lf 1035926879268028468) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959783715651750) (lf 120959030550590) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353681) (lf 114361960628286) (lf 132506252353681) (lf 132506252353681)) (lf 1085497268139327664)) (node (node (lf 5972893719) (lf 1144009974406823980) (lf 5972893719) (lf 5972893719)) (node (lf 65424767508519) (lf 792711603769704462) (lf 65424767508519) (lf 65424767508519)) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (node (lf 1319065) (lf 1144016572013559860) (lf 1319065) (lf 1319065)) (node (lf 97926681079912863791333380) (lf 104463671476246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9003074085041039229124) (lf 3424567))) (node (node (node (lf 319495) (lf 3539315) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 1144040764490956900) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 990906278371524646) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584194661)) (node (node (lf 3288473615) (lf 136348368306230) (lf 3288473615) (lf 3288473615)) (node (lf 132503030849705) (lf 6051198665889813790732) (lf 132503030849705) (lf 132503030849705)) (node (lf 186922480205844) (lf 14765572166) (lf 186922480205844) (lf 186922480205844)) (lf 2056371)) (node (node (lf 6107127819) (lf 1144034163662995500) (lf 6107127819) (lf 6107127819)) (node (lf 1531963) (lf 84672327663636) (lf 1531963) (lf 1531963)) (lf 17114587355) (lf 3244301)) (node (node (lf 1351717) (lf 1144050656874528820) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 96767358402586) (lf 1630403) (lf 1630403)) (lf 9076870068535266394278) (lf 3350935))) (node (node (node (lf 1253511) (lf 3383707) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 1022401787874983958) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966907023) (lf 8191327243009885143088) (lf 14966907023) (lf 14966907023)) (lf 1957999)) (node (node (lf 14027071633) (lf 139651667558407) (lf 14027071633) (lf 14027071633)) (node (lf 3959840803) (lf 8191147079233580695564) (lf 3959840803) (lf 3959840803)) (lf 1108007568621060246) (lf 2040055)) (node (node (lf 10805747853) (lf 8855247898978539700270) (lf 10805747853) (lf 10805747853)) (node (lf 4094124085) (lf 855765297222090772) (lf 4094124085) (lf 4094124085)) (lf 123710025179345) (lf 3178785)) (node (node (lf 6641602578041397330052) (lf 139653278367798) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 8191147090228696973344) (lf 14027399367) (lf 14027399367)) (lf 108807751456828358694338600) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3490145) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 8412697194487219961932) (lf 3288670247) (lf 3288670247)) (node (lf 1794251) (lf 90163980468260) (lf 1794251) (lf 1794251)) (lf 8855486620552901755048)) (node (node (lf 10403029131) (lf 95666437537838) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 15235072038) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948557) (lf 12751192124) (lf 16174948557) (lf 16174948557)) (lf 13577312605488510795824)) (node (node (lf 10182836929063844724740) (lf 139654083772421) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322458773) (lf 7010456380421731205134) (lf 134702322458773) (lf 134702322458773)) (lf 1117015867454455960) (lf 2089211)) (node (node (lf 4228079639) (lf 8855473078959908634670) (lf 4228079639) (lf 4228079639)) (node (lf 1597507) (lf 87970996813846) (lf 1597507) (lf 1597507)) (lf 59930430971973) (lf 3457327))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1144039664308224090) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 96768163708966) (lf 112713566560397) (lf 112713566560397)) (lf 1941707)) (node (node (lf 112711552835723) (lf 1116991671687872519) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 16846028880) (lf 1450033) (lf 1450033)) (node (lf 679955) (lf 127556100358206) (lf 679955) (lf 679955)) (lf 679987)) (node (node (lf 3825475609) (lf 8486313016404165951532) (lf 3825475609) (lf 3825475609)) (node (lf 65424633159703) (lf 120955809005582) (lf 65424633159703) (lf 65424633159703)) (lf 15101305051) (lf 3416479)) (node (node (lf 1843361) (lf 1144026467618357300) (lf 1843361) (lf 1843361)) (node (lf 918844288368394372) (lf 114359276273686) (lf 918844288368394372) (lf 918844288368394372)) (lf 9003074083391570215076) (lf 3227961))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 1144050660229972070) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027415751) (lf 122056931524646) (lf 14027415751) (lf 14027415751)) (lf 893029)) (node (node (lf 5435957261) (lf 918836583665713159) (lf 5435957261) (lf 5435957261)) (node (lf 11879686313) (lf 990874390789013516) (lf 11879686313) (lf 11879686313)) (node (lf 14967054535) (lf 14765654096) (lf 14967054535) (lf 14967054535)) (lf 9224480056518695862450)) (node (node (lf 12550627475) (lf 1144037462197927980) (lf 12550627475) (lf 12550627475)) (node (lf 11584834534455804051482) (lf 738671706776043540) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 53332690018385) (lf 3162383)) (node (node (lf 88253503491431971867082756) (lf 139650459451446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 8191210137324945391642) (lf 1646665) (lf 1646665)) (lf 1908841) (lf 3342661))) (node (node (node (lf 1253509) (lf 810742499852582956) (lf 1253509) (lf 1253509)) (node (lf 792728653582860428) (lf 1022408385213284378) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 999913480043151502) (lf 127555160834096) (lf 999913480043151502) (lf 999913480043151502)) (lf 16175194343)) (node (node (lf 1812111379) (lf 1026943867054456839) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 882782497342455820) (lf 12148170915) (lf 12148170915)) (lf 1777753) (lf 2039929)) (node (node (lf 87971266199692) (lf 1116988373153005614) (lf 87971266199692) (lf 87971266199692)) (node (lf 1564735) (lf 107762072190996) (lf 1564735) (lf 1564735)) (lf 123709890896033) (lf 3359011)) (node (node (lf 8412526040113757855876) (lf 8265060181606887161914) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270277) (lf 120957016965152) (lf 14564270277) (lf 14564270277)) (lf 136904835916005) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 1144037464345411660) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 855774093315112996) (lf 1679437) (lf 1679437)) (lf 893027)) (node (node (lf 11476787339) (lf 139649654046725) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 15234203704) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101206673) (lf 13288128572) (lf 15101206673) (lf 15101206673)) (lf 132507057856689)) (node (node (lf 810731505810817156) (lf 139654620708869) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 7674566188674247294990) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1558297154224209946) (lf 25502253116)) (node (node (lf 6375858203) (lf 1144050656471875630) (lf 6375858203) (lf 6375858203)) (node (lf 13624713411) (lf 91269531746326) (lf 13624713411) (lf 13624713411)) (lf 13134568224772871192612) (lf 3309873))) (node (node (node (lf 303109) (lf 3441009) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 8486529217773582450784) (lf 3959808043) (lf 3959808043)) (node (lf 130306960662733) (lf 11140530214) (lf 130306960662733) (lf 130306960662733)) (lf 1958091)) (node (node (lf 7527046280383705464964) (lf 139650057429044) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672361) (lf 16846143582) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 14765555780) (lf 14698569923) (lf 14698569923)) (lf 2007267)) (node (node (lf 10805780631) (lf 1008900880973873196) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730988573316399126) (lf 108861181181966) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1826911) (lf 3178761)) (node (node (lf 3422855203) (lf 8855446060660679245876) (lf 3422855203) (lf 3422855203)) (node (lf 1026932878649892996) (lf 127553416003606) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 61029808136231) (lf 3440955))) (node (node (node (lf 204817) (lf 3219847) (lf 204817) (lf 204817)) (node (lf 33538393350157) (lf 124804099702798) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040730823) (lf 999895880608219184) (lf 16040730823) (lf 16040730823)) (lf 892973)) (node (node (lf 9731956877) (lf 1026922978682372154) (lf 9731956877) (lf 9731956877)) (node (lf 16174686353) (lf 7674566187574735667212) (lf 16174686353) (lf 16174686353)) (node (lf 16577667223) (lf 122060286967896) (lf 16577667223) (lf 16577667223)) (lf 136355885383860)) (node (node (lf 14698373275) (lf 8855473077860397006892) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276715) (lf 747678906030800916) (lf 105015911276715) (lf 105015911276715)) (lf 1585320401457315920) (lf 3277077)) (node (node (lf 99517145063587) (lf 1026940568519524406) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047028807) (lf 118757591285786) (lf 7047028807) (lf 7047028807)) (lf 66528037642343) (lf 3293511))) (node (node (node (lf 1384593) (lf 1008900883591462956) (lf 1384593) (lf 1384593)) (node (lf 1062944631225090188) (lf 124805307662368) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978770662473870) (lf 120959030247480) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17114718439)) (node (node (lf 10403094675) (lf 1035953267547095140) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 114358605185036) (lf 1482805) (lf 1482805)) (lf 8120901705) (lf 1693419988264484952)) (node (node (lf 120957017686156) (lf 1144016571610906670) (lf 120957017686156) (lf 120957017686156)) (node (lf 4228309039) (lf 118757188632596) (lf 4228309039) (lf 4228309039)) (lf 1013431976714698912) (lf 3260709)) (node (node (lf 88858040197222780681601030) (lf 8412697184591615311930) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 107762877497376) (lf 15638143177) (lf 15638143177)) (lf 132506789404841) (lf 3277145))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 548869) (lf 548869)) (node (lf 783718705347707014) (lf 1144037463137452090) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107521091) (lf 122056528871456) (lf 6107521091) (lf 6107521091)) (lf 132506789388457)) (node (node (lf 7379454317793767374980) (lf 1080958477629521964) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 1130511269615927332) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192777) (lf 13959299128) (lf 62128917192777) (lf 62128917192777)) (lf 1958063)) (node (node (lf 14161207443) (lf 139653278367751) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286613) (lf 81373390077966) (lf 33538930286613) (lf 33538930286613)) (lf 15101272265) (lf 136905641238745)) (node (node (lf 2214780943) (lf 8412724199592309817390) (lf 2214780943) (lf 2214780943)) (node (lf 139650796044462) (lf 7010456384819777716246) (lf 139650796044462) (lf 139650796044462)) (lf 811075) (lf 3260711))) (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 8855473095452583051340) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386380) (lf 114360215797796) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 811083)) (node (node (lf 1155085) (lf 837768495663366196) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 127558583386172) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556881) (lf 15570108476) (lf 123709085556881) (lf 123709085556881)) (lf 8892402629997261095088)) (node (node (lf 1677910037) (lf 8264925065921484406828) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930775) (lf 90169483231246) (lf 34638441930775) (lf 34638441930775)) (lf 122610245066907) (lf 1148555360443678910)) (node (node (lf 6509830169) (lf 139650056765492) (lf 6509830169) (lf 6509830169)) (node (lf 6778560579) (lf 10066821142) (lf 6778560579) (lf 6778560579)) (lf 128108474179749) (lf 3473717))) (node (node (node (lf 1613957) (lf 3424627) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 1144050659827318880) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 104464745218086) (lf 130305886822541) (lf 130305886822541)) (lf 2056363)) (node (node (lf 783705509597364358) (lf 125353251864630) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702701) (lf 639588116927201292) (lf 11879702701) (lf 11879702701)) (node (lf 5973254165) (lf 114362497499206) (lf 5973254165) (lf 5973254165)) (lf 2023635)) (node (node (lf 972865490711134356) (lf 8043699245025388494892) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11511025036863824265240) (lf 122055320911886) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 17114603743) (lf 3326217)) (node (node (lf 11476983971) (lf 8855473082258443518004) (lf 11476983971) (lf 11476983971)) (node (lf 1646791) (lf 738675005310926874) (lf 1646791) (lf 1646791)) (lf 131407277777063) (lf 3244349))) (node (node (node (lf 79791760605869320014184452) (lf 3473789) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 124804502355988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13624729743) (lf 7969930285327948841008) (lf 13624729743) (lf 13624729743)) (lf 15906676909)) (node (node (lf 11879456909) (lf 981896874993221639) (lf 11879456909) (lf 11879456909)) (node (lf 3557187619) (lf 747674507984289804) (lf 3557187619) (lf 3557187619)) (lf 16577519767) (lf 1684412239321022518)) (node (node (lf 10403094669) (lf 8043591159733843034158) (lf 10403094669) (lf 10403094669)) (node (lf 1126004372998013082) (lf 972858889278521364) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 123710025212121) (lf 3227927)) (node (node (lf 125905692598437) (lf 1035953265466703926) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047094345) (lf 91270202834976) (lf 7047094345) (lf 7047094345)) (lf 66527500738633) (lf 3211601)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 1144040761672384570) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698520779) (lf 91270471270436) (lf 14698520779) (lf 14698520779)) (lf 136905372803241)) (node (node (lf 2885787659) (lf 139649519812615) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 124805710282790) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716473473078722576) (lf 14898937912) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 62129454063665)) (node (node (lf 1220629) (lf 139653412855910) (lf 1220629) (lf 1220629)) (node (lf 11363464596172608782356) (lf 990874390923231246) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16711884953) (lf 1121531563521933528)) (node (node (lf 6375612431) (lf 8855464071760653877294) (lf 6375612431) (lf 6375612431)) (node (lf 1556640) (lf 7010483406417541988374) (lf 1556640) (lf 1556640)) (lf 1859779) (lf 3457325))) (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 1144050658485141580) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301387) (lf 127554355527716) (lf 121510062301387) (lf 121510062301387)) (lf 1958125)) (node (node (lf 9887797121270329483268) (lf 1080962875541815348) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781442908838841073806) (lf 12751495230) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609772716176) (lf 990910678028714046) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 974931)) (node (node (lf 2214797333) (lf 810742494550982700) (lf 2214797333) (lf 2214797333)) (node (lf 30239992635415) (lf 96766553096206) (lf 30239992635415) (lf 30239992635415)) (lf 9224362949183415074970) (lf 3162371)) (node (node (lf 15100813465) (lf 8043699249423435006004) (lf 15100813465) (lf 15100813465)) (node (lf 112713432342723) (lf 990899680227917846) (lf 112713432342723) (lf 112713432342723)) (lf 9003074085041039229092) (lf 3522871))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 1144046262049177700) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 114360350015526) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 925805)) (node (node (lf 5435957263) (lf 17046741046) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 7231790286609372577804) (lf 11879702673) (lf 11879702673)) (node (lf 186922882859028) (lf 127556637229126) (lf 186922882859028) (lf 186922882859028)) (lf 1859795)) (node (node (lf 6107389979) (lf 8412724198492798189612) (lf 6107389979) (lf 6107389979)) (node (lf 34638710399003) (lf 720657307998093332) (lf 34638710399003) (lf 34638710399003)) (lf 17114587355) (lf 3260685)) (node (node (lf 55528894275619) (lf 1008908577555300406) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 10335223834) (lf 15503777987) (lf 15503777987)) (lf 8781695141208057757862) (lf 3547567))) (node (node (node (lf 1384583) (lf 8925921287) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 1022408384944848918) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040648847) (lf 118759067680816) (lf 16040648847) (lf 16040648847)) (lf 7584211047)) (node (node (lf 14027202705) (lf 139651668041804) (lf 14027202705) (lf 14027202705)) (node (lf 3959840787) (lf 96766418878476) (lf 3959840787) (lf 3959840787)) (lf 1108004269683425430) (lf 17114783975)) (node (node (lf 14832378005) (lf 1144013273075974190) (lf 14832378005) (lf 14832378005)) (node (lf 4094124077) (lf 120956211658772) (lf 4094124077) (lf 4094124077)) (lf 123710025113761) (lf 3211553)) (node (node (lf 8412490009117514285188) (lf 139653412601910) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270279) (lf 96767761055776) (lf 14564270279) (lf 14564270279)) (lf 108807751488355205487591464) (lf 3375445)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 1144034165810479180) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 855774093315080228) (lf 1663115) (lf 1663115)) (lf 9150634525732254580904)) (node (node (lf 11476770955) (lf 837765197128482862) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 16845684774) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101206729) (lf 120959432949820) (lf 15101206729) (lf 15101206729)) (lf 13577312604388730732592)) (node (node (lf 10268876947) (lf 139654083944560) (lf 10268876947) (lf 10268876947)) (node (lf 99517749035156) (lf 990876589946519566) (lf 99517749035156) (lf 99517749035156)) (lf 1794139) (lf 2056411)) (node (node (lf 6375563287) (lf 9150620984139798331438) (lf 6375563287) (lf 6375563287)) (node (lf 4765294659) (lf 738672806287671318) (lf 4765294659) (lf 4765294659)) (lf 57731139018789) (lf 3522863))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 1144040763819868250) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301381) (lf 91263492096038) (lf 121510062301381) (lf 121510062301381)) (lf 1941675)) (node (node (lf 11611021453) (lf 139650056749061) (lf 11611021453) (lf 11611021453)) (node (lf 26941189365801) (lf 16846094424) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794259) (lf 7969930296323065118788) (lf 1794259) (lf 1794259)) (lf 1666396739890462770)) (node (node (lf 5972959257) (lf 8855247897879028072492) (lf 5972959257) (lf 5972959257)) (node (lf 93694038668630720082395158) (lf 9529950222) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14832853197) (lf 3514795)) (node (node (lf 1335331) (lf 8486484157588052852788) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 118757322850326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1892455) (lf 3277113))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 33538124898317) (lf 1144050660901060720) (lf 33538124898317) (lf 33538124898317)) (node (lf 14966989003) (lf 127554489745446) (lf 14966989003) (lf 14966989003)) (lf 7315693645)) (node (node (lf 3288604689) (lf 1008908580038639674) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 82472767504396) (lf 11879686289) (lf 11879686289)) (node (lf 16577716441) (lf 122059750096976) (lf 16577716441) (lf 16577716441)) (lf 16712114405)) (node (node (lf 14698111123) (lf 8855464070661142249516) (lf 14698111123) (lf 14698111123)) (node (lf 11584834534455803985946) (lf 7010501419716539875348) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 53332690018337) (lf 3178773)) (node (node (lf 88255274414891845003001860) (lf 1026932871938015286) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 104463939911706) (lf 4899528773) (lf 4899528773)) (lf 62129454243941) (lf 3162439))) (node (node (node (lf 1384581) (lf 94566925910060) (lf 1384581) (lf 1384581)) (node (lf 1062946280693907620) (lf 124804904976410) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1071971074081079438) (lf 104457765879864) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 17114734831)) (node (node (lf 1812127763) (lf 139653010202720) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 999876089398919180) (lf 12148170899) (lf 12148170899)) (lf 6510288969) (lf 66528440295513)) (node (node (lf 120957017735316) (lf 139649654112302) (lf 120957017735316) (lf 120957017735316)) (node (lf 34638576148527) (lf 108861583835156) (lf 34638576148527) (lf 34638576148527)) (lf 123709622460577) (lf 3178789)) (node (node (lf 1368103) (lf 8412634134196832010298) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 10737909792) (lf 15638012101) (lf 15638012101)) (lf 128108608659657) (lf 3178841)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 8486529206778466173004) (lf 7046766629) (lf 7046766629)) (node (lf 42336231399437) (lf 120957285400612) (lf 42336231399437) (lf 42336231399437)) (lf 893003)) (node (node (lf 13624270987) (lf 139649654759470) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 127558583386168) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948497) (lf 13959299132) (lf 16174948497) (lf 16174948497)) (lf 132507057660081)) (node (node (lf 1237015) (lf 139654620815480) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 990879888481452046) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1558295504352788506) (lf 3113020)) (node (node (lf 4228046863) (lf 837768490630168628) (lf 4228046863) (lf 4228046863)) (node (lf 14161584323) (lf 96767089967126) (lf 14161584323) (lf 14161584323)) (lf 130307766132933) (lf 3195187))) (node (node (node (lf 565253) (lf 3457393) (lf 565253) (lf 565253)) (node (lf 3154468875) (lf 8855464099248444571744) (lf 3154468875) (lf 3154468875)) (node (lf 121510062301325) (lf 882796790993616934) (lf 121510062301325) (lf 121510062301325)) (lf 1958059)) (node (node (lf 3154255887) (lf 102263507337270) (lf 3154255887) (lf 3154255887)) (node (lf 62125695672337) (lf 15571116136) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 122058944790596) (lf 14698569875) (lf 14698569875)) (lf 2007251)) (node (node (lf 14563877015) (lf 1026915279751790636) (lf 14563877015) (lf 14563877015)) (node (lf 31339772813353) (lf 990906276760911886) (lf 31339772813353) (lf 31339772813353)) (lf 6510338139) (lf 3211529)) (node (node (lf 87650737709102135901454371) (lf 1144037462734798900) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1630279) (lf 7010483408616565243930) (lf 1630279) (lf 1630279)) (lf 108203214782563847118798918) (lf 3473723))) (node (node (node (lf 335889) (lf 3375485) (lf 335889) (lf 335889)) (node (lf 33538124849165) (lf 15234875406) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027382927) (lf 11811651632) (lf 14027382927) (lf 14027382927)) (lf 16175177957)) (node (node (lf 10805715087) (lf 1035930177802911802) (lf 10805715087) (lf 10805715087)) (node (lf 8855234388183685070992) (lf 87970325725196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14967005335) (lf 127557845188696) (lf 14967005335) (lf 14967005335)) (lf 2023543)) (node (node (lf 981886983751221386) (lf 1144040760732860460) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911276699) (lf 990883187419037716) (lf 105015911276699) (lf 105015911276699)) (lf 12986944728738332016672) (lf 3293461)) (node (node (lf 99517413499043) (lf 139652607197238) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416069) (lf 14765211674) (lf 5436416069) (lf 5436416069)) (lf 62129454243881) (lf 3342663))) (node (node (node (lf 1646737) (lf 1026915281966759980) (lf 1646737) (lf 1646737)) (node (lf 1062946280693858444) (lf 16845635616) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712209) (lf 12751192120) (lf 1712209) (lf 1712209)) (lf 1958119)) (node (node (lf 12013707411) (lf 1117018060839911524) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834789) (lf 118756651761676) (lf 33538661834789) (lf 33538661834789)) (lf 8120901657) (lf 1693419988264484920)) (node (node (lf 2214813719) (lf 8265060175009817395246) (lf 2214813719) (lf 2214813719)) (node (lf 12819325103) (lf 14765162516) (lf 12819325103) (lf 12819325103)) (lf 1013431976446263456) (lf 3309861)) (node (node (lf 88859811084653856798556166) (lf 1144034164602519610) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 108862389141536) (lf 1663051) (lf 1663051)) (lf 136904835915977) (lf 3293529))))) (node (node (node (node (node (lf 155655) (lf 3473755) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 8855464078357723643962) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107521035) (lf 127554087092256) (lf 6107521035) (lf 6107521035)) (lf 136904835899593)) (node (node (lf 1138699) (lf 1116987274514333740) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 1044959919126413348) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192721) (lf 120960775290936) (lf 62128917192721) (lf 62128917192721)) (lf 1974385)) (node (node (lf 12013756563) (lf 139653278654564) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 5682272792713718054926) (lf 31339638464533) (lf 31339638464533)) (lf 16711950553) (lf 1121531563521933528)) (node (node (lf 4228128791) (lf 8855446057362144362542) (lf 4228128791) (lf 4228128791)) (node (lf 12819243169) (lf 990876590483390486) (lf 12819243169) (lf 12819243169)) (lf 811043) (lf 3309863))) (node (node (node (lf 1204363) (lf 3539303) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 9150621000632472748108) (lf 11879653543) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 118758262374436) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 811051)) (node (node (lf 9887652990688889487364) (lf 1026919680013271092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015105872015) (lf 1859644) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579089) (lf 107764890763326) (lf 132505178579089) (lf 132505178579089)) (lf 1085498367919390896)) (node (node (lf 2214797335) (lf 8486285994806401679404) (lf 2214797335) (lf 2214797335)) (node (lf 65425170178103) (lf 7305658328797149446158) (lf 65425170178103) (lf 65425170178103)) (lf 122610245001371) (lf 1148555360443547838)) (node (node (lf 6509830161) (lf 8264979113515059462196) (lf 6509830161) (lf 6509830161)) (node (lf 6778593349) (lf 990896381692985366) (lf 6778593349) (lf 6778593349)) (lf 130307497435301) (lf 3359031))) (node (node (node (lf 122887) (lf 3473779) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 8855473108646722584676) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 990899681301659686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1663147)) (node (node (lf 1140973581) (lf 125353386082358) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849709) (lf 7674485122781442850828) (lf 132503030849709) (lf 132503030849709)) (node (lf 186922882973764) (lf 8560262136579375169606) (lf 186922882973764) (lf 186922882973764)) (lf 2023603)) (node (node (lf 1269787) (lf 8265060173910305767468) (lf 1269787) (lf 1269787)) (node (lf 11511308765289750265880) (lf 127552879132686) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 17114603743) (lf 3178765)) (node (node (lf 12013854883) (lf 1144040761269731380) (lf 12013854883) (lf 12013854883)) (node (lf 15503794375) (lf 90170288537626) (lf 15503794375) (lf 15503794375)) (lf 128108608413863) (lf 3277117))) (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 1130511268542185492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966939791) (lf 8191291214212866113584) (lf 14966939791) (lf 14966939791)) (lf 15906480301)) (node (node (lf 14026940557) (lf 139651667558405) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 91268860657676) (lf 3959873587) (lf 3959873587)) (lf 1108007568621060294) (lf 17114800375)) (node (node (lf 14832328853) (lf 8264952088618760306734) (lf 14832328853) (lf 14832328853)) (node (lf 1126002723126591642) (lf 120956211626004) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 123710025212113) (lf 3277079)) (node (node (lf 125906229469349) (lf 1080989262411497526) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047159881) (lf 7674638256163890004000) (lf 7047159881) (lf 7047159881)) (lf 66527500738601) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 1144046259230605370) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 8191147092427720228900) (lf 13758980235) (lf 13758980235)) (lf 9150666052579048063176)) (node (node (lf 1812062219) (lf 139649520558124) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 124805710315558) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432137) (lf 15570108472) (lf 14027432137) (lf 14027432137)) (lf 13577312605488510992464)) (node (node (lf 3556941843) (lf 139653412601863) (lf 3556941843) (lf 3556941843)) (node (lf 11363464594523139899412) (lf 82472901722126) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 136904298930377) (lf 136905708339416)) (node (node (lf 6375858209) (lf 9150611976940543574062) (lf 6375858209) (lf 6375858209)) (node (lf 12752126112) (lf 990879889018322966) (lf 12752126112) (lf 12752126112)) (lf 1859747) (lf 3522861))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 1144037465284935770) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 792724797640802342) (lf 114912724082829) (lf 114912724082829)) (lf 1941731)) (node (node (lf 11610988683) (lf 1080962875676033076) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715651726) (lf 15235268670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 118760007204926) (lf 1728595) (lf 1728595)) (lf 974899)) (node (node (lf 3825410069) (lf 8264952087519248678956) (lf 3825410069) (lf 3825410069)) (node (lf 34638307581975) (lf 120955808972814) (lf 34638307581975) (lf 34638307581975)) (lf 9224371956382669815962) (lf 3227907)) (node (node (lf 1319057) (lf 8265060178308352278580) (lf 1319057) (lf 1319057)) (node (lf 125907840311491) (lf 107762206408726) (lf 125907840311491) (lf 125907840311491)) (lf 8707908163813707907236) (lf 3178809))) (node (node (node (lf 1171591) (lf 3309943) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 1144050660095754340) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 118758396592166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584194637)) (node (node (lf 2214731789) (lf 17046093831) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 81373255860236) (lf 16174686383) (lf 16174686383)) (node (lf 14967054547) (lf 8560262142076933308496) (lf 14967054547) (lf 14967054547)) (lf 1859763)) (node (node (lf 50031738707987) (lf 8486511174787770613804) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064487963) (lf 7969714097152671875092) (lf 33539064487963) (lf 33539064487963)) (lf 2089183) (lf 3293453)) (node (node (lf 55528894308389) (lf 1026922976333217846) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503777987) (lf 120956614311962) (lf 15503777987) (lf 15503777987)) (lf 9076843046387410583718) (lf 3490115))) (node (node (node (lf 1646727) (lf 17046740999) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 124804636573718) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845455) (lf 14765391920) (lf 16040845455) (lf 16040845455)) (lf 7584210991)) (node (node (lf 1204243) (lf 139652607549530) (lf 1204243) (lf 1204243)) (node (lf 92484965266054652776169490) (lf 120955674755084) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1108007568620961942) (lf 2089207)) (node (node (lf 14832377997) (lf 1026916379263418414) (lf 14832377997) (lf 14832377997)) (node (lf 4094074925) (lf 9932603412) (lf 4094074925) (lf 4094074925)) (lf 123709890961617) (lf 3244321)) (node (node (lf 8412526037914533249156) (lf 139654083772470) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 972865486348288032) (lf 15638012103) (lf 15638012103)) (lf 108807751488355205353373736) (lf 3424597)))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 8412724216084984234060) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 120957285367844) (lf 14698504387) (lf 14698504387)) (lf 9150666052579047833768)) (node (node (lf 13624254603) (lf 1026916381478387758) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155307) (lf 124806381404208) (lf 105015240155307) (lf 105015240155307)) (node (lf 16174948553) (lf 13153894460) (lf 16174948553) (lf 16174948553)) (lf 132507192074417)) (node (node (lf 12147925139) (lf 139654083772423) (lf 12147925139) (lf 12147925139)) (node (lf 134152566751396) (lf 84671925010446) (lf 134152566751396) (lf 134152566751396)) (lf 1558297154224275530) (lf 2056379)) (node (node (lf 4228079631) (lf 1144040760867078190) (lf 4228079631) (lf 4228079631)) (node (lf 97322144410151951708749891) (lf 90170020102166) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 13134568226422340206660) (lf 3211569))) (node (node (node (lf 106501) (lf 3375473) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 1144046261378089050) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323589) (lf 120957419585574) (lf 130306155323589) (lf 130306155323589)) (lf 1958115)) (node (node (lf 13758505101) (lf 139650057412660) (lf 13758505101) (lf 13758505101)) (node (lf 26941189365777) (lf 1802339) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728707) (lf 8560226106682844512324) (lf 1728707) (lf 1728707)) (lf 2023669)) (node (node (lf 5973155865) (lf 1144013272941756460) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 104463134605326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15101305037) (lf 3547567)) (node (node (lf 2617548835) (lf 1144034164199866420) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 14765178902) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 65427989127207) (lf 3309881))) (node (node (node (lf 598023) (lf 3449251) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 124803965485068) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027415695) (lf 1044931877552980016) (lf 14027415695) (lf 14027415695)) (lf 7315693613)) (node (node (lf 5436088337) (lf 1008908580172857402) (lf 5436088337) (lf 5436088337)) (node (lf 16174686381) (lf 84671790792716) (lf 16174686381) (lf 16174686381)) (node (lf 14967054487) (lf 127557308317776) (lf 14967054487) (lf 14967054487)) (lf 16712114357)) (node (node (lf 12550627467) (lf 9150611975841031946284) (lf 12550627467) (lf 12550627467)) (node (lf 11584825526706189451290) (lf 990882087907393556) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 53332689952801) (lf 3195157)) (node (node (lf 88255274414894044227608580) (lf 139651667558454) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436416071) (lf 107762474844186) (lf 5436416071) (lf 5436416071)) (lf 66527500755045) (lf 3227975))) (node (node (node (lf 1646725) (lf 837764097616855084) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 124804905009178) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065159822) (lf 14764441656) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1974511)) (node (node (lf 3422773267) (lf 139653009899527) (lf 3422773267) (lf 3422773267)) (node (lf 12550824099) (lf 9395732492) (lf 12550824099) (lf 12550824099)) (lf 8120967257) (lf 66528440295481)) (node (node (lf 120957017735308) (lf 8264979110216524578862) (lf 120957017735308) (lf 120957017735308)) (node (lf 4228341815) (lf 8560226080294565445652) (lf 4228341815) (lf 4228341815)) (lf 8302034753247350751392) (lf 3195173)) (node (node (lf 30239321546787) (lf 1144026468021010490) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564335817) (lf 8191210140623480274976) (lf 14564335817) (lf 14564335817)) (lf 136905372803303) (lf 3211609)))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 8855464088253328293964) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 999889283538452516) (lf 44535388872717) (lf 44535388872717)) (lf 892971)) (node (node (lf 11476885643) (lf 139649654046727) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221927) (lf 2056248) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085556937) (lf 14496235580) (lf 123709085556937) (lf 123709085556937)) (lf 132506789224625)) (node (node (lf 10256632912558071889926) (lf 139654620708871) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 134152566636692) (lf 87970459942926) (lf 134152566636692) (lf 134152566636692)) (lf 122610379350171) (lf 25502253116)) (node (node (lf 6375530511) (lf 981883680853508148) (lf 6375530511) (lf 6375530511)) (node (lf 14161600707) (lf 120956345843734) (lf 14161600707) (lf 14161600707)) (lf 130307766132901) (lf 3277107))) (node (node (node (lf 1155205) (lf 3482023) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 1144039664710877280) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 120957419618342) (lf 130306155323533) (lf 130306155323533)) (lf 1859787)) (node (node (lf 9961448974183116652550) (lf 112159112134710) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11215841098488869093392) (lf 5903597691702104670220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973368901) (lf 7969930297422576746566) (lf 5973368901) (lf 5973368901)) (lf 2007219)) (node (node (lf 10805780629) (lf 139649519894572) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136309) (lf 114358739402766) (lf 66524279136309) (lf 66524279136309)) (lf 15101321435) (lf 3227913)) (node (node (lf 11208532131) (lf 8486529193584326639668) (lf 11208532131) (lf 11208532131)) (node (lf 1468213065706651654) (lf 990879889286758426) (lf 1468213065706651654) (lf 1468213065706651654)) (lf 108203214782563847118798886) (lf 3506491))) (node (node (node (lf 598033) (lf 3391869) (lf 598033) (lf 598033)) (node (lf 59927477723173) (lf 16845488142) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040845521) (lf 104465416306736) (lf 16040845521) (lf 16040845521)) (lf 16175177933)) (node (node (lf 11879456911) (lf 139650459451397) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 738667308729532428) (lf 1466419) (lf 1466419)) (node (lf 14161600663) (lf 14899970142) (lf 14161600663) (lf 14161600663)) (lf 8121147495)) (node (node (lf 10805797013) (lf 1144046258291081260) (lf 10805797013) (lf 10805797013)) (node (lf 105015911211163) (lf 91269397528596) (lf 105015911211163) (lf 105015911211163)) (lf 1585320401457315872) (lf 3326229)) (node (node (lf 125905692565667) (lf 1026943867054456886) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286981) (lf 122056126218266) (lf 5973286981) (lf 5973286981)) (lf 66527500755017) (lf 3440973))) (node (node (node (lf 1384601) (lf 1026915282100977708) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 1022408385884373028) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 120959432949816) (lf 53331750395977) (lf 53331750395977)) (lf 16040911023)) (node (node (lf 14161191059) (lf 1117018059967332359) (lf 14161191059) (lf 14161191059)) (node (lf 33538661834773) (lf 14765096972) (lf 33538661834773) (lf 33538661834773)) (lf 66526963769417) (lf 1693419988264353848)) (node (node (lf 2214813711) (lf 8855355985369596788782) (lf 2214813711) (lf 2214813711)) (node (lf 17114325179) (lf 122055723565076) (lf 17114325179) (lf 17114325179)) (lf 1013430876934635680) (lf 3162407)) (node (node (lf 88859811120682653817520134) (lf 8412724206189379584058) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5167996995) (lf 114359947362336) (lf 5167996995) (lf 5167996995)) (lf 136904835915945) (lf 3342681))))) (node (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 1035920284480454790) (lf 9150611983537613340730) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679563) (lf 747687701855387684) (lf 1679563) (lf 1679563)) (lf 136904835899561)) (node (node (lf 1006739467) (lf 139649519812613) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 15235055652) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396644407632368042000) (lf 14496235576) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 62129856913489)) (node (node (lf 14161240211) (lf 1117019160351539302) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 5903633721598635327502) (lf 33538661720085) (lf 33538661720085)) (lf 15101272217) (lf 136905708437736)) (node (node (lf 6375612439) (lf 1144037462332145710) (lf 6375612439) (lf 6375612439)) (node (lf 12752126112) (lf 8191048005539336503318) (lf 12752126112) (lf 12752126112)) (lf 1876195) (lf 3375405))) (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 1144040762880344140) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531337228) (lf 14765293604) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 614443)) (node (node (lf 9887797105876965343236) (lf 1026919680147488820) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7010555477762724118670) (lf 2056252) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353737) (lf 108864402407486) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367650955440)) (node (node (lf 3825410071) (lf 8855220876281263800364) (lf 3825410071) (lf 3825410071)) (node (lf 31339772698647) (lf 91268994875406) (lf 31339772698647) (lf 31339772698647)) (lf 9224371956933029675210) (lf 1148555359906676926)) (node (node (lf 1297089471455625232) (lf 8412553066105004310580) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 6778626117) (lf 8191210135125922136086) (lf 6778626117) (lf 6778626117)) (lf 134705543946405) (lf 3408183))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 9150621013826612281444) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 108862791794726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9224444023323630321834)) (node (node (lf 2214731791) (lf 126452763508790) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 78074720927756) (lf 11879702697) (lf 11879702697)) (node (lf 186922882973716) (lf 118760544075846) (lf 186922882973716) (lf 186922882973716)) (lf 2056403)) (node (node (lf 6107127827) (lf 1144026467081486380) (lf 6107127827) (lf 6107127827)) (node (lf 11511308765289616048152) (lf 82473304375316) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1827035) (lf 3195149)) (node (node (lf 8338730055520019054755) (lf 1144046258827952180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503794375) (lf 91269800181786) (lf 15503794375) (lf 15503794375)) (lf 9076870068535266394310) (lf 3309885))) (node (node (node (lf 1187975) (lf 3539325) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 16845537300) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845511) (lf 114361021104176) (lf 16040845511) (lf 16040845511)) (lf 1080994217999302828)) (node (node (lf 11879587985) (lf 139651668025420) (lf 11879587985) (lf 11879587985)) (node (lf 3691405331) (lf 7674638245168773726220) (lf 3691405331) (lf 3691405331)) (lf 999917878626533526) (lf 16712130791)) (node (node (lf 14832328845) (lf 8486313017503677579310) (lf 14832328845) (lf 14832328845)) (node (lf 33539064504365) (lf 9932570644) (lf 33539064504365) (lf 33539064504365)) (lf 123710025212065) (lf 3293463)) (node (node (lf 125906229502117) (lf 1117018059967332406) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 7969786161343779700768) (lf 13490512069) (lf 13490512069)) (lf 66528037642313) (lf 3260753)))) (node (node (node (node (lf 548883) (lf 3473761) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 1144050657277182010) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 96768029491236) (lf 1663171) (lf 1663171)) (lf 9150666052579048063144)) (node (node (lf 9597722763) (lf 810743599364210734) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 1044959919260631078) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206733) (lf 120959030247484) (lf 15101206733) (lf 15101206733)) (lf 13577312605488510992432)) (node (node (lf 3556974613) (lf 139653412872294) (lf 3556974613) (lf 3556974613)) (node (lf 99517816152213) (lf 5903651735997144842254) (lf 99517816152213) (lf 99517816152213)) (lf 136904298930329) (lf 136905574121688)) (node (node (lf 1812127759) (lf 1144039661355434030) (lf 1812127759) (lf 1812127759)) (node (lf 1441952) (lf 8191075027137100775446) (lf 1441952) (lf 1441952)) (lf 1876069) (lf 3440943))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 1044931881915957412) (lf 9150612001129799385178) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 121509793849541) (lf 8560081975002093977638) (lf 121509793849541) (lf 121509793849541)) (lf 2056429)) (node (node (lf 13758472331) (lf 1116991672560844852) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715618958) (lf 16845881406) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 745555) (lf 14765506622) (lf 745555) (lf 745555)) (lf 811091)) (node (node (lf 5972893717) (lf 8412526040109193527340) (lf 5972893717) (lf 5972893717)) (node (lf 65425170161703) (lf 9529917454) (lf 65425170161703) (lf 65425170161703)) (lf 123709890977997) (lf 3260675)) (node (node (lf 15100813457) (lf 8855355988668131672116) (lf 15100813457) (lf 15100813457)) (node (lf 125907840344261) (lf 108861718052886) (lf 125907840344261) (lf 125907840344261)) (lf 9003056068993060733092) (lf 3211577))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 1144046262183395430) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 14765309990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584194605)) (node (node (lf 3288473613) (lf 17046757430) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849681) (lf 6051207673089068548108) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564352151) (lf 118761215164496) (lf 14564352151) (lf 14564352151)) (lf 1728691)) (node (node (lf 50031738707979) (lf 8855446056262632734764) (lf 50031738707979) (lf 50031738707979)) (node (lf 11584834534455804051498) (lf 87970862596116) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1843297) (lf 3326221)) (node (node (lf 55528894341157) (lf 1116994970222805046) (lf 55528894341157) (lf 55528894341157)) (node (lf 1892551) (lf 10335256602) (lf 1892551) (lf 1892551)) (lf 9076870067985174806694) (lf 3227973))) (node (node (node (lf 1187973) (lf 783720902088310828) (lf 1187973) (lf 1187973)) (node (lf 130304007577741) (lf 16845553686) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065159878) (lf 122057602613296) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 7449927727)) (node (node (lf 1543675923) (lf 139652607565914) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 9395699724) (lf 12550840499) (lf 12550840499)) (lf 1108007568218308758) (lf 2023655)) (node (node (lf 14832279693) (lf 1035923578652377134) (lf 14832279693) (lf 14832279693)) (node (lf 1423171021246464044) (lf 104463537258516) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 123709890961569) (lf 3277089)) (node (node (lf 8412526040113556504708) (lf 139654620708918) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 10737877024) (lf 14027399365) (lf 14027399365)) (lf 132506789404901) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 8855446073854818779212) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 11006312484) (lf 14698504331) (lf 14698504331)) (lf 9150666052578913616040)) (node (node (lf 10403045515) (lf 1116988374025961518) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 15235153968) (lf 97318524510351) (lf 97318524510351)) (node (lf 16175079633) (lf 120959567183932) (lf 16175079633) (lf 16175079633)) (lf 132507191877809)) (node (node (lf 12147957909) (lf 139654083960944) (lf 12147957909) (lf 12147957909)) (node (lf 134152566751380) (lf 7010483402019495477262) (lf 134152566751380) (lf 134152566751380)) (lf 1558297154224275482) (lf 3113068)) (node (node (lf 6375563279) (lf 1144046258425298990) (lf 6375563279) (lf 6375563279)) (node (lf 13356277955) (lf 990883187553255446) (lf 13356277955) (lf 13356277955)) (lf 13134568226422340206628) (lf 3244337))) (node (node (node (lf 172037) (lf 3408241) (lf 172037) (lf 172037)) (node (lf 3154468899) (lf 1144050659424665690) (lf 3154468899) (lf 3154468899)) (node (lf 114912724033677) (lf 1044926379994841126) (lf 114912724033677) (lf 114912724033677)) (lf 2056431)) (node (node (lf 13758734477) (lf 139650056749063) (lf 13758734477) (lf 13758734477)) (node (lf 62125695688749) (lf 2056412) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728659) (lf 8560262135479863541828) (lf 1728659) (lf 1728659)) (lf 2056437)) (node (node (lf 10268893333) (lf 837764092583657516) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855638) (lf 107761669537806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123160135155916) (lf 3383707)) (node (node (lf 2885984291) (lf 8486511179185817124916) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 122055857782806) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 57731273252903) (lf 3359035))) (node (node (node (lf 335877) (lf 3187075) (lf 335877) (lf 335877)) (node (lf 26941055082509) (lf 1130511268005314572) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966988999) (lf 11811618864) (lf 14966988999) (lf 14966988999)) (lf 893005)) (node (node (lf 5436219409) (lf 1026922978548154426) (lf 5436219409) (lf 5436219409)) (node (lf 16174686377) (lf 6493974566855176880140) (lf 16174686377) (lf 16174686377)) (node (lf 14564253847) (lf 14765719640) (lf 14564253847) (lf 14564253847)) (lf 16443547829)) (node (node (lf 14698111115) (lf 1144039661221216300) (lf 14698111115) (lf 14698111115)) (node (lf 11584834533905444192282) (lf 90169885884436) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 53332287299617) (lf 3227925)) (node (node (lf 95119098552483) (lf 1008926169741606966) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973286983) (lf 114359544709146) (lf 5973286983) (lf 5973286983)) (lf 57731273498697) (lf 3260743))) (node (node (node (lf 1253521) (lf 1008900883457245228) (lf 1253521) (lf 1253521)) (node (lf 1062946280693907596) (lf 16845586458) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1071978771065127054) (lf 491576) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16175194287)) (node (node (lf 10134659219) (lf 139653010219104) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 104463000387596) (lf 12550824083) (lf 12550824083)) (lf 6510288921) (lf 66527500640313)) (node (node (lf 120956615032972) (lf 8412553062806469427246) (lf 120956615032972) (lf 120956615032972)) (node (lf 4228341807) (lf 114359142055956) (lf 4228341807) (lf 4228341807)) (lf 1013431976714764448) (lf 3227941)) (node (node (lf 56628540203047) (lf 8265123232001670463546) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 104464342564896) (lf 15638077641) (lf 15638077641)) (lf 132506789404873) (lf 3227993)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 9150611993433217990732) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531386436) (lf 11006345252) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 909387)) (node (node (lf 13624369291) (lf 139649654775854) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 124807320944700) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579145) (lf 1802300) (lf 132505178579145) (lf 132505178579145)) (lf 1085498367919587536)) (node (node (lf 10268893331) (lf 139654620831864) (lf 10268893331) (lf 10268893331)) (node (lf 31339772796967) (lf 6493992582353198022670) (lf 31339772796967) (lf 31339772796967)) (lf 121510733439131) (lf 25502253116)) (node (node (lf 6375858199) (lf 1008905279020384308) (lf 6375858199) (lf 6375858199)) (node (lf 8338874188302428700867) (lf 10066788374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 134705812644037) (lf 3375413))) (node (node (node (lf 1220741) (lf 3359091) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 1144040764222521440) (lf 11611234467) (lf 11611234467)) (node (lf 130306960629957) (lf 11140562982) (lf 130306960629957) (lf 130306960629957)) (lf 1859755)) (node (node (lf 11745239183) (lf 123154228576310) (lf 11745239183) (lf 11745239183)) (node (lf 11216124826914795094032) (lf 6051171644292049518604) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973368853) (lf 990906280519008326) (lf 5973368853) (lf 5973368853)) (lf 2056439)) (node (node (lf 14563877013) (lf 8264979109117012951084) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136297) (lf 118756785979406) (lf 66524279136297) (lf 66524279136297)) (lf 15101321435) (lf 3260681)) (node (node (lf 11476967587) (lf 8855464075059188760628) (lf 11476967587) (lf 11476967587)) (node (lf 12027736542807803314182) (lf 8191075029336124031002) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 108203214755541699262988326) (lf 3522875))) (node (node (node (lf 598041) (lf 3416479) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651620) (lf 1022407285298987028) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966988943) (lf 107763951239216) (lf 14966988943) (lf 14966988943)) (lf 16175177901)) (node (node (lf 14026940559) (lf 139650460065850) (lf 14026940559) (lf 14026940559)) (node (lf 3691421747) (lf 8191093036038052151308) (lf 3691421747) (lf 3691421747)) (node (lf 14966907031) (lf 15571058792) (lf 14966907031) (lf 14966907031)) (lf 8121147447)) (node (node (lf 10805797005) (lf 1144050656337657900) (lf 10805797005) (lf 10805797005)) (node (lf 1126004372998078634) (lf 96766955749396) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1585320401457250336) (lf 3162391)) (node (node (lf 125906229436579) (lf 1035951066443415606) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 127553684439066) (lf 7047028805) (lf 7047028805)) (lf 66528037642341) (lf 3457357))) (node (node (node (lf 1646745) (lf 1035922481221517356) (lf 1646745) (lf 1646745)) (node (lf 26941189349415) (lf 124805576065060) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418185) (lf 13153894456) (lf 62127843418185) (lf 62127843418185)) (lf 2089199)) (node (node (lf 10403111059) (lf 139653278367749) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 122055186694156) (lf 29140480991253) (lf 29140480991253)) (lf 66526963769369) (lf 1693419987324829752)) (node (node (lf 4228128795) (lf 1144026467215704110) (lf 4228128795) (lf 4228128795)) (node (lf 17114325167) (lf 127553281785876) (lf 17114325167) (lf 17114325167)) (lf 827491) (lf 3211559)) (node (node (lf 88859811120685952419553286) (lf 8486511182484352008250) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107537483) (lf 118757993938976) (lf 6107537483) (lf 6107537483)) (lf 136905372803301) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p25284 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16a41be8df89a2f194468b4dfb8ca21c626fcc06500e600641018041113622d448088cb1112242c1b68df7839e07dc6044de78b12379a6fac2d5048209d26f9c6e514c937c62bf88150f0e165c12f8def8ba20ac43504b9398222e4c1938c089bdb1e8c3c5c83d0f1537ae60f8b6d060a31da6f4c03f0082298c54083051531342e01f80410daa342a67dc23919f5379e2fa86e710f9379633a84970d49378e2fa86710d41378628e815a9a3334643db4ddf84720dcc1a74ddd85aa09ea6edc03f00820c4a40dc309103620f43d14dd9807a0104162823d04e9375e0fb8c0a9bab097c6e9c81910aa1e226e1c5bd1b860d3a6e8c63b0d49372e6a187ba9b8f15042bd4dbf839e2a026dccdcb00c52a0e0318dcb01552996339872294af19d4350487d8ce2172235fc677059a1a822d4c5870da617fc2d446378d7e00f40208dbf10fa190c31b869d04ea124438888e70ba2295a320c83d103518de35f803d008636fc2e8887d0c8218dc352844905aa1c444738a578ca200fc01e8041008615fc36486b7074e165452b8a651506206442a88610e3a096c183831b10e11cf6425873d00c536d6245892f9b6a018a35fc92f1b7e182c31b8dc70d4a36e435f82d90a16020a6dbc0631b6e0742696c81910aa218235fc6b70d7e1c223afc8570ebd210642f88410d651d5642c87548e8f1d1c69682c09b9f24d41b489409b9b018c0528dcb9b821cea6e4c76d034d371e24b8713092214dc55b4dc582760482254c4a901051ea642a87a89087215442186b28fef212c3fb475190ae1d426e1cda30f7536e632086371b71370642c87469b77050407380829b7301340298472934f0dac1b4887090fb1afc35b887d0bfe1c1a497c6bf0c6e1adc304869f07ea1c1246cc0e9010521f64d386bf0d6e1c1c305860910f9229e0d0838e90fb2a9c453836910f9229e31b871511b2235c6dc8dbb010521f636486430d6e229c18b836b007e24bc43e80831b6206b41c7492f8c860b541c7816904ed229e45388a506d6020c6d8892f016609da4d3c6c90d7e1c5435b8dbf0bfe2a9c3848a9d028204fc18b8a670606269c1c7836b05aa24ba6dfc6bf0d6e1c1a6dec4910a6d36ee24d86a49b73236446b8db09b6f1dd439d4db58e7a212c3f2477790961dda6d9c901120a020a6d8c2d905ae020a156c677055912ee31e852b0c8e12ec25c82431b5f08fc0184dad85ee0bd46b14dab85ca052c68385170f7f1efc3e588089b531c4437586790e45360e6c187229b4f03ac0414da58f961efa6d1c83d104536861728375069d367e406855c9b3b343442d4d9b8296366629d85189b2f217c406463d8c7a1b2c2954d958822191a6c9c6830c8d3646240855e9b1f12bc28b4d8d892211ca6c5c407088936261f9808299cb11ec2e8869e99c71c54671836519ca0bd417b8d668a5314a40314ce38e2a1914124824b19c5361e3b687b190961ec23dac80b0f6917162e286129b0b197434f4d838d8a0d7a6c0c6770d4920be41786289aff197c2088d729afb1bb43904d658e2a1b3c17a82f71aca14b2398c73110b935ee38a824506f60d8a6bcc2450c8d35de1ff8cec9aaf19946ab4d758482355e05b82768fff355c3ff481190d21ffa399c7331021170e03185c3068d13b630d871689cf13b436184e69ae719d43234d718826103c0184d6f879e1bbc2e7847908de0a9406f80c28b8316042e04d6d8b1219ec1e786ef0b9d35ae2038d589ad3195c38f482d844e088c2d547378e6e20b431448078e66201a400c85f1001359e20b8d65882a00c26b1c40d081200c26b0c5d30b79357e2c5858d00611f7e41e87de9abb1a3c6adc85d10be20da6acc6651a65355e39b8d5590b61c5a6a9c1c504151e4e2c386631a651cd639a879290431e3c42a88209aa308cc15b828c9a9f18ec31b835e9a9b18a4402883d105d352e05b82789a930b941a74d4784720b941ab4d458ffe21a442d4d43907a1e426a0c2030cfa081a69fc0f702311cfe1a280630b871ecc294c8330e7d0a7602885c3053a081218ec041044606f40f6431386261af418e40fd80a2089414c820281f712cc294405b81fa03ec368405780b6015c04480a49a7b0bbc1af4d3b8d8a1b3c27244cd899a134c3684d39837a07ac0f486d7062d34de0de81ea9a6b34cc323871302b534ce38a82410c8d34c633d84070c8d34be10e834280030024000821903a134b642c87949a570dec4a04d2980a60fb40414d278b121c4437586d08eeb21643ba4d25844601440de82069a470a64690c051044a08223e9c8570fa5347e38886e51a25347624e80829a371ffc68cc7371a2f216c38e4d158f6e1ef439b873310b6201c28c861b0e39344e340837f0e4534461fb80828c33186438e885b0e6e1edc41f834f0c4a1aca30cc6190c3a1acc1a7884310aa1ee2687c68308f1343643487b68c1f183c2964cf58e2a33d267cc57f0caa33e2685c2ef063534262c385a89a0f052c1ab4d05835207840414d038e2612cc2a384110a4d340638984b30a8e10442964cff8cb233f61b6871899f70b841a74cf9839e166267bc71506bd33d6120836299e71c5c30d8cec99e3052c11c85170d620d5a677c2f5040d33b6257851499d70e5c1f386d3076933a60a5835299cf196438b4ce58a561b3c1b24ce38a56183e25c84bb0061183630680810c1d) (q (ReplayFast.packedGroup 6 0x34e611686109a2b0b4c168808299e30da438e8d9d19f52c6e0168120950703fc09048bb89ea1be2160c73b0f320b02435c4e709ca12dc09048698da6184242fc23906ad2166116861488e318e423848578cfe1c8242ac3a70b291ede43587b690a719ec6b7484d806a2a0a25dc7130975212e1bb8cf0909308d468a4847809a37f2422c3751b55183e389860e907f010469c483d8e22360a41dc11f163520ce3618df49063197c6ee482f8dd222ea415c66d1aa120a63328d4a903f0dcc6a345bf8b0216fa2cac57f0b29044601b81108b7716042dd41d38072074a0e8c03903a10ea601d83a8815300d405440a5806a0292053c035014d02ae01a80aa823b011c08e40bd808a02f20fdc04903f507f602481fc83f301240fc41d5807207520ffc04903fd0efe02583be877b012c1de43c180960f022dec5810b79205e42f88168e8721a43a141bb90d206ea409c869103d1e9643487a4802720cc009478390661e0a3bcc8330ef11d2e419874a8fcf20cc3f347d790661f5a396c84b0e591f5642588288f9f212c3e7478190961e023b1c84b0ec51d5e42587568f97212c3ea47ab8f961eaa3c6c7cb0f190e5640983948fe3204c3f847e190261f8240cc83d105d202e41e883a8ffb215442947a190aa1e823f6c8550fd91f4642a88188f931f243e847e98f921ff23edc7c90fd11f363e487da8dc7202c37147c7901620aa3e0c80b0f8d1e6640587988f0b202c3c2477b90161dea3a0c8590e811e7642c87c08e57215c395477d90ae1df2371c84d0dc51ace42486b28f37211c3594771908a1aca3a1c83f0d6518a64188628872b1f341ca42ed8f3a0bb23a0c79b05d906ee3b881ba80c71d0c031473b8e82018a39cc73b00c51cbe39c806280271cbc009472d8e5a004a703c3a70ca610940518279039216626b0c66b0b0235822cbc57f0b2d16662bf85989b8b013c6e24a658e22299243ec58910f9224e248889286bf19741af4d758cca35d26bec7111af9354e0288d52853b089414e4d4180a23502416c587105934fe01f8d3e81f71c4c07d4d3d8e2a34f269bc2231a6d344e3888d1284070144101420580a20812103c051040d082e028820a8e4b1c4439247238e221c8a393c7110e4d1c8638887208e531c44394420980a208220f5c04103d514b6389852c8a4f1c4c293452b8e2614aa0e3c58d038d0e7e2c5839e8b9f16242e740c3809a030a05cc03d0171046601f81188243013c09045ab8b0e16aa2d7c5870b5d17362c485cc8b9716242e545c98b1217222e3c5890b8d07a602081e883e301040f841ed808207b20f7c04103dd0ece02183b28763010c1d843b780860eda1dac04307690ee602183b886c31c541b043638e2a0d8a1b2c71506c916b62c385ac8b63161c2d84021808200822d4c65b0b5118f6389863c99d7010c6754d1586d6052c68a8ce89c07096412a8ae08e571cac0094dfd8186026404d86469bf3018c08887550e7537de5e38be302fa2c9a625cc530d16312a6f9c63f049609243688df1896a12dc0184def97e6326c2ab8c9c9bb305e40b980910171325e64b85b71879375e02680510555370e36985ff0e09365e32a81cf04bd342e02984e699df2cd41428c428e1f1ba427486bb0e111c3638686b50e1d2c6e25b88ba91b704ec38448bb8a1613aa449c675080e11d2010c06b004207b23c8cbbd171a063c58d435f8cea124435240658c6e01cc0208065007e1e4435f85f506be224c18988ba912700fc02083130f22347c02185a91126240435f85d11a3e15fc32c88b5039e165c454c81910aa2296430871c91271e446ec8d1f11110d7e1668677048a0dec1548cef06bd1e4601f804106261e42435c87310de0dcc43a485d8b0219bc3708e068f6f21fc439886f10ea160433786e103ee08e46e147918c6e1e446f988b50c6e1e446f980430b52240431b8d0b11761e443db8df3113618dc6f9885d06ee237a42ec041039e30823dbc03d00821edc70448239b2e21723dbcd0b1bf20ddc70147918c6e342c45d80430b52019400c807306e221ac1018de70f6e223c45288a3115215fc11c82e50f220d3a3dbc06500e6006431b8d0b117621ac1018de706e2010c2d48dfd0f6e225446b88f9046633ec2c0879183ee1b8433787bb107a1e444118675051a37bc2de47b78c6e342c45d886b1bfa0b7c1b887b71bee224a3dbc6371a1622ec4358dfd039e006432c806500e6080c1b8823311b633ec3db88690cea37c246dc1cf1bce01046eb88da9c1337744374e0783ee16f2701c03d0082377443a48bb807a01046ee89a711460db443a486b9a16380c450865906e2010c2d480330de222ec461886b112208e41708cfb0afe073c3db8869102a1e1c3cf85970b32097c184830d043e0f7c15a8e05825a1cfa6fbc2351bee0d3a701c03d008237f46ee88709bfb0dc46fccd0b007a01046ee80430b5221bc43a887b19f637de3288d189beb1aec26787089a17342c03280730032080c6f38041007a37d402185a91bf237cc6fe8df711120db445a4df780ca01cc00c82031bee2222700c821051937de020889b116a24046fb890a9bfb010401e8df51186228444888730ca2073c119836d1bfe097c448806500e6006410180411bfa0a0c6054dff8f1a1f2c4338cfe9bfb01046104df980ca01cc00c82031bce010401e8df50086) (ReplayFast.packedGroup 6 0x101c3418eb69e5318ac31c8448889f18447618616888f113c31884469e4f003c1d44f2585ea09241b24f2382220d0c3da875a83f716dc0fd4f218fca121a78fc77d03f209f40614f1d8b3610d41d944778c661914225447188e211da78dc6790e513c662ab8cd89e2f10ec2554f15801a07e273ac5331ce93c4e315863908953ade3328eb69e231a2c6704d5d8c963572787c3d90e793c36318864504e510f6216843d0c8d3c2e09b8f0981ee0482783c2190072011c09385289e0b101c22547719b461dc2778c0d91de13c0e2d183b4820b04143684f018b4207b23bdc5a30c2d018602f805d00c207443bd875b0e9a3bfe088800701493bf63bb8efb8e92029277cc433076102f604380bc9def08a40f64d5d9aba1c5a6c4c0431b113bd61f0855701aa36d2779c5a307713bc604780b89ddf101c29a8e5a9ddb34b42ca4eeb9c561c6a774cdf109d13b9e08480309dcb14d42224ee3836a0742770c6e91dc10d062a383409dc31c5417786d506ca18fc3684edf8d7a0d923b0c1110eaa1d8258bc18f162d3b76399855c9db70d841b186c50c761c8a76cc6531cc53b5e3a587589dab0ffc212483d828a0d921c0c38110790cde16f83369da708e46744ed18cf61bbc767c3cf0b8d3b3616f88429d970da467d4ec98296363a763c6dd10853b1611e82769d6f08f43234eb182960d52732c1cf0611254e328865912a5398e1d385989cc3079c18d484983ee30e2393cd710c8d0d061a088490e4e28d26a7cdf306c91ffe2828ebc868335446a78341141a052c25788450a2e18743ff43418682353c29a8e77145137f624784070cf6398a359c6d71a110d066a786b31aa229041a085368d67353c6fe8d51109212bc3598535145235dc4018e611d6d392e3698e4a9cc3398473246b39a9e1acc29b4dfd9a9e245c4898eb09a9f21246fe472786fa1c9439386c51a9d39f63408e7c9d871b9c2e74e4d8da63932760c37b1d4d21262a088489d7f0b0c1c64ebd8dd233f275bc9c7149e3a7e16f8eba99fb1b54384491185de0d92424c54d109228d23c7c1e70b551ace6a8878f0d6521262a68a41122215346a8884914a60d0451483ff1c16218442d87a90ffa204428c8d9b0a2a051450686b11af60d844cb82ef06f23af419e89c6868310641a04849922215346a885370d6712bc3598a0d06ea2124422895d046208e405b86651d3e265a359c4af122e244c7588eb7138e33b428b82df0c4e186c30f8623028a0d846bd86bd132e33f41bc86b3149d24462a689110a6d3af636f86fb066a17440f981f7149e19ec37785c89223290420c8d510f1e0d065298911122a0d023c7c6e906e235444898917095e3af40a2814b141a0dec7588eb7132e271c67682df0c4e186c30f86230d66293c33d83cf19fa171c2e786bd0bfa0d9412482028d671b840fb8ebb0d661e3c3d58eb98522063c19c4cfd880e162433d8eb91ab21f444ae886119f93af625783711aa2145c75b8383141a2124422895d046202dc3328e9e9d6f20143208803122e244c37484071d62271c16f8ebb149e162433d83cf1d7235642e386d31d6d3aee2c086e110853ae637484070b1219ec1e78d590b8e392c75bc95d0ba2292c75ac6591d67073c2cb4eb18e2a1ba436a82ef1be60c5c0b283649d5f0bbc1b04ead84960d8a755c5d10b913aa61ba82e502960d5c3138d9a9d4f091469e4ea5846a0dac6d04ea3816e1994750c23d1d3f0b0c13b4e9d8f861d5c0884e9b8e86216a74cc08100fa144274bc1f718853a5633f86ed0e453a4e0b0838a9c4b19fc391434189ea1b7c70a8e25101a214419f83411bea157437c81a507c624ba748c239095e2112747c6d5062d3a36322827686a30b941a84e8b8d6a1af46a78722907b1a04122883c9d13351428c4e8780ee12aa742c2ef062d3a0e20885269d030df41b04e7f8272048273ec37f0e5139ee3aa87389cf3079c33185b09cef382c6a28d769ceb102c72d4e7382b239ba738c24119ed39be20585330a5539b617786d0925f24bc2444e6b828a35ea734c6510e2d399e1208d3c8a5f102c2974e4b8dce392a732c6e70a0a1c22731c3cf08dd398633d86bb0d6a0f3c2e3870309c9397e1cd83b09cbb1bac33c87209c330dec70c4e5b8cca02dc2254e598ba21c12725c5f1105b171c2e6862b0cfa20b472582029caf174427886f89cab19f42e34e53838207a2728c15919c5393e3f888649c9b1b9c2f887069c9706f42d54e4985c2391e1b487191b3a0d42722c7df0fdd390e33c86eb07d60fe42e34e418cf21bac2e785c7044e185a71fc217057d38f611382029c770d5c11886469c732a0c2734e3789862df271ac1b10af538ce42384729c63204c4274e2f8cc20ebc684479b900e1e6a716c097018538ae39888509c53175437d4e2784820d926cfce151b3d389627a8e1510a21bf2711c7990e7538866028bff0dee2fba15fc73b0f320afa70fc5d510ab194c42a4e1d8cb21c7270dc5350af938661228cf69c2f14cc2224e1590021cc46794e13823a1d7c39748698dd201f4285870d10d21c22708c2cb058e020a707c595098a38363f8881c9c17195c38b4e098dda344a6c1c4111b0537f633f8d7c9beb13d42ac4ddd8e661562297c52f0a4d36ae33f85450e41360e29885269adf2c740c28b0c9aa327b46a5c6ed0a9a215a6a3c22903e1))) (q (ReplayFast.packedGroup 6 0x3eae1f29002823f01c408f486980fe21a241fc223107d3ade33c8eb69e5f08b480448d9809e2362714c12d1f5507ee10a81fa8b0b086479743418a720d022c1c6dd1c5106ee2c281ba872b160c1ca4f718456401278ec3f71e3916961f785a49e0308ac78040b1881a02c23bdc22b0ef53b8e1078ee2881310247b84f398c923ce27cdc62d1f3502f606280bc92a7192c4a9483b8dd220ea7a0c2231e81137602284dc91e30f9c4784f1b8dd63c6a73cc6d71cf118de31786369a6f010469b4eb78dd63dd26d7c2f31fe536b66b18dad02a20d9213aceb7086209d225dc0b70b0e102c25d844d0c8e054c0ab83ad1b5d40566d288670e3538be3008e2e9ec71b5c0f388291ec6090c11f803105e6045418d501387f21442808c3b3005202e2807c22903d1403642087a70669173637785cc8253011c094873c8d6707a435981eaa0171b4c2d550098d3209b416d50078d0611ca779c3f31de540162d181eca0070884800c1350e793ffe32f86a29ffb03747164ffb8c76191423c4ff98c5618ec1394d11845a344204fc09f013a191a228c4510c8d3fde075822d0d3a0b6a7fac0e909553fce17880308b4b10d42d283b29fe319d4203865d0c8d3fbe32b83ff083d236609c88d89fdb1bb45324e6d8e2a39b27f5ce271a663fa60aa81511abd3f9e32e840711263f9614b8fe381ba211a7f0c4f50dfa1aac26248339ab61a42273c6bb0d861c22157c4e70dd220cc27242a7855e18ec15347378b0219ac39b4fdf85de3a3a2fac5f50e193f7643186410b313f6e25985490a4d0ab616682ac9fb3192c79840b181623f5e12180a09fab14a43fc8500820f196c2d54105820e04127e8c0871fa13f4e37485109fa30314053439387263ed27e7c03b07b614a21f5c3eb01053e1e7c38a4e9f9b1d3c7e5c7db090d3f263e680629f8f1cbc3e983c09f8b1d24053841907613f0e04480d11b7210727e0c305068d3efe3ad87b5068d118e2b781410a2109ee1fc846284e309c4319827a9f7b1f4c1de44638282118a7ddc39307793ee61f983b49f6f0e5c1f383b0883b034420e80a69f6b0f541de4fb38bfe196c3504fb1845634a2787c04b1e1d3ebe00b801f01053bfe6e08efe9f5b0e641d94f7b8cf61722049c093012a191a781c3f31e0511ae1118f7a88c700f407080828547118c2358646852f0a5c1518646885b0394216809501713eae078830502211dee1f9877a9f5301247d3c73b0f6a0d0a3c2c04907b216dc39d878503f93e9601781ec9f4703fc6e24fa1840a3e7e01380c28faf083c0da81d280071f5c2948003077934460758d109f3b00ec1ee85289df30fbc77c4f9b8c7e3e6a530ca5f14fe2a641838a609f3709e47c782769f330c0c09681109f2f0fd42884a258ba62892006c00d03a1036606c808f01853e56020803d04f13e4e29486f70f660d1a7c8c08901493e3e2c3858d1ded297e7c78a630602297a7c7c303060a2a026dbc1b51b6d3e3639e87390e923bfe3aa8efe9f171d640884f89937e17544e14f878baa176451d4f859a1a1e7a7c1c6270a353e062c3858d045607b2707c653074e383a3c7c03f0f1d3dfe1f780e5086e12aa78bc0e51e2d388e71182bc91fb0c7415448b18c121a7a3c7c0f90122357a2e2c07f00fa18422d3c15702a600c22cfc6d70f1d13760238b0d09ba012c59c84d7167e22c42e28b0311fa2cdc675839711e21b5c2cf85a7168923f62e28b0300962ce426b84c3167d1716458804b1672135c59f84dd00922c9c69f83110daa1b5c5918b2f11e22cdc47e8b45044e171247ec6f70b2623f2478c397076922c60258b3909ae2cfc26f8b4309ba012459383c707da0fa41f38d25168a2cf459b8b230aa2164c2618b03168234fc0b586d70af623c22d3c4dd165e1bdc45884c3060a2cdc59185a707693df62618b3694b73cb409044dd80922c9c0258b3914ba296c26e84e30da23cb40e28f7d040e01f40904f7d80960f3c59c4d3f826e34fa7bdc1bd03d13de6112822d0b993dde17a824919ed3dd62e78e3d0b8d3dce2d8822b1a113d8e33083ad0b6131663328278983b1b947b14af395e6307412b8c589ee3197424f83ab0891338e0ac853319c53dbe06d8e2c9edb1a6c34b86469acb1b3c6b24f6b8c8a0924125860e9e9b0e9c7a64f6985aa1a827b3c40b0a4d1aa627a8d9e8d4f1aa431586a69ecb351428d4f6386fa1c8a7b0c7171c561be27afc3cf1da23d5427785cf1b8a089c7aec02b040520e641c868c9027204c42d4f5b90c6202c3464f5989e213a26b2c52d082e35927abc4b309c93d561e786ef09c9372639e8dc89ea7198c13b4e378bbe1be2698c5891a6132ee65d8e3719b13d4629e80fa8f2b3cdc2cb452f8a7a14ba25fc0cf057a02946e0879486171e843fe8843061612fc37e48398ffa20e26bec6731af9397e72f83b1072e13927a7c64110093d362ca841f1e971f8440e4f49845607c27a3c3f307713d1616f87429e8708d41a74f41837a080a79fc48f1b153cf63628314906f079c3318272902f205c41b4f3b8bbe165c79b86fa9e73177c2ca4f37902e214279ac2f3022a0c5a799c1171a293cc61b48718904b16dc66f478f8cc61e3a3d5c8250f560ce2081c1031b893ba630580650105040e08081030e031c0c38086d0823f00ac012811f1dd13cbe18281d09e5b040c08086d09e57) (q (ReplayFast.packedGroup 6 0xd5a885c84311ee21847348e0b147a3d8c50c50a785ca280a311c4af1402192c38b886110b6210c76388110c4627fc85385149e73177c79c4d9d846a0dac8728d9d069d442637783cf1eaa441e7d184eea20b089c104510383ee16f2404c37505ca052c404510185aa0d7a55dc5890c1a2aea6e9c649056e3acc6e98d96a1131ff43f684cb21121be287fc8f108893e161708235039e0d547c2830c9b030b346c0508d8ca6423287ec6531cc621540e485d11ff21a8287dcd0d102943e62f786a099d3052c67487bd1b4a201c433871d0c3640e287bc663063943d668181611a0143ce2998d02a1e318ec13b4f678a663d9a877c65b1a11105e0ab84170a59395e7688e571ea943b632f8276a1d718ec6ab50e98bbe28e2873c9b9130a33ee1bb8cfaa03f14cc80f50e586d6387267dc36919f5438e6a28d8ea1c3045c18950df81e23c8a818cd0d1d6140be0f4902f206143761bb8cf092a7254c38b4ed38d72161c69b831488030ddc76943fd82b2389a174c40107fa0ba286dcc9d19461bdc63b50d98ca643326bec5491af9435e11a8da0a1ab23dc4798030a1a712cc2a4852ca1a30564680431b808200fc18d50cf828a3402866c3a70fa21fb4731885503921bdc189810b0995432e1e786ef219319ec7ba50c7879e3dd241ec6c50e511dce3778d4e85d712bc430885b1086204416e883d18890ba617582e90e561dcc0e8501596f6335c2618cb899f7405467d50c59666062c5f94d798cee35e2861cc9d192a130c5b64fe79fce0d7a860c65d008600f485950bf813e056a85ec1591d5d42ee37690b98a921c9285bcb3f03062eca85ac54b10ad417642d881110c21fb443187df095e31141d3814520ba3b52859c4912163101c22442c5858a08f46ab4feb85de09047f5882903b636b2857c3ef07712006051827089db12bc400873109da146a856d05b089942ae0e482709e8b1b7c7a250a987e20ee2853c5391e354296405880ea147010c02085b0a143036c423509f8c9a1a3c84ec5d11da1426e138816f06253b1e2c08ec6a1331fb42bf8855074e210c37984c4a12f174415886a2a12b3514734449d8896127422650938dd21b541778df31221359e1788d66a12319ec2e3508f88f615d2846c1c91cc540ae369902aa1170f8c39e50898ba20e8468450878dce171a842c12d098d41be1d3906ea1071af4362870a9e731be425e8f38a103014402985cea07f19ac81f430b8dbe0b7c185507f82b23472415c1f7105508160de82048b7b19ac2ec86dd0b793d4629881591ea141f630f8422a0f703c40885079806e00ec26450778fca1f3c1d450758bb21b7437d50738cc216b2706ce0d0b3141c6326881710a941be2648ed50216028c0b84687874e15fc1ff864d0c821f7c40c88550d0e107a836c417082a36bc01881db062920d639b88349c5f1b5c7174115822a0c4a23bc0b708ee355a7a5cf4b1da920fe41f8312a0d712cc3685069805e0eb48154d958d063652833c3a71e71419603f807d0c2d165e32781cf0bbe3cec2cb86ad1035417626480a3021605da3dcc7b90a36188c4214f13895e052c4048c4490430a3441085bc9d5739e482e8f63047e3edc7ba41f383e63aaa251c535016e3c4c25150638ba2167a80dc2f12035418607c81189013200c40488431b4a18941ab505f87e20ec282ecf6306613c4e0d58117208135361ff8d4c8947199431d8f1318b23e540f084a2a03708fc80d505b8c62191413c4f6b880e3daa13ac23d0662199411e85871cf2079c13a43318b0e198c73c833120ad4166020803d04e102d605a80af0185127624e83b4a0af39e42cf905587e60ec2829c48f1e094146016815aa09f04140ad4e618dae3982826c27102c60c4a766c6df1d99412e7db85aca0931bbc43e504781c602e26a6cd4d188941160b18278a087078418950418a6a02dc0bc502d83ee40b281fc5d90d1d3dae24784749acb3dac6b2836488871b0c29644318862110c323500d8b021b840fb900c8f370e9c3cd8c45895e311279dc6491e7531161ff851a902f205c3474bab8e8620523cdcf4f0b310cae257857f074e0caa1ccc121022e0c5a198c3990c8d0cae1ff8bab188a146c198832b0f3537661f883b48e6b1b9c2e4462982f2038c6ec428f832e18a439a828e9f973f2c0314e4b8da617c472585ab0b5e0f9c1cb8661076140f609f8118879b014c1e680309c6718ec31f86451c6540ee03f8b1a990b17645244c7d990a2d942618c7ca07312bc28d50379f6e34241f68f72a06b34ec819cdc509dd40c630a85aa9ee73dcc30a8d08a05f40ac04083f303d216aa816c6dd0cd617642de8e310df521062578840a05716c47b981e8a0530b54813c65f0d494096610825b15ed3cf635a8f3ca04702641b250218ca2165a6b3c6cf05e6359c296501f881602dc80ec66508993a261ff8e891cd1406e0ed81c69a3b0bbc71344a389463472295c3131e1a09c40b1852a9b431c646ce8da0a007197c12082729c0307dc7009002a033175442e4eef891e3bba80bc5311ca14026259852e9def199462c8ef704ed40161b6878d84660adc67f84a99b2e1e3443344a7894e12a2801c5d310b93d0e17083671e853fce19e86df0df53ba63048ee89a9f1c546a748538b12214a3c2c2150f09000e02580029e4704b47914ef582663bd26f9c7151be5) (ReplayFast.packedGroup 6 0x359e32f86751a6b104425985471a02105c0a2815306ae357c1188d348a430c5c3668d67028a148471d4eb7847e080a755c67508e539e6240864d0d21381e0448259097d37f622e86469bcb2184693c7fd1a4d1c9e33a87269b2b1c4c6ca48798e2621e26ebc4970af536861ff8d9a8663167c0f38e7907e60c4c79983309a4f13d486686fc8c1f183c6924d19892e28ea4ffc4a113fd341632282aa947714c429f8578947311943234a178c6218e43504a158c763dd2500c1b1071527fe32e8d8093fb099c136864693e30574821808293bf06c41c1838c930b08f482c865f0cee360435f82731bae26124d6c383071126960d8838e930b08ac2534983871e03f41c5497b81f240f242ec2d50cbe37923b8c5810ee221724bac38f071625961668382929f15046fe494d8df21a34278908e929709047a949458a62340a49fc8631aba190415890ab204124b66a580df13c10cde19e833691ab1ff42bf88d49247042c18948d59e72210a416c6ef1059230633886ef0bde171a45fc67b05233c9446a41f38ce222fc2f786ef01fa21f206fc1f301be0dec1be898705222904325866d0e2e218c4308da310161ff48818a3f0dde3b441e7867b0ba23dd42e78ff30d1e3c947a089bb05620adc82689508523230406f81f306fa0dec4c385130dbe0dc44918f25125a14dc50c86571c16218c42d905d1a86204451e8c451aee065c4ef8a3f0b0207dc33782eb04620a42496c1f301be248c792837d06f6261c1b8834d0cba25441198ce710c6350c6d186750922235451f81f70cde217484b828c92470df447988f7028a0d740aa81511abe3fb438a8ff091ab1bbc86348c181be07cc1be8a2d21a207ca404c01f20051ee6172814b10121ee47c1487785aa355c31d84ec8887152c208844321691bae68c834e8c4b0dac86b460f8ce222fa0f9cd4b03e514ae16a838e89db197c16a86a120520fdc05b84a5106234141c7433183ce426a0f9c0df06e207cc8538f710dbe280c1c18ea3145a3c4c50c42759a1a24e20f9c27501be21dc460837f03e6248c19844b98b3e079c82b8e7907e600bc25c83971d6e216420ad09b0a550cc625986ed0a92105c198864b0dd6006c18589ad10c6368c311896486170cf41b48f311b422184312830a803712cc2cf90571cf20fcc00d8023005e1054276860e8dd71bac46a8a151c16218c6d191030c4628e246ac2e50dbe234e32587171d36218c43086410ffa3ce2375c97b1306382c696906686631c4c4c28a171c16439c431885b0c821f7c686881f028a434c31883fb0c8a18e47038331147507ce06f88c106fe21dc13a87130dbe0dc446a88d312ea280449189f11c16218c43086411b461ea43fe9067220627f44ff86790dd63aac4d2833d05be3fcc0f983349247102c2998fda897743ac25d48c190ee09d438980df070608f47518a031482286446088630c82419c51e88798b0e198c6ca487781be0dc443c827509663dc41bf85491ece2514705886310b619046d18d0d127e3a9443b8923129e207c8819067028a25344a58d271d9624b2693cd670dae349a49fce0b10c6202c6d180df06e224fc4ba8a01056e19b4881909f12993dc606f837120d10b1611f8f7084eb35f486a82d50cbe09d406f8383047a0b1413981c921820b9446089bb10c20cf41b490e58f420c22860c65f13e2269470586bf10c217443fe8ff284eb037c86a8713218235f416a865f14060e0c50c88c10cee08f413a886304e628f4320908ca18314cc86050d581be0dc46be9068a183102c1628fdb070541a650189b912a125364ff89b9129921e646a89b910f125164f8894513730b946ce40df9d2a037c4f04965936e26e48818964a097192c38b500380d204627fec5390e5127de1af84911ffa11ca06fce9501bd165e03b82da89db3edc8838e5e869b0b546ba40df8b2e27dc2578513069a037c4dd84ed0a6e28647058861156a3b324efc6ef13bd13b636f89f7095e0d342cb80df13760b7c74d8a3d067a3ddc4c39003028a05540a884ed21aa21441bc83ad195e329437e816509862dba801c6611eee33d41b1836104961af417b906921a93a6e2bf8e9b1cd1037e7bb84af0e2a399c69e8eaf12a218cc31d863f0c8a092c0a2815119ce435442d88110a2e14e41e4846f1ff6037c423459793ee0d3476089bb067a35ec0a285971fdb2864555ce0b1a8a31122cbc34d1c321b1435e8d7b02a205547bb8ec113761bc47518fed155625445208a3d06da165a555cea30cc241a455590a30cfa42040184fed869a38643668f77048a0b3433b8dd7048a1c5432e90c11b5a35e27e4c3c9073d2aae33090a3205e41a4035803093ef28b4868834c93bf17bc338865b1eea21f47a0904a93bb144427549ad9c1626b24ebc2d5200518661618618905b34247db882c9273433c40f48379f923ed21a6c34d221a3a5441b48c1a1ca382c4a88ea3143120de1ba89e0869b20dc1a648bf8cb643e241bd0f50715188e25985472212340230cc23d106d0d361a688bf0c3227dc50186df1fda188a30ccaab117e1b7c1a68d9d1d2a2304257861906d223cc4dd910b12a1230674a8a2c917f0d344e589d7095e230445f8caf1b3a14dc49c8c9106d2267c7b189dd1cd2218476389df1b5227821a6c34d05ca443674a8a02869b272c6578c91069a3a4c5e94f839f06)))) (q (q (ReplayFast.packedGroup 6 0x122636b84890f9e34646c1c54b13f128161be90bc8f9f1ad442b44898a7613d417c86bd1cee38544068df501aa068c38d885b091220444f28d8f14160514740471b9cee12bc38d8ce719e60dbc40187c30fda1d5c3e784c7098a04441ed8f26891312bc430885b0fda20442628ced07b61224201907692db1af435d815906ca1914296437f8dae25b4496837f131e1a0635a8daa86ff0dfc36b86811d4e364a340c6b50d021c8a1bfc6d71d820dfc6c9453f8a7e360a4b6c6d712da263c4b686d71d82364a4b6c6d712da26244f1801b1d82282a4b6c4f513ca1b5c35a896c93cb1b7432585d91ec125b6689896c92ef281400d89e492db25b44c5801b14ca0df44bb48138c9616f440987169a330df474549f3a1ea34624e9c9f30036274a297c6bb0a5d364e4f4801b141136163bc87c484a309442124d7d8dd21c2a6bcc7311c15359e16a90ec9a6b208c2af4d27813e413a64bc25915f92aee07f8aa9812e056a522c0d71f95288e5a18183176d282e6a58a0a852719ec35a86b70b9234c40e1c22503860a4c1014a1d879e40da4efc20f1b6d270e6358b5f0986317a4dfcbf917fe130c5a749af90aa0e9c7a5433189e2130c198498599fe0db40e790e510c125f624886751b0925d61228d9292d341f434649678ba225668108d2d1cd11e663cc82bc92730ffc40c49338b0e2aea493c6cd1da5249638a8d78823f01a408f48d38cba42ca456c0391f5122ae03c86169037195475981cf1035220e2ea8a4a8dfb06c429a80b70cca41040ba80f9217d1bb611583128673064c19c45498a963a0a29ec1c3041514861e58f7489770dfc85c44b984520e3a204c5d90baa26fa1abce45084907861ba83568037078425d8d7d0035037e5548e68803707843118eeb01be13d437e84bb03c21b7c17284090c96234c38b88610ffa22ec2ec85490dda39f425984171ece0dd4325871710b634342a486ed05ca367449c892512ce006c4c444099dd6037c1ba82e51b3a078425d854909663d9c27a86fd0dda39f420489af138625a445688ab1266382c52d885b137e3434331867f1a6910261728d9d03c212ec2a484b31ece105c3768e7d0e261b7c37885210a7a249c0fb866f12b2161c25c86d7110622043688409079236ba4acc23905ca2874705886310c2216c6a187a91a1a325a493c9590972291229ec6df0ca239a452d88611a4e288a290c6f1132225f44938e1f0972262a25dc52112ea14f406f84f5097514f671d81e1069214f40d885310aee13c42838f3905aa26144ef49758a4238ec0f083491dd6037c27a8f390dfa197c16a89c11cd20dd44318f130c8243f479945219c76078425986f10692359c7a980df09ea37944ba85210a6638bc2888cd692eb06a44ba4f53836225d26b3c1e1128a359a25dc4bb1e730b9437e89351d4b0dd46ce44bb89ea3a9471d865b03c20b9416a905909763ccc705885b06ea3d4a25dd0590e2614cc25d4ea58dfa22e2290c5210c4b196431245219c76196c36b90a309ea078438986df05ca22344a383751c16218442d90891a1a042c33a8d030a8e14826f2c2d503ce10526b3c0df1c76078436f82e51e72382c32b886110b6349c686890512023a941ba8d671bc93ce671d81e105ca3ce451088eb11ce194473483750c4a216c4a38f539a1a359a79bc5ef0b593cce37e89b09bcb255c3288de51cd1387e2ea8e1f1e6e22ea554c5d5155138ee1ba8f3903c23bac06f8f3309ea1b7c17288d30dfa367471d88610ffa22ec2e885d90c4629244ad859f13893ce687981e09e6713d436f82e506921bf41ba89c71b3a25747898a291c76195c43087fd1a4e22ec8318a4a9e2714cc7518383195d3bae4a281e09d7307747864e3190b6343440f430b8cd617641854e2b8cd61a3269dc37312d5339627a886110ca1ff439988bb19ca156264bceb9103d2aa671588ba94b739a44099018929b214c31885b090731b7c2ec91030f9338c445d45ab816e09c20f0cd4b03c1102638886ed0da213bc69d813b14b50c2e41c88ba83c3253406f84f506161f2447788ed0dbe0b9437e89b50b5619741ba8d9d12920b5405b8f631aae20c4554863b0c8a07840d681a90106127c20486a31f7211222d5ca130a6e195c70588610ffa349c45d8a310ba2196c36b859f105a16ac6848949146634947db836b192d1bf636f833d06d23bac37e4aa9929a037c27a830b0f9223bc47686df05ca28c473488610ffa22ec37e85d10baa0cf451989b50ce21bbc82485c7078e2aa44a48d371b3a0c4c1b881171b620e1a554cea3016e3d04418494d861606c41a489748663107c23d857a86171b7c3e48a350c960c2c06f871710c21ff479988ba86171f244a6857f146228d432588ef11da1c5c42d8d0d06621c5c42d8d0d0afe28c41a483751d4a0c2c5548949136a18641c1494d8f9228d432588ef11da1b7c17288d30e2e28c442d8d0d129a0cc6752830b12920cc44da494d85ca1b7c3e48a350c961c5c43088430ffa218c40587df03623c4c5098f390a82253279cc6df0df23cce2e885d91e633b44519494d895a13c425e857508f6107c30f894d1eaa17645194f138f9228d4325871710b6343436f82e511a628c447788ed1d4a0c2c4a48f6313691f2636f87b9895e1ee23aec7c90eba04423dcc3750f71377e1728dde9c771c5c705864b1451) (q (ReplayFast.packedGroup 6 0x20fc43187df0c82352c36a80b512be08dc3288a2b074e3b6442a81c90ba20b547ff883108f6028c21340b5846e194438b828f1a961b544258a2b046e194435c86b710c61e2c42b83a11fe2234c11880a3016a098c158835e816b352c36a884b1456215c1d0828f0cba234c35c86b70cea024c1a9891f12361b5c1b58a0f1d823c9405a875c86a7215c1d0885b1a1a20441478d4b0daa212c515865d0d7622a451b840b028a247c48d8ce30a663d9c5078445089a0dac11a835308be057c598818917e122a60a2865d20720fec24888d302ce111243bc6bb1cdd215e36a8d4b10c6190411b86510b2a1744147884b12fa28aa425c6d51a9608dc42588391c1628dc43186411db207246808d0302ca0c4a425c6d5046e0a3c6a58a43109627cc515891f123628dc33a84972052257c42b8d770a7238d428385031b62269242bc3a70ca2201440386410fbe219476c8ed504b61c72425c6d51a96290c147884593fe128432e86d70d721adc7f8835f05b238cc29a88f11e7d09463138250907f39a411b48399cd221843f688630fbe12bc1d38e771fde154426247cf86fa29923b0c4a11c3502d624884070cea197435e86bb11a611140b78167016a11cc26f83c91dcd1d7624884070cea224c23780b511e2234a38dc4af074e132237ec0ef02461d82375c6b90d6e3fc233cc3a71e963b621bfc6bb0d6a40cc27242e98ba63572147c28f0a9a1f3c147c2370afe1b54529864905d2283c33c8a3706fe28ac1ff8aab028a34744af8eaf12220dc411882450d0e2664402866d056e0a3c6bb437f8daa27bc36a82e9141e3b044cc837914a619b411b8679146e1bac521891f12360dfc4af8233056e38044a78a508dd7294c324853b0e2e274c42d814510223474676895f1222187c792824513320adc6ae85d32196294233cc6d505d2283c35d8e730daa08dc515867914a50ba611b86d514a60ba451586799c16218c32088550ba2174c7688a508623052c55542e98daa0ba41b5895f069208dc5298649123e246c35c86b7062228dc0a589d30dfa290a2f0d0e30e2d0c4635d831085d31b5411b8a53123e247448d891905f21aec33c89990cda0ddc11c8ce9146e1c6c4af82e914560c461888e6e85d319242bf875d0e3a1bac2f088630c8220641748ed88e371b5431289ee8cf308dc32486d50cf229442e9875d0e3628aa3aec8a910a919e611b86490daa1d74515871d10c6190433c475d8daa1c6e4f786251d46257a33cd09d10a9152e2e98e2a8a5b218c73444bb895e41ba11bc2370daa1b5c4f382370dae1b5425d898d046e1b5c36a86b51a26293225dc6d50dae08dc25d8a2f095e1c6c50386bb0d6a09f411c852d0dc229345238679108a14e47af452d8daa08dc36b871b140e12ec3dc8a2e89771b5411b86d7149a1b5c11b86d50d6a14b425d898c8a5b1b5411b86d70e36281c35d854b08223d9c2968a1f028a38c4705471b8dae08dc36a871b145e2814526471b846e1b5c36a86bd0d6a1c6c7338d3d06c2255431d814519ce216c4088d8f1ffa293238dc37d149919ce4088d0d10950c4629980b71cea407c1f7867302f20c4408b8d1504e119ce0d481ad13e1151635d8e5686ff19941bf43a986e234f2148c145155508de11b829107523972251c3ed0456185a1d4c3a9125a151414843a985221b5c25183a90e36152c339471b8522397411b43a9852208dc72e84f505f214e4354871b10b620441d4471b8dae08dc14884a30a7213d470a880d0ab211ec35484af0cf20be438b8ce719e6192c40187ed098e04ac38d801b12ee40a449d4729816e234a251cd1905210ea62578e1519e6363c6bb8515101a218420185590fda131426383db01e204ac3ae83a8891319ec7af42918dae364c148892d13d21b7c11b848910c21ff484e88ba8913382c38b8ce71442192c4ab834d14950a4611b894f0dae364c148814514422aac0ac8a3085231b5c6c98ec1046e1af41b2863b0522364a1fec6990c8d0dfe2518fea85d714e47b342e782ba0e1a11dc0370076132a11bc37f09121b5c524872910ae27a40fb866f0dba160448288ff1206240417c86bd1072255c1fe8d1d048228c40a2815502a220fc01883911026292c43b8a210cae12bc1a482eb1a9a311438e82370476200c1b788430f860b9c396483fa036076c691904c90731ca442b848906fe09f436b86bd049a196441c8a3113b2348c105883f1e4a25b60ae838e9073122436b8a490dba1ca44f4890512020dfc4b68159202e14e4488892d0c6618ec38b883913c527661bf865909121b5c524872913d207dc337858113b22444319863b13f224b40d881f704fa1ae435b8df71fc60e3a4fcc6dd0e2e20e429d89e399ca292a4ecc2330cb205146a68a21189e14d449689d38e2e14ec87148578e5212241bf827d0dae3ddc42b820b13d207dc1bc8c42918b0f24277485789121b5c52447298dae12246c9453f8d7614fa37ec4a30df9122635a84891b5624b2339c9d9003627e2276c55d0ab204c406a8fa689131b5c244801b0e520d241bf89771186231433988571c16339c4e984ed1275215e35a86730e4214e400d86d710b62044686884b216a2762394c489003613d436b89e513c5122624484f50dae1ad442b86d70d6a0df469e8a651cce18ec4a9872910ca14e476e485789ea215c29c8d9f1b05) (ReplayFast.packedGroup 6 0x3cd40568d5e8f571754499477f8b12161c30686c10d720e3c3a0c70907f234e2394c303060a306a390c2331ba51c661fb84b08dff18cc31d86a08df72f8456d825717d51be649684ec8dd7300466b855719a11b5e32b85d91eb6382a36ac6090c16020a35bc04f0d632d045da818318011aae33a8053009a101c6c646818cea18c4229869e8c3f01047d844ef809e014c27745bb9a96179429c8917122616ea309c6c5206917966a58a0c8b930a5c423445188b211421f5c05307d5170609089dc8b7f14ec51b45bb82b235922d5c1450bc1150e6a58a528a7f1eac2e0452f8cde0a32291c0c31c5a3ab2276cd4b148512f636185230e41109e25788428843109c30d8420896316242c38612894f02cc13844a39b0e069a222ce0b1a5a3b62205c64b0e310f2e329871c851b0dcc6ef81f71b960a321d4c22b03d50dfe5d1818316650d4e0028e848637106429b42ed8e2641aa175c0050635098e2e784a30b91098636f85d50f92406211bcb2f173e060c5f740059a9600120dcc04913bd05260a58eb10d62145a0a3c1c90b55037e33290ac816b24fc734409d8036004e1b5893c800b08dc7348261016a051c36f89ed016a051c36f86ab0026001411b8651013a218c3208595074a408401c88610ffa216c40887ed04c21b5c36a86b50292187c33481b901be24b42a286ff119a20fc8798263146614ec6764263879e3b442e782270c2e12341fc8ccf198e12147e34149816a051c36f86ab013a21843fe87ed10c6202c320823705f206e446686510d1e1a3406b9021042e16541d28039034a1cf43f2848709ea052437f41b989f6421437f41498ca21a3c34680d72042085c1318594828f004c00282370ca2027443186410b2a0e948108039016a21843fe880b034a1be437d88bb0a8a13ec41f81b9028e357434680d70291098e7e787b310ad052624387e5129e243439e41478372004c43087fd0292051a0dcc0b510c21ff404e86f90a8a004c1308353149d052605a801b013a1be42a2866d06a6282c7608994828f027400980b510c21ff437c8545000a037e4a789ea8027001411b8651013a218c32085950746408401c80b510c21ff442d88111b46098417c86dd01be160c37c892d097a3a6c0dc82630c3e19a433589152012101c2a0848f146a11bc28d83bb0292052c0a385bf00260c7c1764263846e02d443087fd013a218c36e86f909e2037c4968da30d761ad42dd83bb04c5001611b8651013a218c3208595074a408443087fd1016368c0d28261016a0be45148005144e1b743358d610b061be446a868f0d1a0c7c10784fb01ae22b2130c09d046e069411b8261016a001451380df05d624b206fc6dd01bd0bae4a28261013a02d411b82f90d761ad4734886310c2216c3208da30ffa204442a9021000a284c51384af0dba160c76380df0df220fc0dc892d09e2150427283bb0b7616fc30f866f063e07e428d877f0296051c3a042938ca23bb4734426189221bac322865d013a02d411b865104c239a443186410e521652130c545125a194438b886310c219043f687fd204222ec0e486ab1246131a0d2c4a710a903d64308e0a813b08dc04e80b5034a42742f285d50bc60be4513890d12120e9c25786511c162aac43188610c821f7c3f690991fde3b5438d84c501ea03440978df8834b027411b8651016a175484e8a27074e098451f871710c21fb43fe81a484c308dc05a85d5213a14fc519423b8cbe3da20d2d0d91fc1027611b80b50baa177c2e8809d1da2293a04ec0b5034a027411b85d50ba23cc405a82370ca217542e88545095e1c5c43188610f161fb426283a10b26197435c86b70cea12447f888d30d4608c4051826905620a4c130895a834b427411b80b50baa177c4228a4e813b402435d8f67046e194405a85d5013a28fc38b88650e6621843fe87ed0a8a06942ef8a4f0cba2424486840b0bca178c17c85390ab211ec06a88770a3a11141d08fe1098a132c09884b11bf1069605a82370baa027432886bb0a5e28fc2a2871710ca1ccc175855c813b1ad42e89091016a08dc2ef86bb013a39cc506801b13d9027636b88f1082219742488e16800b02d404e800513ea068e00d89d4800b02d400286811259001600285390d6a39f41d44005816a13d411b8e6910c21fb411d88650e66216c408809d05f215742ac81a50346188c00285e30bbe179449788e31d922342002c4f51cd221843f6823b10ca1ccc3fe88630c82194445d859520421bfc35586df074a086426384ed000a3c8a04ec09d1d8222fa04ec09d06fe0f2a244c5df0cda0adc6ae437f828a08dc84a80b50d761ad46c785390a760dfc49643cb82b2284a1bfc37f09110ea635d86b50a9a122204ec37d013a02d436b86d50d6a3c6c85e85430a8a14dc6558e4309a21f3c720409d86e23a541b883a90c8a3abc45488e711d602740a883cb006122a61b882491a790f2e33d86d70d761ad41e5839f1e8e171a42bc83f0685129e6968e0a86ff1a0c36b86d50d761ad48408f55079e3b4428185070b9e0dfc11380171f5e185c25380bf08e1212e13280cf04bd20fe2f2821920411ca61d08ee48a8b13d449643538a821512147c131034e361c1a142638a82139205ac83f10c619041478d4b0daa02d44af82370ca219d4131849105aa3ffc2e8859507421ca2131c28f0cea))) (q (q (ReplayFast.packedGroup 6 0xcae2a2850085cf022406780a4857b021c05241fb853e38b2008c1fb0b6e00441df4273801202920fcc213064e07e204bc5d50ba6150a010c0210656162404b83710c7e18b41ba837912f20ecc15e82c304e50af60108371012e1624195837906ea25e41d989a90b0e162c4a081cf05ce0af22c5c3751411162601083710c7e1b3467b43b38c6a18fc2c48d251f1e0aa204bc58b0b121634105802106560ecc190832314d6013c2eb80971519175e195837900410ece2eb81c90c7e00841b88d3d0b1216342c5820b06562a2c4f183b3102e24721d9c58b0b1218fc01083711a7a0cac2c6820b1516278c31a862d0c7a0ecc35089dc8c7b16242c5858d04162a2c4aa88d48baf1b3435c83148b1700841b886350c7e1b342c486b90b160aa469283148b1700841b882c30c6a18fc36686b9124e0c5448e82a887672a6c1908a8e857b29fc5428321057a29f2195c32b00420dc42c4858d0766082c49d8972876700841b886c10c6a18fc31686b905520af438386a107650086010858b0c7a1b0435c87070e120fe4467858713d218fc366862d0b120e3c0a086790bae184233cc6350c5a1a940748ee88c7b162c2c3802113d218d431f86cd0c5a1ae41d986a10d4a1c642ebc22b04e60c5449e87e51345162e010832b9196233c36086cd0b0e163435c858b0e0e1c24195822d0c120b5416c808303d604fc18a8a611345162e35c85870d9a163455283b305aa0b5c49e81eb06da0c544d143b38b1227ac2c389e90f5627ba195c6c10b0e162435c87410e0d0bae04484be85cf1b0431686b90ba21afc3838856857b16242c6828d844e081a010c28d0f9e008454f8a9905ce0af41758de911c50bae1758a9905ce22d447142eb8d9a2a642c486b9062a0c5c69289de857b1b3435c832b14da0af47858316857b0bac1958a6d12d626a41d98a95057a034c53c8139024203fc53a8d010f910af654c82eb12d60cac53683b3152a08742c389c10ca226a42c5879721ae0af22c5ca9912d60ecc54a821d1e16298c09687b100360d1a1d9c58713820e14166877f1106271a195c2eb15321b342c385890b1a1ae40238327024e2a34103820b054a348c692820d044e296454a83151546032445989c11152175c15f42eb95320b9c2c4858d06760bac546820704160a946918d2500fa296454a8a8114c23c24536818f14ea1e3c52a8257010e12fa175ca99067a0be42c3858d064e29b4175812100fa04dc0f68a5e85d70be454c86c10d7203dc07f8a5f14ea3e0455185b71542135c680870b146e052c50742e7809e014449140218b0e0b9c175801f00d2008445c811914c10bae17387cf0dc20a3431f86cd0b0e18b42c4858d0b1618f47ca8f9b05d638641618273039234940f6808100fa0cac4d486790b4e0eca3e4c14b136919e668083b38f7226d2195c0a30c5a18fc7ca85870b1602dc1d9832b06d228244fa86511a0219e44fd432b8b0e16342c5814502ce2a0c2d38369141227d419589fa85d718fc366896b06d20bac4bc463d8c7e1b3448c8e1905d724241b242e7851a1b3435c8315135a025e35c86cd062a1f2448e80970b121ae436683151a4a0bac31a863f11c63cd44bc8d5f01820aaa04bc6b90d9a0c543e4891d0b12349418b82eb0c6a18fc1a4863d01f2357c04b82ab07060b9a31ec6cd0d720c5c78585890d721b3418a8d25115a1f240e4814b0d9a0bac2c3836b12ae252431e8533088a251a3e4c6b90d9a0c540e4863f0c5a205c3e48276915b29c4534832714e51f2636682eb0d721f2240bc5870b120ac416182d5131e265c4ee8651115a205a4d6c5891a4a18d431f85870b1a01ac026889f03d60b0c1554817902e40823e7c589051a265436686b90f9e2a644d689d9062e249c4efcf0b124527662c4895b0b0e29242c681ef1b7e27124d6c58915321b3470c8a0b1216243c31a863f0c5a16342c582c304e609dc6928a8d05560c9c0478a6d006203fc53a814b1a0228ca3e7c5890d9a3864505890b121e18fc31686b906d60da44ad89c505861f3a146c5890b1a09f41058a91051a07dc2c4890b04fa2554471428d851a16242c6827d0416277c548492394da0c9c546428d869209f44d686b90d822764383870907f2279c11c83490b121b342c382b11a720b5448e8315124619bc48c828c9247161c2c48a4912b6248c4e249d984fa16244ec85890b1a09f41058a9093cf16242c6827d04162a4436086b90ba21c1c13e858913b3006c4ec49e386e6277e50581f712f124ee548893b155927762c38589132a265c2e9898e93b329444f781f71331220e2e98aa290af215c2c385890a86220c52749778ca23f747344955919e243c0fb889e907f292c41f89c691c718fc36688e2928b34ec4d4493f93460da44e8493b85062a5a04ec95f013a2502499c9d51456006c4fa49239d6a43ec7a1491d8b0e163442249199b9e24361b6836b1351242644d889f1fd1240e34e838e91ff1bdc39f48e39fd20d9246ac6cd05d618fc2c3862d0b1a1ae418a8f350752357c05682769153161c2c488a891a300e410c8dc8917708ac30f83f9089d18f62c6858b0c7922b6336866b132922a64e085d3138921de03d80790c21215e2c488568c7b169c31e485790ae177c2e98a5090af161c2c48c851499211611481ea907f073c4ae47e5839e2a1a3e7c2770f93) (ReplayFast.packedGroup 6 0x38c16d48d59a0a401a467c6d30a0a1ba438440f58fda03d2465c481084123262579078918f0c346f682649187033c1088db905cd22f63ac81109173084419386d586063c8a00ac0150da90fae00a83ea8e4f005439348b5802a35923b9c0150ee522be00a90929153005483643cd802a0f32314c0150c51228e00a88d8914300546d6489b802a3d8a44bc0151b5d225600a8e509123005467145a7802a169a447c0151a21222600a8d4e910b00546f84883802a3842440c0151be521fe00a8d1490f700546dd4875802a36c2439c0151ae121c600a8d6290df00546944031802a00c2041c0150105215e12c8255157d213e57a8257183d20de7f98f45109d20d600a83f51b4d20ce6b7819b03122e42316c4070c5913de02584f68b13012c2c441f9842607e2309c6cf0c2506e601c81b884a3187412845a98c8616a23e4c71512e919e602286788f6f194c4d7479b86ce3e123b8c6530f350446091811081e303c47cc46d987a63eea365c2ef00dd00f6209803c8c6b037431a44b5896a3f22360c0051cd91ae60028f34862f001418b468f800a1b62327c0051e0118b633a89f6873300141cc430b8dba0c2a2d4c6331c6514be00a83f9045a36ea088c0ef022113de06a862c89df2ed40c78b40898305f45854289851223ac2608675122e1a0c44f863900ce01ac72d888d05b60adc63642899a06130433a89170c9a23dc240867b121e1a0c44f8669009a014c02888ef07fe312465f8b3b0b6e0a2441a868c8983013402984710a7211cc203841111d639dc47744b18c5618c423944a98dd213aa237cd771e9e21521f6c01512fa0d7c11684910cea101c449846f1fce03741f68d290d721b2c36084b10a16236c274448f88da28e218cc00506310c562368fe28523096417341fd81ba38b42038296836b06d43eb85d503f909e601a80c50e5d097e06680d515f101d602584f7106d01ce3278233056e097a038c2df067a3992037c0050629010e00a86c50d9e13bc7e48030807f04e4541403d848e030405040339a3640e200bc62b0c7609e200acddb002e00546a58913007a237c7ec80331a96226c01e88df002e216c68683771d9500f600a8d4b1226192c00b8033113619b401f803d11e6010c44488b911ce382c24088328087192c019889b0cda33fc80288631202202c348868f0902174446788e6807f00cc44d82b1056e4164444403d9a9600cc44d801700e201bc01e804300e601d401f88e7091e101c45c8449111219841b6823319fe12a46d9403f9a9600fc01e81b110ae05c414888ec80cb0df474a40418c96437200cc37319e1005e6a588b4802b00f40208831002a01943158017116a21c460e88a10c4a228a00bc0650c5600f40208831002e220c1b68875183a222200bc0650cba010c2d4803d008220c4019801900e6080c6f38017112221cc46188bd118e08cc33788a8802f0b7c03980330032080c6f380650c56010c2d4803d008220c43428017111221bc3e4887b183a07dc3db8c090b2630ea00bc0730066006410180650c56010c2d4807100de00f4020807511aa36cc43f8895183a07dc46b8ae31812095c2974015807a0104418803300e2005c00c8073002a22bc442836d0406232416f84c111f6073c0908b92898300cc44b803f0082010c32d88810b5a241c2e886e103ee1dc461d84c116b1005601e80411062005445088710066223c45a803d0082232c4d388a306fa0de481248cb80e600cc00c820300e2005c63b8c3f064e04845d140159196005447188f8802b00fc01e8017002a215c0d8838b02e20df40ad48f980e201d428885451939232e01e8041106222241b68033113601c40378019008201cc03a820311960cf46088c33039e07dc6d988811215238e47c88e28a5f08e42974909981e2bac12d8c5a91f300fc020830106062d5a471c03f0082305c1838b6691ab073c0208c1e919f01040219072917300f4020824118b122b62408cd091530db432b857f039e22b467c8cff10c61e2c4548818915b1f444308cfe9153106c13248818cb62202441c03f00820c4c4d348818082010c79b487f808616a46f388f890db0b7c37d4857807e00f40d8853102f1210e1d387e4902f001438347e599fe34b467c47cf86f60e323e4c8811bce21fa3cbc0471c251e3e0e789588f0712047ad46fb8afe210a35fc25918190aee6cd862702910ae65dd8b17171500ce3c78d1f1bb622d43c7803312021afc0e7865906da00f4021871d10c6190475a8e630ba2239c4698ed10f0500ce45a86bf0cb20db412680190082010c2d486d3205616bc48986610ba217c4473890b0cd61c74431886110161fb432c886d007a00cc0208d5d0d1a0ac415c82bb08f6120423f88f3036228ec37d88ed1b9212bc0958133098d1e3e3cb8e090f1d1ece0988b628f5732d466684c316e91e5e1c088cb12363b0445a833d00e200fc01e804300ea1e5c63e8179036214423cbcd7b06f63a4a3c7c8cb1236006c46f47839226174c485477f8a8a27923a0c2e10cae391a38cc3a719f11afe44482c320b10afe34583e3057d19e60658fce8c7f1b843b8463d8ca63d3231ac29f018518b61ea85288baf0f6429441fb81ba07ea25fc21104b20a1425f458d864e3c8a2c5c74b014916261eb900087671a1430843459f9a3f420fcc127064e07e41a287830f65)) (q (ReplayFast.packedGroup 6 0x14ec15d434581a20d1215fc0d7057d1b5e33586d69153001445448a18c8a2282672cb41180205f45ed4ce397c62e640c18b2699ab1b4c3038706998b08ac0e34cc386460c845cb4cbf99a63c446374a1f92a20adc4c349bd937a287a154c62b0c660aa261bcf4104162dae178806e96cb0d6c1c14b55845207c248ecb6b16ca0c045aa441388263f5a0f1c1e312392ede01b8e0483e327cc0f84a25944a2f045c881931805289661b817b03022eda50fca25143d32ae6398cdd190b062c0c38b0c8b6307742d84c7d819a029a639cb911806067458e459b8b361832634c0cf01a2319a62ccc8d0d16320a62ac2190426302a624c3ff006530ee095813116cd30de5c4818717b90dfe1bf8bf296272c4c6024c33818e03345634b2996522ff2617cbef17220c9c5f14c2d824604b45cf4c1d8cca09da092c12502622e7a60ccbb917361a2c5d84c13865a0c9c63d4c1197522e641908b9e981b2cf45eb818f176113be2778bda96032bac580868b15f117266068b5e88cb11942e44c0d96fe1a2c5bb4b3199a231b43458cde94c7298c5984b8587ea12aa531ca63162a060c5c44a6382fa05ec5864791960e3342260cb8514c613043c845fd8bfa020a45cc0ef1171302604880b8881b147429b40a1881a028218ccd2514ca0c624f9c31713e60c4a5fbc897062d2e165318b848b87101c80e426f8262170a134c26904de191a318c6311d19286e31590f0937b177c2ec8a1a8f2b19243ca8e3688131a1420485df13792c9643f8386961f012c024804516492b660138b0e959700dc01d803515952b1656c80d315892b6656280d7019e2b62564c037007200d45644bf18052414215cc323065a30d20c4c18905712c3e015815a950b3c3423a42b985722a14587819b17012f460bd8185030e2f425d5c045010e00d439e82790e920adc0524b93813e00c213cca8704f126862db89a096eb3c7c3d64b6980a208940414b6388d231825acce8f0d8a33f25a5cb2b1792063c5cd4a438aaa155c63447259e821c944c1483390662cd45fb81831751281e5038a429613088458447b394da1eca0d7c1af09d91c9617883188e47344c39287230c560c521e6c0d5079929660268a58960b1d4c543c751017906265428a87031206145824b3b86ea25ca58ccb1919aa0f646614b1987c60f546654ae784520c4a56bc0050e152b1656280cd01aa2b9a562cad701a22f9255ecac5163203440658abc96332b640628b18958b033406a80c7158900461ec801096632f0458e818f17212ca659e818317610f360638b3c835f176487441ab835606bc041439f879a0e7a590cb9f1796063c5974ae9871e05045744b1f87aa331258bc0ef02392c4e5dc81831689175e02585d696230a947a04b0987ca3e4a583c0e509552bce35c812095c71b4c6844ab195c62ac2574c1ad01052b8e57183850e221b24321862f0e2a2adc553816b02da0c5c5794ae395722abc571837515d12bce13b891895d31c4c388853b13b52b8e38987110e2a14ec4fd4ab1956229ec2aa8ab895bf0f6c7e14ac3800a0c3c3684ac184d6411a55fcabf1582087c1088c3695832afc616821518a92afe1098221043a30ba556cc390422315a552c1bd01f92a8e181830718252a86181836e953f10f405c45258c8e149469348d18262234254dc13b07d52a66110908a952f08647e044398aca10e44d74a9584d6403a548c29b151f08941014a8d85ee184a545c6ef09d523661bd8e190f923ddc46c4a8797062eec0c18b10950b2a140ca817f03222c1a542c2b902fa05ec584425784ae2ca4560825b163d2a0610c821d181d2426484884f9c06213a53fc6c50d7a1c1a53ec3ef095529e60268ef1011e21c41cf803094eb14146e34a7390e235622c3c23d0b0e198c3234a719b1e351470e4a6d825e04cc09a8b4a94d700dc7c640118efa1f4c0084a69837a0a7402883f30b4634dc4fe88711f59165e6a8833d0a8501f603e859694cb07141034a6382361e440bd818316251c86514897f128e26c43908a2094c30b8417289a294bf155c5bb4a5981ba020a52acbef190e155c6414a538b463d22526c4070cf611ca524c051044e020a31fc2df0c7d291e7a4870c8933126424980828d7f2bcc35f825504b62ba235fc6bf15bd290e78c8cd28947128c1a3459384b6164c4ab4a3b80f6020416d485797922f5c3458bde84af215c5908257158528e61ba89d4945f27841ba8a02940f15542a98cce86e7280c4f08373130d28161bc837713a127fe2e8870c93f3274416f89a893ef3064639830516d127ce17881ea92af352c4ab49f1843a372238fc55f10461c7a4f3c5d31d69278e76c8a3093bf23ac48b848111ed1a4e32684810d25277629d8d7693b30ffc6cc49af80fe3a1a4d6c4b10d49269e32684811c551bee17086fa87370e6c1da4975847a3ada49dc06f05e2080a493c0ef1f311b361b28f250d9a0bdc39349238b0e1b4c368491d8cc6402a15fc21f057d246e0b38d0292270e24485c22900dd241e2bf830705fa2eac2cc4901826a3e9a47dc3ff1eca382a102c2230409024e04980b891f30fdc25548f39a3a09041778e610cc6079c82248ed8ab2429434648e7816e416c72d48e3835a06a400a48cb806a00ec46548df8dca1c22464c8c91c9e38721abc03500760ffc32683571191236617b887291af) (ReplayFast.packedGroup 6 0x289a387cd83048215046fe870f07fa37e26c1cdf50a82360a700c5411bfb0f3c1574df997760d926facbbb1c31360e71a8d83071d37ce37f83649be338b451143fd90d22a0a010c02107f910ae010842a9bdb00848504cb5804232d2049c021012535be0108d6e958700845614d1b8042346a134c02104d12e4e0108b929a4700846914d138042344a56cc02115b133e60108cf8953f008454f446580421192391c0210e45236601088d88a4b00842924a73804229ca534c02114d107f601081fc862b008418a4431804210c2247c021091d1f2601087c893fb00844fe445180421142176c02105d91c9e01087269ad700846b549258042249204fc021013d37a60108fe29bcf00847954d9580423652699c0211fe11b0601086c0852f008414b410580420412151c02105452f460108f6c9707008479641038042040a380c0210e0110f6010843c908f0084423405b8042016a266c021099926ce0108d328c8f008432346d180421b4218fc7fd0c9619ac81f881313ca41d42ec8ec70422012427c868d063e035c48046cd8cbe0904366499d933a07dc4d94b81843e388a56bc17f15ae2e045e88b829bcb06345c046818d0211c256bc18115ad2fc60518bf083c30b940f04b4d826a2d326b2c2671ac901d61ea8074918700d44614adf806e2b7a366c7150d990a4606782909bbf04b46b840219a960082676c56d19d9376e115806e91ab1a0c46a4dd587ca04a26e9c12114c50ff634a83fc9ba330441918cb29b9f049c0988b909b97183403d861710de0fdc526442b8cba10ac3234dbf8cb621126b0c2d90c7618cc43a86010d3e0fbc8774aad9ac22ab26ddcb4703062c0a6dcc0e705b536de50d82710c621e4c0f64cb58cea191c22986a496c32d8465a87969b671bdc66f4c139886304c5d44db1805e0ec26d7cdd91b5d2c7e1f183e1163d0b1613882c504ed11ce50d863108e52a2e1e78a8a999f0fac2744cc39ae627ea639cc73199d175e10a85d68dbb1b7c36e4b7184320884615403b806e00ec5b84cb7991a2dfc1828c2a996b31ec659c32d187130ce6198bf115b531ce3458cda96c3049c5b04c0798e625e2143c28718ba30c41458b2a91fb23f457d4be78c6637425cec929127a07dc4ad42b98572330c5ce488989d22f9c36788888dbb1b744f54bed842e08741088c0682130bdc08448c5806222144624be78d6a1aec2744b6186461e5a0dcc30103712d4e2a88be694db29b45a98ccd07be32ca536c3e116c11ece3d98a6d17d92a167fc8a8488c70fd42314bed97da2d36096813116992d861ed83e3196d1cd62fd873496a70f741f28cb48bfb142c28480828bf717ec2fe4aa395462d4c1808b609b5f23c42754dad845607a26d5c23f110926262ec85df1311369e7c4854287d30fa47fa4d99839e19541324d939e823484138815f070d363643a83889a3301340298d189b0f260451981f713b5360e7fb870c9aff19f48434d73946e006c4ed47958bbe1e521e2c67b078a17ec84341a3834628aa2e7c67d0402173a5fac67b0e6925f632a81cf12fa0d7c2e882b11baa3ad25ddc6bd0d8a1c225c7c5d112f9102e43b861110de0fdc23842f59b4a219c205427984920bd40e34045808a09e2361c6bb0d861c1a340c6811d5506be27681af1f0d05fe5c7817f17e92e0656b8bbb033e2e0225fc087097d35c601b8e7b01e13586109821d18612fc661980c516390b0601a821d04b20b025c5c35317e22fda503ca071ae123f656d855715f1161e2c3823d11f90b0606b8d6109020b02503ca07171535c65038bfe990f321c5ec4603845607c2300c6030c02020a6b2c1bf10890236044808d158d2f766b28bdc9adf115434d86971fc935966b28c6e990f31ac64e8c8715f6358c5bc4d6595fe2df46508d6319150a4612c87470521358e0788ed70521358606b821d1099028612380a0971f05fc5c74c9787e62922601cc9f192e31b25c3c29f070505fe0bf8bd1170e06345c14ba781d61a7447c4b8b980615445fe4ad7832606645c542698d2e2b5a0bfc17f02f62e9a049c0e304d2024a6afc2411acd35661bd8ebe9a9f280c6a6c9510c4a27826a2c0030edd34ee38687090da63d1a2d8c6630b612c1e1fb8b069a3710d46fe4cc587720edc0408fa4977f08847874b8f977e06445c74ad78d360b5468d46ed9d1e1bb43628ad691570fbc226407b80f622aa65eca0d06ea354259dc3d91979113e662844e96132cec4bc4945928a268a156c13516110916122837b055907660ec806e9a5b18cc1554d29a10601ba359c1bf04521aca693c23f0061348e3898d7e9a3703940494d138cbe35ca5c9c6750922344c1af4a9f81ca2a7a56ccad917e203fc5c94d198cea11e268ac3f907ea1a9a689cfe508e52096026805308e10b3e6648825189d0b2616482cf010510ae21586a49a2328341bb89969a130c8c5b34d0585420a642e74cf9852a0a843234cef88be0622143ccef05060a1c5934b8999f22e240c8819516192e2658a819b171133e659a8ba9031e2f4a679c3cf149933b66808536990b29dc0bd8a6e98e70adc4a04a2398e632145114ce783222f6a54bccaf176a066c5a0434587aa0d123d9c12b0f6529860968a9693f329844fc491b9236340258bc123162d078e30381e2896b103c25a44bb8ca612ea4b4c64d12d106d610a81b48577))))) (q (q (q (ReplayFast.packedGroup 6 0xc5a079c1651681008e5978051009e2c342a48639004616345814023809e2c34011816902c62c740bd8b1480472b1c01a80531672008c0798bf10b860f641e98b45166e3c0c7dc8b230b1e083a2e1c63900a2013c2a48b2704262c3409384dd1f4d03ce31c8051009e1524586812702ba2c54079811d0ece1ed469785c28c7318e45818303166518e617c88088b8706441a683851669083e0288b27041e013c58681270a92170c581880905f21f5c3ba87af0685170e182858d8dfa2c5a2c3c213064e1e5a22cc3e1026a1cea1dac3170d8a210472a8318869b229c5f5834d02d631b21a6c8a717d60d3422c8b4b17362f240c88c5d18ae03cc5af83b515d6036462d82a5060630c4556858c876b2d7c4538beb069a11645cd8bc918ae03cc62d8303124e1d641da81a90b0e3c8a1dac8a717d60d3422c8b4b17362f240c88c5d18ae064c637832718620a9422f8f4118ce31a460783b51e0d161e5af88a717d60d3422c8b4b17362f240c88c5d18ae316c49387590e96036c026820d155a2a04110805701060a94638824d1f4217cc3014459914e11645f543fd86063efc493434d82722a0c62b8f0b069a319c1fe83f507de270a1fecbc907fa1d4c3e9858718be170c26b86d918c1170e2c38f0b1385161e09c834d18ce31b42198b1b07610abe374870919d60aba1fecf0b16be03c462d434d9e162d7c62b8c5b007e2f2407883fd09aa31ac26f8c6107ae04b4636804b009e04e4090802d004a2fdc3ac874b035a05b457580d1011202946b8841d049a0d3462f43fd809e3c2c09c8b5f18ae316c01f8bc9024200b40128bf706060ff463781971656036c0618e091a0226ec29d89b4893b09c450d86310b0d0ff60d883fc88b3058463643fd914e2faa1dac3d516c50eb627a826e869b0d345298c9718a90d36109822116e211ac629421594be2de20fec1a11652155c85b40b19ad6090441480b103ba00bc05b86650c7207f429a849c83fb18e433280b11e4a35d438a81fd1eee090441481bd03ba00bc05b84190c1609341a68e5b1e5205940b08f0311e20ed46ec8abd161e01fc1e881210e1a1ecc37c8ce31626085442688fc869b35d4150837d070a35d434b8241105208a405b86650e2a34c4246845d08b218441a683b50b850d3612088291aea08a40758083161e224405b8419049a05942198acb144604ec1fe86d70df20d345f880ab0e920eb466c8c8b1f5633821d6c53b1b0d0d3657f8adb0aa62bea058c0b70c16090477b80b102aa00c41d684b4816335d430582c3069a02dc1208ef714e6199438a8cf51c4e0e1435e817502e234fc08c903d00fe2eec05884331a623dca058c6651e520eb401880b1062a2892305c2f702a2389a304c56309c91416282870d0a821824410860b035614146eb48218a0a150447d466f8dc219ba146c28d0e1519fe69281bd1a82421a337c66f03ee20822a4cb27064e2c3225ec53b1d21110e33f8443097a15224c9c14514c5217e172853b029619cc42f885b0f7a1c5c403861b1b352646325853b029617824c6cb831b89262e3368d5c9313045c4f946d797c631440c0818b178e1b5c593494d88c227f2420c2251081250e50386f89277238c38348fb809e342a452c65705c20da421388a485db1ba417644c182ea05cc06c8f0b098112660ed849891e714242858d8c86630bc419848419e8224ea04bc841012e26442ef8992908326344c4898a8f9f00143748cfd0e0e142c00a44358486349a214c4350852191a256c497071e371c281850710e90eee32b83bb095a23cc4d5470f941a0ce44e346d7871607ec1c7469f9be2289229fc1f7144d14362868505023514c644187ce8a1f2814584417f82fe379456b450d89ca143c2868875071d13a632d86010d3d139608d84970a8238d2256c6570ca228421ddc6590cae250a198c1db00dd046e6a585310662046c4fd8d730a6214d450988fb13b615ec1ba870f136a0da43a08bf30302328208dc3310a6214d45098e0b10c6202c32b8a35023628dc2a0857b08f61b5c5198841130219b484e868c82370cc42988a3511f638044ed857b0e1e26d416f8a330cd61b846fa86e91302361c1bc894d095a13a4272811b077614fa4a6c9ff0c7d23ee2b28a74882702b4060841290d73b44513482da196265219bc6df066d0ce60a582e106d21c74019885b0c4e40c2198c3390a6a0cc44ea893313ea1ee43708d828663195c1ff84af1cee14e447d83311c151c3e5ac838f0e1a045c44746bb8da6198c2f8882c866305140c08863144a2ffc3ef8f0b06622d3a24cc6e9110a1b0219cc70f0a6a12bc24c8339136227545148a2b209621843fe8e9f1fe6124e84e8a2686731c3c24c8535095e0ce46a885430682271c71a8841067a0b7c4cb8379201a124c35d8a4e867339dc29c8e35067221061bd838a867311ec29c833913de1b5c24986bb13d50ce623d83390dbe1b5c7058aab10c205140c981990f523c9419b89830ee735b44e243398a7212bc4e4899905be0de424986bb14a2160474f81f70dc2210440187a70672311235dc6ef079e3d548658ed11ada397c43586bb004e3ddc8328f411299126629a870f095e0be40028ec105de12644728a291456412c431886110160c7c51387731ada059439244999cee0bbc29c8e35134a0d4c0378117045212626c1c5411bfa) (q (ReplayFast.packedGroup 6 0x806158838e839b144c29b8c1b03de3c940a2884d14e106de38e858d10c6218432087df0fda3b642128fef1106073404483e301a23732033c21b0c9235540db84af011615fc12881b70116086c0fa89f5048a0fec40884af0d0a163c2bf89d505be1d0c3708a27078a35b41dc84b504a6080486580271e4a3ddc0a28d8f0a72019a100c60b040200c40aa841284a7163c12986670f91094e2c7894706da1c82128ca2b1e8a2752122c1f513ea2044257857f0f1e40e44a381451c4e0b743a189d50dc2289c7928d7b219507d63248338836f022c1ff863d08f6086c34284af1c1e13c4237853903ea06dc2a241f5895e1edc2378e0f07fe18f4068848107c2215440a8811188a20743f8871b11060e9c086808908f614e41ab857f0a021fec3f987f50fd21f4c6e080a50332064c0fa82450e860b7c171825107820e54466872a84a3215440a864904a1091642a85010ff6205432486850d5a206c12286e304a319ac39b824f20e10916278833b1faa06dc47a41f58fa61e943248253120e0bf418187370dc60f04199839500921cac0fa80628437091410d8a2901161e3c42e8946848b086c51482510a8a28ac04584af0ca21e3c19c894713ea197c16a82451bc625fc4ea863f144d094610d82511432239447484af011639a44ac82931b3e385443081cd074a20343f68559098e0354087892e84a314ec50c421b811621543e8886119fe21543db881510223114257846f1c1e0ffc31e855107c203447c8874f0fb6122a045c9b107fe12bc43f854f110214e404587b710aa383c31e80d1102a207427883e108f620443f88c450e36220c83d87590fce122c34281b7836215d2045c9b110fe14b432983a707fe19043ef8ed9083e3b5410d80d107c61a1c04582511dfa06da343c3a70ca61f7c76a83ff083e03443208ed90a9e22cc45b8687091636d43f18dc111061fac3f6881110c240e438e825b1f21220e25783a70e3604bc2624881a12a35da0dbc1b704a2074243fc9b1107226ea3dec4af046a0b841aa87bd100e146a43dc9bb090226c243acd7b142a0d8a304c5670c1121ce6a589788a4319ec29048719c1a1312429cf0b02e110262048454909b14ec51e8771143120d640587df0c9a108c34880a305623b1208cc4df1d55016e02d81188c0f181c0f2900a892b1254029434f87c20f94660401d803a0d3a121c01d048515d600e85748c1300743044833803a24ea058c01d016112b600e84ac904b007447947cf803a1f3a274c01d09d114c600e85308237007408d44e5803a139224cc01d0931143600e850c8d9b0074366475f803a358239ac01d0e6917ee00e85fa8bfb00742fe4727803a231238fc01d1111180600e86008d6f00745c546ab803a2b62164c01d0591184600e8b248bff007446c41ab803a06aa2e6c01d15d1172e00e88e28b73007441a452f803a14ba00ac01d0029169e00e87268b0f007445a4573803a22ba2b5c01d1151159600e88a08aab007444d454d803a225a13dc01d04f5152e00e889488e300742d34435803a223a18dc01d1b110c2e00e8884859f00744414289803a220211fc01d10fd020e00e887a80db007443a406b803a21ca034c01d10e1019e00e8852806300740184053803a020a028ca4318c5013e5218c64809b00742038d31047e148421a402397d215545f2401d803a008c026856500a60142026c053009a013c5114053804600742b9856b11f5014602686b68047352c03388f7051223bc028806b00da0b3c0118905107223ac6b686ab0c21008e47b828911de019c16785d100a633240288c4f003a11ec034802319ae404c44885ff0b72245c325853b11d9008e47b8067059e13c427a88fb123e17fc48b864b00450b3e02980510b9a0b3c487406791ee007423d806700da0c6c238890f0a9612ac48b84332096192c33588630616202c48f868d0ba221322a5c2891b7a0072238c0511ad90c6e144801d08f601a40298051009a01ac48286511cd2218c405831b11d61aac48b854b121e224433d8dcb0b9510460938586804714e40268023003a11ec028804f189e2ed454b86b109de060c1c2815f0e3e0d3425f8afc8513151c208801d00ce01b468c90f3095500762a68471122e1534238875f0512014c028804d009e209400e816117120e1446a401d809a013c511883314c60dec00e4825809a014c027888d1652209452689de911b014c033804d113e16a4144804f02c22e24606838513be0d346ab82b711192096028804d009e2554671475f809a013c0d88541144515362a6882488e311c4026804f10662e2428cc161152d11c6029804d0a3214e4238451980a6013433a8eab135a0fec2088d4b0d56013402788eb11de0e14705885b1022264c28c401f8ebe1df478a811c803b007c00e8de09123014c028890f0cf63b0a433c37b070a3dbc50d863108e921363308ae282eb05d44bd81789043431465045558aaa2d4a404c8671fb10d3e00288970da108fe332823f0c8d090e3328647048636aa17ac23506d60bd41a747d79e1605da339c53b0ce51e5e1b5892a8ecf08f46ca44559a962722122cd81124a11541224575823615d237ec13101a627c234bcbef1796060464546398f7e3682247c099091d01ee6b68ed100f629220dcc13504aa06e22e1c4d91319028605780a08b1b195c624420f85e6) (ReplayFast.packedGroup 6 0x4c426f8c9907ae0112069c4d5193a2fcc1a68087014600d410e80d31506137c64c858902121d242a78def1fa2029420c824d121226bc3078d36839b064c65041cb88be32820ddc10b1bd631dc5d18bf3030a0dfc64881b7962e0c9c5888c3e81eb31dc5538213043a088461f8c5b01ea328a0a7c0d1018a053a0cfcb6d039231dc6f58f071179063606a80c7029f326c0a6c45f166505260b08bce828f051c11480f701f23d7414d82991711051e29783a12185043e25c806e821b1a144d7410980960f5c37e40838452020a07acf03005a29a2047c08f0c69022e116831a80e3048c01b804707ae3f52030c9e106f2261a001c0d5000500260238219060a29ac08880610eb200242c5406795a62b1c0c18ada8067163c01980670cba01c42508535080e414c79f88f11d56360406c40718066019c32e8675092201c405b82d521620b1435140718066019c2c781090116124448c807110c6216c320878b102203d429c8ab107d903d625785170a2a189c08683a111a6028c0a580f51351043625785150c362e3c2ca4109880e1974492875d021a1c54699824b04920c2c248865d11e20f2426f8d8b11a600c40b781670211043638a865d080e2e4a07acd991281022e4dd8a03220224644a8823512f901c648c8dfa80cf01c40338033016202d45064071821a01c41b680670116051c0c6814919fe218c3c5864110c21f941d2878f043e174446480f5039e1bc425780330832053460d820102c205ac0b68bc316a22b740a7810f0112033c05387490faa1cf42f58073113905361b684af0b1e07bc792814f029a051451f853b14e106366038a0c829b0c745fa4149828e0ac44d2414780e20434045836d0f1e33fc2e888630f16365c11989970ba63b444ca410d92ba019c038808b021a163c019893d028e25444a984af10c23a7c4a7895a828f24f432884af209614ec43085e11d3e051445f895a821b25e44a089190f1902d60458067006602c44bc866d016e02d403380330162174c84e8a0a81eb022c0388067006603d40868979141e19b42ef84891aba25644a082b1028d0436058814912be40144cc40f580e2019c25780330afe28342a180b101ea2572045c07100ce00cc0458a0d1d4625043c785d10bbe174c5078a0b0dce19f4767408b811612bc038803300ce053467f886110c619040a7878f0ba204347688a3e821b01c40198067021a05320a7c9e71d3e27b2086c10d19fd053638a8de7095e257449e904b10c2216c4368e9f029a1b6c4ad83cf0b9e20446c78d2b028a21d20a6ce9f12b6253c29d8950829312bc2bf85df106e1e3c49e40f599fe218476689ec80e303d44dd8067135201c44e3904b021b216c408853b1cd6363a07ac07100ce26a4045c37b140101c64b580671352271c01980b1126a0adc3368d5d0ba2174c76889c480cf00cc03380710116271a054c01b1345022e49a82350c920d2428989190e3a216c4088d0d080225ac341814b19d20aec0a489bb0a7206340cf853503623dac5de8abb171901c603384af0b1e15fc17081f512ba20fc48a865506ce08d438e878f0fca26146ce814d10c621841d282210e861e2c3d086f5064a212c5db830c80cf0d2401980670ca21c3a033c64902963bbc4e989bb03ea2902019c08b015212bc1d3806701ea1314264865300661bcc48381bb0c823b6417f8e9a80670434019909d00cd00ce04580a9095e0e9c033803300e203d426284f10ba229440a781b71889043625780a901160e9c07a84c90ca615fc08689070376190476c82ff084e21841e541bb90c635a2086c0670ba600cc03880a9095e022c370814f13da31140a286cc80e302a407a80a9011612bc038814f188a05146bb83a7099213140dd87dd0fbe1f44431810d1db106ee1d3865307fe107c25d85510362280a0a7c3a7100a200c40386410fda219476c84c9021b0c1c6b440a980ce022c0548591095e17442bf89d51aaa0b7c0868742815301c44fa84af0066019c2e8808b0afe02a43f787eb0fda190443086510b321c7417d814f0e8502a625785d10992194405485990fa2218438e8907029f2754086c6e110d502a632884af0992043426282410e2a2394474824d0ba215fc28981cb060e0bfc38e8861084e1b6c3798a2b03760fec202814f0e8a344c0548a290ba6289c33d85c71f6e324c578853702da14320ddc6510e3a216c40884f1207206de0a290831c4d053e20184050e5505361b48d1680e3022c32883388067019c045857f006612bc03888e911ca251c4fa8655039e0b841b38235039a37fc6cb884b04ca087c0a781b7014e043c3a4830d0f361e043d1879f029a190468687430b323d0c1d1872d03760cbc14181fe829f08d41b382e1039e1954257873d0e92053c10d82650f121e1c3d086fb1a1a0c247a186f5064a2eda0ffc5b503fd086e0db80a6829f08d41b382e1039e19543cd88c7029e029a0e6c4af07ca0f7c43841b786ce022420287bc80e3022c4218033074e194c1ff80670116221c4458919036d00ce045803300e2210c41c895080e3019c2e880711da2256c2ea85d312be14144ae4071806606c404581cf0e321dc440e81450fc21fc425d40338116163c4a381cf06da07340d88cff10c21e841b68033028a35ec26089d50a1a01c4515403399fe06c4431878b06da195401986271b2e))) (q (ReplayFast.packedGroup 6 0x2240884109858603d406d8109060e305c06f900f187200ac1968e7f173d04ae1618d1f123238645dd86bd0d8a04a6297870682130424088cb9f065a30e414d819b165d03d606d8385064603d416180030606042408883531eee35ec1c0900f02be24d4091cb9504b62b4a088c0f51c1203d4161800301b60c0c07b82c713e60c4c18b81c102120c8c1c28c11040e06a416783c70be60ed2084c03f011235ec70480f786ea26a207ac0db01ea0c0c00140f586420c8c1c280f506a63ddc547837912d63b6c01f8b9881eb0dd41bc887281b7036c07a832116cd036e5ae838516de018c06d803f16920d2c1c281c306c60de40ca887305362c0a07ac38516dd037e7a082c308d5036e1c28b6f1a122d1a005c2b90015020e0418ba881ab31ec65686f71961034e1b082f71cfd034655189f6814f1b3c3628ccf0c250226785820f1cfd020e1938c4280eb32246d98cd680e31814386404d8cca0132016c0b704e2239c06f83ef047d002e62082b9174a0c9c63c400380062e8c016806317e606340054063805a000c5d18071166603140c7806315e901c6069800317462f3c0c98ca1021200b457a80d1026900b60168b3300062e8c1bf818f01a62f3a016c0710106327403a8ca10aa2326c01683d701ed00b60418c9d00e201d465085511936327c0018ba3005a2db40918037008e430c2198ef901ea3edc1c8872f1f7a326203ac083193a029c038808308d2326422f8c9b1bde327c0b080db00062e8c0168b6d024600dc0238bcf02da2bd406a807501020fcc0888ca30186009c07a872f0fa6080c0a783c080eb03540388083193a00b45b68003174603d401b808902520e4403a4129806e04a47e2411184fa000c5d1802d16da03bc0918037008e0fcc65182bf18b60a7c14d80f516c2324206ac083005a430a038c083193a044464c802d16da327c0018ba302562fcc0bd8bcf06fe061464881fb069a035403884e50a8904ae64f8149022232640418c9d005a2db464f90c300062e8c09585670a8a03d4038412b800607345d14111810632740168c9f21863edc20c843319360f847908083193a000c5d1802d16da048c01b87630fee04a458b8501067e31da06ac211042e30fc5888c1e8107020c64d8003174603545f9837f02f606145e78c9103f60d340fa800317462fcc0c38ca109a232645f98003174600b45b68123006e13dc3ac87650376044206acc9f0106326c0018ba3005a2db40918037008e05840b68bcf15ea064c0c7819101a232845998c9109a20e1464c834d18ee0f5410e819f0a52307c3b281b6810703540418bce81ab034c5f9800317460dfc0c381ca8107000c5d18193031e0534650402d810600b2053c3e10269018e0af8bce805b327c5f98003174605940bd8bce8017061c6504003805a2fcc0538ca100c604ac64e855300063264271800b125a430c69f8cfd09d9002e0538ca1005a2fcc0958c9d0aa6018c0a34003805a2fcc0958c9d0266029c650855300c60f5c19587f30fea1f4c6e086d9077a32541c8800b0006326c1f783b117e6106421b8c7d15e9000e0958c9d07ae00b45f9813300c6029c650855306561fcc3e983c1077a0e4436c8c950ff21f9c06a80030916121c2ed841920aa328a0a7c5b7187d04ae0168bf3014e32847d18181179d018e0168bf3014e153c0a78c9b0af6035426b8c9900960f547858b6d006e04ac0ff8fcb00c610643e681ce83ff00b4053814f0af6140c09d8ca1041a431452c834d03eb087463b41cf87263ed464a839120bd053e01680a7029e15dc24b811a829f15b47858fa302e600b6016808382d6327a016c1b1010600b40538c9d193632842a890c3028f0abc37c402d993e020c0b58e7f005a3be486140f788b63262069c161193d020e0d88139154e135c26c84cf1932012c01f8bcf01a60fd407488a31cfe00b40158025020203dc00e814f16da32541e98c77025a020c1c2834d028e38a460f82230a22327c61f892302da07bc57a824d1185051e3a987d30db1020e6488389193214bc5738b6901063de463b8ca3187e37ac19089a081a7029c26b8c9919360f5401f804b099e136409c8aa71b8a3c2c016810116da00dc0a38385069a035c0a78c950db21f3463b80d3025a018a0a7c3f11bb2248c288414799422f3c0cc8c90814f135405340d398ee084c10e8221043203d461f8c5b1946307c0a38c94814f029c069814f15e904d622f8c9a814f029c57a80d381a604260b68c9e814f029c26f8c98814f04245e78089006a31dc64e813501a6012c1eb81cf0b1214a439d87490eb21f1c7c880a7049a10647858b6d218638a483d8c9f183e0be42b38ef3198a11ac2a28ca30b1e30fc2db85e8839f3c2c07a90c2821300fc06940f598ee086407a40d397e6063426a84df09c2327464c804b07ae3c2c5b6803718ee073c57a80d30dfa316c64f81f50212430a07ac0f5183d07d65538419218610cc21f842f19360d1459982970629034e64e83d700962fcc099854f1bde327c06981f50866430a069cdef08be034a0facc7716da00dc5d380eb1946436c110873b0f8e430c8578a7d0b1e1a142f641cf9e1613545f984e1039e37bc22f8c9f1666059c0be8bce839f327c8618441021334ec2a086f881a72ccc5f98c77069a05f41bf8821179e034c61f828509aa3274599821d17e6) (q (ReplayFast.packedGroup 6 0x43b450d8063035a22ea031c00d028e018c0c281ad048243b460e8b8514fe219c1b24185820a051c0d88174829b05642c34147828e018c12090ed183a061c0c28575020a35640a6418784e209047928d1d06ca36dc1159082830b018c1208c1d129609c45dd836502ba05841a98cc52029051e03181470e1905463738d24828f09c411583f7048243b460e838f03563fd2082c38f00c63f7c0ae8d1c812f26d44ed833d146d018e12080630d8a33dc70c836521da30743188a1b071e3dbc0d8886707d211e2031c24121da252c1388a1b012e0c74131860d00c6061c785810519c22ee40c98bde820b25b40c34097828e09c2031c24121da286c4a582710e2a174404b82630b8e0c740de80051a3a1b04082839d00c5025e12090ed129609c404b8151028f34740ed86c102aa0c2a04bc147048243b4138894b183a061c17c831d071e00340ae837b1e4a025c0f6808102d606c40d78ff5030a22b44de4187848243b44a5827114360d4c18e82630c1a0e3c30581871cfe000c5dc834d191a314c45c8b7e830f182c138894b143609048768353063a098c1c781a1028e30740a881b11cfe000c0d7800d069a0dec04b8185137a1a2c705801b10ca05843998e270ac21b3c7ac41859aa2165c4248a4e828f286c1be814682a310246d3414f807e3c2c0bc414d829205e4785906100ee38b4655414982b214da0a3c83d1ce1050e5da8c010d6206140fd8cae80db04fc03683f905ae16e416c83eb0d0104f674e836e8273035c0678af8826715b42b8811a825726bc3754129892242ba08fc675108d044e1c780139a96004a088c0ef0da9012e0258049188d04261b8800c80e302dc0384101880e346a069c46d01a503d6363824281e300bc29040e787ae0d3a006c00d0711036e0648baa81ab171420540d381ba1192021c06b008503462a48b2e816b05441c1406382aa00c202bc3c309d5004e004838b05b20b5c2fe870d002a17d416691050d321a7434a8bbb0dd2370c16a87cf148e18dc009811f108e018c322847480270b5c16c85fd0bea0b343869105002a2eec3748dc305aa1f3c5238637002620ec4b2805706ba018e01081c700d5015e16c82d70bfa1c3400a84e7002620bc4b286990c6e1a5416688470d3a2eec1b286450231004e16b82d90bfa1c3431b82cd002a1ba46e1800909be050c4788461096a0e0c01082490496044c018400d87160026031800901121ae40d48057001a0e14221801280c70024044800d0e220e140b58161062e2e243628722802732bc54b8bb51552339a004c0b5001a018c004838501063ddc76d900f02ba057c0b080128107020c1b68369126d02d60d4800d00c600241c282c305aa354405a80d1001a0e1473886c51c4903466d48d2101a60da44b0837718f6034462181211e16084c0768f2316dd034e6d482b110e6282c33680d3139e04a436982e91399034e6d48a0b0bb2357205ac00905aa35441c2800d1b520b0c69081a900c606c417c800500ae02240688129016a0ddc505877f139d02d64b8877f12dd004e00d8afd184e096c495400d80260e1400680e7016a0b0c67a85230a3102d600980d500c6002405a80d281ab015c09e835281a700244d140b586da24f2009c00d00c600241c280b501a60b0c00989d081a70be403188410a1e034663d8ba91886049c10983430f5e1d544938b6f02d632ba05ac063001224fa041c7971335015e00283851eee3b047338d3d05de244c0378db90ebe2112006c08900ae018c006891880af020c01f813900c60034004838505620b0c16a823f0112093402b89451a220da4439866d0c96412c431880b1cf21a444fa847b0cca02dc73a90b113f60ebc05a8a08810706c4031800d0012020a02bcc7b195e2f4c0b5816d16de2bdc078830321be1d643a580568107272c0448369133d01c633280691156396a00dcb7b06063222006c385003500260048f0b02ba039c1c2800d17120a6c7cf8a90801b3744609400981b60e1407a800d06a63ddc00d806318f630b45d48c1303862a3c14d80df06c62cd4610815f15ee40940628008803700fc069400d81a200340d482cf058e03d406d80e7070a018c63d812d0606006c038845501122ea4041892706321d6c2f987b5196208841a3407198f62abc30286d300e2170c1f883eb010619fc2d7401b81ea0e14031800d058e0b0c06889f30256006a068c00d03520b3c16380f501b6039c1c280d101aa0fc41f585b918f632a46528ca7025a0cfc0258caf02c205b45e98adf15ed034607a81b1070a14bc2a28cac80372d544f980d108a9003607a838518f6000c00680f501b60e14080801b060626a46d48d211d2e282a080c0db0606003407a81b1070a040408481111e822a3c610802b036639fc5d489270eb21de4486858482230c0c62181f70ee504266d48d21188607dc4db90bb10be2672080c0f5070a006a006c0f501b60e140808003001a006e420808901050036439838500360dac18181091842086453087af0eaa1dd40068f9882133d046218327065230443dc803f1a02258a080c0f5070a31ea07ac0e7070a03d40848111000604cc01f8e7f004a0404061836118722f2c597834b051621ca099c38501ea04240888132826b25ac1b6892882531b9409488de826732cc5cf4111951e34847bb8da90a1d042600180f50212) (ReplayFast.packedGroup 6 0x2b9215ecdc10f3a02941b7830115c10746180821903a108de59182bd15c1049616180df9a960e0a05ec0bd15de00245f7808f165e05f45e580bd15de059c64440bd953a00245f780bd01be049426a8a551912117c597817d1796114c22e823706ba2a0c5e884390c8d08de0048a55024a2fbc6448a9d08be2cbc0be8bcb0a3a117406f86ab0d3610e4541412597de322c34b818b05ad02f600480bd01bf2e7c5f7823702f607ec5e540bd800600245f780cd024a069c3b58dc105c6096c60b8229049a1da43a8876f006a352c78581f1017a0d4c06f900f1ca630e40138635165e0ba40c58c8a85d32a7426f84db09c2320436885d70b42323205ec383170e09f405e8b2e824b30ec785812485c73e440528bcb010e0b5e0fd8b2e839708a40e542c59b762d3a00bc0170d060b6a049c6450c7618cc21b809284cb099458e42bfa046030a15dc00318fe32345778593182d0ae66788986856f10c482342af97de2ffc1568c048423084451a429b869a2d242e4829115990a5e5728acd15a622e457741cf8182073a087c10f022600245f3891102ba0d4a149c76109ca18a2145c005002634541c781411fa620ca143c1a9035a014a142c5b1039d03f614c80fd1e4a0e0a141cbb519ba064c5ed427b955628aa07ac4b700d203d213bc171087605ca132cb3f0aae2cf2131c7831c15094e1e4861283db18e468340ff81fe0ac46ba81ed00ca28aa0f6c065056243444d281ec84a306c42608609035628920f6c4ed0b7e39dc51b40ff81fe352c4af40ff9a9603fc15b899881ff352c1268685069a01f4004800d07061c5407f80d903f60374061824b06ca1af436282ef00b605c207fc685049a0d34001800900fa03fc5318af303d903fe6a580ff001a000c1c1815502b2059435b81ed86da115207fc00d03da352c1c18003069a0934342807d01fe28ec1b6845505de242c52c86b084930dac0014245874e111421081c9100107b6004834c81cf2c7c0f680e71999090e713836502ee092c05c42358ba6269c6ad8e0a8467352c4fa421b80263eca10bccc3001228dc2e881b1042e0be44ed86df0a8a3d8432c83bb1aea252210bc097023632220e6c9b913b5046e10d80030236085c4a4836b06da07344fd89b5146a1c544888d7b0c6618ec4c082b7069a01f46f486b91ba5085e08d821b042e34746bd80b11e4a389c4c18a130d8a0e3c32b871710c6202c4c082b105aa28d43368d5d1cf2174451686091ef6361c36b4217800627ec1b489b50a5628d41c782b1058626043368d5d0ba2167c51885d30bbe28cc51b86e7102d046e001821b02ce046c1198a35039a25246af8d6710620b544fd86ff03920da42e889b512b2079c51841cd86d60db44fd81131369046e0b280030436143451b8cc3039a085c4a48a350236141c281836d09e214c44da89e50e4a35b451941cd82ce357c0e6811b0a0e140c11f80628467000c825885b1a1a05940a285370466090c4a4836b0469090e4ed8ea31302207c11ac35313f5086e0b6816102d606c40d6800900060d3410d8a350a6e08d44a4836b056e27ec6bd8980846b000c1198d571d4635d433290431436190c4ba8981108e0e0c1434233936a0da41b689fb0162252210dc009069a000c0d481ad02da086c51b8233046a28c432d860114ad08d64ac85d10baa3cc2119c1c904aa20c44a4421b800600240b681610b961bfc876894906d6083c4fd4217836212b2108c53b1481083e00485cb14fe37ca100c13f0b7107fe1428b4083ef0b940a341f5819e37320f6c3e307ca2cea0cbcbdb19ba065c5a040c5810e03143a380a4815311546a580a913510386070891c83d7352c49e40158cee005416486a080a33b44105404f82aa389a011c023009e154c02841e580662702078c6e701e1076e1c1800c83b319cc42d904a839b159c0e641cf896a00c20e6c5630235072e13588d6829f053c3eb41c780620c2c1cf40e987ee03a402941c1827e08fa0ddc7af068d06de1358229085a235c1348bd10d3610dc35940ff9e16048407f8172800f001c77d41af80221cba027c04f17d106ae73f838e833f255c019894883370bc40ec4195982e309437b8c2a828f352c4f44113833e044c0878dc70336043c0cf819517ce0bbc1b281131b8e1c5437c8a07028e103203cc08100f2376c029419f832a044c177810f17ce0d9435380050e2a0c5c09f901302ca13342bc419586a6045c1a982ef00de0b640898ec1021e00140ca83651c5a01b40b2857d03371bac37c41958ebe35920c7c2330cdd04a608b8052821f126c177812906ca063c0cd810e831f065424a4129832a0bbc0028241049204a4485875f03d601ba094c1950c6618ec0cf818f05de0654319863b0492067c125807900de1ae40948030833f0fdc350419b82ba0c5a094c05303ca04a425a4195822e0d4a0c7c49b00a5063600a86a6830f2b341828ae0830b28d40198a4a82eb18ac69641478cea10aa082c23d04ee18bc24e40e18e5230541838c74814f029c03182410c16057c73f83650d8a1c7a053c063020a050407082410c1606c40af8dc506ca3a64053410580c60904082815f06c904160d886bd00c60bbc362815f1af603644198707016209ec583822b1509018e1208c1d028e0534031838f0ade14da031c105028e05d412082711296051c0a08105063a)))) (q (q (ReplayFast.packedGroup 6 0x301202cc0090026352c05e80170042017402f800115b601640b1808f1a7e298a02cc0090026352c05e80170042017402f800115b6038c1e8806f05e2260c02c8c2f010a045c116805280b300240098d4b017a005c010805d00be000456d80e300aa0f440018be1060200e409b8053045a301415783d909ae2fea000cbe10432000c180825b00021ebc1a386f100b20d2404e40218012004c010806f06260bc44c1808b1e1630ba045c0090026008403782f113062f8c02486cf0626045405e8be10432000c1808039002e07ac08b825b15b6038c042822d086a21bc045805317fa29e41fc8b1d17fe032c480408580260024001806f06262f84178898317c63cf405e82190602352c6028817010a0d0c7858dce810b1eb43d7877d0eea06d44f74021817a000c004801317c20c0400b8d4b126a0084001800900262f8412d8adb017a0c0453d80171a96023c58e80cb17fa24641bd812b038a30bc05d8960804300240098be10006096c56d80bd0432023c26e8c0102ce05bc5e08ddf169d004e00b80bd0006352c04d80390602086409e8085004205140fd809502b224d426e825d0026234413786f113a6025a009c017010a004c04acd4b0129004e04d800304ba096c01080af017a0c04042813d043204c400b8d4b06f6056400986f11346039c36f8a8f012e06cc07e81a70ed61dd401981d281fb13f429d87171ec221941f18ddc8027352c05a81fb017a04c4001800908aa0d1c00987af00fa1d5409082c500ce249c0b38bb481cf09e405e800301360c04042802102b2352c1bd801706e20ac43788135012e039c4e280fd020e07cc0f241078006352c09a82b11316271a07ec5d10bce178c4e389c110fa1ad408340e78bba063a010cd4b01fa0082057c09b00123c2c057802102ca050a057cf0b017a000c1808d4b00120a6454780fd070606cc0fd81630692019c12d836f1b0a0742042c06f05de352c8708383062604f404d80bd0006002414f8085059e3c2c0b183d109ba086401c81310e72000403340959232000a010c003002e352c010837b1232021614f8009010a0c4a010cd4b07061b2c0918009004205c4042cf0b14c5008601080bd0006026c18081231a960e0c7928715043204c400b8009208e159404a8b1514c63c2c095817316922f5c29a8441010a2f5407686791f150256091800914c6352c1c180bd0006026c1808021002e411c792856502461c540048f0b025605cc29a808505ee0d9404a81811375025626b84d51ff5021600481211b8a01f400981191285008605e809b1a960e0c1a4813d00120214073809501c6008204ac009017a026c09e8d4b07060d2404280e704960d9436286bd004a048c5318715017a000c04d8301002e002409581211b8a236c5ec8dc70a8a1152010c0bd0136002409e8d4b07060d2404280e7015e025412583650d7a009409184dd0e2a005c531812b0242371403f807d0042041c8088a6d11a206060be826481cf000c0b882d71e16096c07341239a960e0c1a4813d017a000c04d800901ba023c061808505ae096c56a817102f63c2c091413d819a04f40fd808f04be2b5422f818115fd0716216822503862f4446b413d801230cc00b83cd018e29746a580910256298c0b3814282570dec2168f0b02260d745418bd100f9044e004827702e609a40998a3b1e2d02462168a5d07062594150829519f22a7c012809114c62c547858121030205cc21c8b4281cf2b4c0bd8ad480031dd46e0830104b60004052409b817a000c00480e71816012408982cd053e026c591818302562e5403f813702762d5c61280370606062c1568c291856138426f8d05024b21a442c411381ce302c05e8c55002e352c1c1813d05b2071459181d50012044c00980bd002e000c7858b57060611540928fa3184a0a4c2a24125824a2c8a0e2c68500922a240fd808f1ade030c5e28ae1184600940bd8035172a3bd46e28c24827b01f40958b2301ba07ec0618bc5004a05ec0908b948257060c5ca8a83024b05f45e240e7802e0a64547802b01ce3c940fd8b23024a01f409081d4824b0a6454780e71e4a07ec59181c5044a08240098a890306062c5ca8c2909b6138426f86d111821a3a073c29901bd026e06382bd011e2c8a00bc0bd0006352c004824d05a20b0c16a81250692090400b84dd00b2026c09880c701ce04ac54780fd00560b8c5ab8303027a2a8407787c50f3a20a45ca874b0ed637140908237034e309403f81670a9e155c3c8412b800604ac1818b5705c73c2c0eac183172904ae6058c55018e04c41208349049a000c1b788290f861f143ce87b10e961dac1a1823702fa069c1938bc50a9e2e545418fa302ce04aa073c00300720c0410c836f0f861ec43bb873d068e07440ea8ee307a21bc42f181b30b1e185c4c18c528137000c591830106de1f0c3bb81d11dc606cc4c18b2680b3000c5f0830106de1f0c3bb81d11dc606cc4c18be2802f0494120834905aa0b4c16182d1049a02f40018d4b001207ec061808f06ca03f400b8025010a026c62a879301ce016415e830106de05c43e18f0b0f621ddc1a18ee3185e033457242bd97c2033457040e798aa0af416b8be1178a2b846058035009204c436286bd02f606045ca8c290e72117c6e281210e12137c83280e685af0c041b787c30f8a1ddc3a58ee3014a) (q (ReplayFast.packedGroup 6 0x7c458183530606403c00b802b1b8a2cfa010cc3300420f3200fc02b201d005e01b84dd055a2d142d18f7c802702f40048b1d0262137400380010452000c12682c305a609ac6198ac71e822c9c109801316722a6c59f8f0b16060c0c5358eff09f206ea009c0bd00020b0c7a08b27042609ac563800918660b541268b1d0262000c0078b0306063bfc3d784dd14d60d1c1ec83d30de22d143bd8b36801f3c2c003c001045202f40018009002e093416182d304d609b400f869f001e060c00980d3000e30cc0338b131e82088401a80471b9e338c0688111058a00e459c8045167e0f9447f4045827e0faa01cc035177e1e143a48272802729740fd8c84800f007c00781830012005c16982c30d3e0004136826b049a02f46e7800301a630cc0338f4119c603441098111058a01140248b3f1672084c01a804707ae104439e8006801f002400b82d305861a7c00f800104da09ac12680bd1b9e08a40018a7b00262b6c069803518662c7404380a50e921f2c3ab8763124e2d3c01c8c05008a2ffc08e800f00922fec1eb8589077e084c2d9820517c50126233894c808b0fe40e04039808e088454c8dd517fa08045ff401f80122e44000801704d62b4c066803514de099c13682d505a60b0c12680bd1b9e000c6a5869f01a613745868087014a1d243a68dc10f821dac0d3854f003e06f45cc82130e7a0f4411f838306922a845a3813f03fa117402e401f800602f40048001002e09b453782d305861a7c0698a6304d62b4c1268b91019a2c3404380a50e921d5c0228039003e00c420789fc808b03b407c8f99168d007e00480bd1b9e2e44000801704d62b4c066824d04da29bc16982c30d3e034c5868087014a37043b581a70e9a1f043a484dd006a000c6a5801f0e7a0f4411f838306922a845a3813f08ba07f201cc009017a373c5c88001002e09ac56980cd049a09b453782d305861a7c0698b0d010e02943a48a6309ba00d416a8027013e007c39e83d1047e119c22e8b19053a35b4092401f8442084c5dc829d1731005e0008229003e005c5378055017a005c0228b99042601240048b9100722b4c06680351b9e2c3402c87391b9237047e884190a9e298c511840d1769016600f8d4b070600245318a23002e2e4401c8ad3019a007c05e8dcf000208a41ae80831b821dac0d3805f1652016424182d900d9017e075805e81070024531835d002e2c3401c8ad3003e00047e8805f0012288c07582d9165211fc036c3411769017e5118a6f04520b6c02c8bb108a62f4202ac0dd05b6030c08f80271b7d0116000801f1e81005e00f80011e8202f400b82130012338c05e80170426007c1108c53000208a400480dd05b63cbc02a4017802e002405e800100be34dc022832702f6338c0fd8bc6808b002405e8dcf0002017c6a382f906861ed4422802716aa005c023801f007208a40c1808305b6030c03680451866019c59f869b006a11645944083801203740798a6280bf005c00f8009017a0004114800300be01f451d8a59010604440c18a6301e60b12041c3271e82338a02fc01f001202f400082d90cb601141938f4100ab2a4c08f8ce2808b005c023801f0072002405e8dcf000604440228c3300aa0a3c0c18067058a00d40368fa7167e09941f28ff716250156001836d03d5011616c81fb02f629dc08f4017803e00e400480bd1b9e00041148a7b0026011406e82db002e015432d811e80ab03740048d471a6e211417c8be3004e06cc5ba8342802f084c00b8d3717c501160048001017a01141098f4117c501160048adb006a30cc0228bfd163a021c0238001017a000c0888b4f00aa301402f83d507b62fec5fc83971e05017e01a87391f4e370417c841d14a62fe202ac00917fa2b6c58e8087186600d400080bd0ba20f8c54c873f1f4e1d2471082f91fa21074036900f08322fe451d8db0808b011c0008229017a000c00480eb1fee0b6c602822102222d3c0368bff1c420f9439f401f8072002405e8dcf0002000c13e82cb059a0dec150829505320a7c02a8045003e004c56d8be3163a020c10982f906862a1c3d6401f9b9e060c0688b270106084c17c8343003e1eb2022cc3309ba373c5c88b0d15a629bc5cc80350426288c022805d0a9e15a40d38bb30eda1dbc2c48f9d175e2eb422883970b4901761e88a6f08ae12ac5d7842907a62eb202ac00900720a7c14c82cb04fa02f46e78001045201545868ad317322ec4109804500b30f441f083e307b6014c5d98b13175a04fc2d1860280ab002401c829f1866137414c837b059a0b2c13e80bd1b9e0004114800300aa004c56d8be3163a020c01a8b0504260be44938fa7169e0f44094405589ba060c56380d1164e2cf401a8d510106084c17c8fa709060a3a01cc08f0072059c00481428073002453140219fee06da00bc221042630145f185ef0409004e5528c2e800302f40018d4b0012005c0098a7b17c20c0410c802100ba017c0008adb00b22d3c01c8085172203bc7918c2f044a0a6454781c30412071446b80270ce22ff415b83db17f100e600480131a9602f400b802100ba017c0008adb00aa000c5f08301007229ec5ff82af07c20f741eb8bfd17f22fec04983971e3a1142042c0bd0012004c02c8d4b002e008402e805f00022b6c07183d114f604ec7d182cf00a6044c1168bfd07c6) (ReplayFast.packedGroup 6 0x2194408873304a20d340d580a70a72145435790cb00ca368c6a980390cda24e413f85bd173228fc0bd8d90814f029c512413180ca434451b827b028a33d46bd800101fe0d32077c065016204c47a880ef136104c603280b106920934001836f0f8a1d2c0848135026604c209ac45500ca05642c3853920961be4432887b0e6615142ac41338c96412c431885b0fbe20444da89b110f626ec1ff800108462764173834c826302c467a8149195d03be03280b11c16216c40889b503ca31146bb8663028a14e47138a8d0d7a03ba095c71710c21fb4265412984aa096435f8257033a2b3a092cec504e243dc0ba41238b92013208fc22b076504766a581da8233287c1a64007800e3af208ac4b3220e3d5a022c6850089001e1458006821f043c00341138d0a166a088c20f000d005600a8006820f295c00340fd831a001a07cc85d000d03ce412800680f71a1403d40ef8d0a2872076c4e9000d03ae366800681cf32d400340e38436001a06ec23b000d0356481800681a7348c00340d19a26001a066c2c9000d032e68a8006818f409c00340c38d0a3fd205ec685170902ee3428a7c815f1a1443b40a98d0a1712052c5cb000d027e34288f8813b1a14817409b942e001a04cc9d7000d024e37f80068123169c003408fa092001a045d029000d021e3428f7e810b22c4003408386be001a03fc5f9000d01f62fb800680f319dc00340778cea001a036c65f000d019e32e800680bf196c003405d894a001a02cc6850c19015624f8006809f1a94003404d8d4e001a024c9491556251a023c3c909d501160328045000e011c2a789990c96227444c904b10c6218440587fd009210644a789950cd6279440985d9207e41d427c84fb042629143464049800e01140328999008e3d444c0904b10c21ea4431880b095e22644bf8aab028a064c0cc8973066e0c7c792882c808f26644c3853b1302188c3bf8994808b019402290d113010116032853b130e1ffc4678033131d00e64cc8987132a25fc325866b0bb2098a01bc67b0099007e2578e9e800f352c003801f0296433c51a401f806e001c6a589ed0c4a257400f8e691c16292c2aa8a28803f352c003801f0c4a257401b886310b619044088d0d1d52207c51a89970966186475182c3149628a48468414806f352c00389c7069232f46a5800719f6265c0128a3505c236744ae8ea31452433c3a040079aa2007c2a78d4b007200dc0038a0c807316ec10840079a96150c003801f146a1aa40d08020806f352c00f854f0bca00dc1088a35007206146a58044802f1ba4369800d0e1233540008016808b271c2578e77145202c44ae8cff10c23a7c7268a4e8073352c00f854f042228d4365803912ba19642d5857280730bbc0278498806f001c2f2403580f203a42d4402b82ba0082012c14b06720da4170861d0c360d543df9038803f004c00f402180220e3a00fcd4b1481005e28485cc802726940008a0080230004006400f86a60e0a003c54b02b20d042c34001800e00046a5800f03f618d40138099170e3c2c38a835306ca403c136848f05462a32007c001000e2a9405e80031a96002426e80130022007c0078383002e170c7d182671dbd003e0048003017a001c0008aa509ba004c00f80111a96003c785838306a600847928a9502e1008600180bd0012001c7858b4f060600dc26e80010042137c01c803518660aba010c007150601dc6a5838300022a946b6802104d6072c4498c088043000c05e8009000e3c2c5a7830306a600dc26e8001045230cc01082af1a8e14ac06a400f8012000c05e800700022a9426e8013003e004409880c702fa062c007803702160c0c0158025055a084c6fb86d718a600e60038001154a352c004838315062d9426d84df06a60d7403f84e10da2193c2d08d470a56113c33d8d388057042c00080070452352c5ec8cd907062a0c26f835300ee00d4015814e806b352c1c18155039618b4560402b9a960e0c304840d016218b416d400f800e00ac0078f0b16f100ae05e800700022a941098f0b16b9003e009818b02fa031c05e81310012000c0038001154a137400f8011001e2d245be80df1506137c5b983d7005635140d3402b86ba08545bd845317a2117403e84391365007e53d8a930262031c0be818b042629dc55c84d5156600945338165156d004600984dd0002001c55280bd000600241618f0b002e2d340088a7b1526299c55980c70426009200bc13b1b8a2bcc00f4011800208a416180071e1607c42c782cd04fa004c55280bd0012005c5a78b5d16f205f40c5821316922df454184df09c201fc5b98d0507ae21a430a8b7f0b6e1bdc00888270bd1005e00480071e1602f45a68013059a0b0c1508295002e000411481f106f609f426e8aa5006e00ac5ff8c4d02fa062c1098bd919b22a0c26f84e100fe331c68288690c2a336c1ec81ae8057000c18180371e162d3426e82ad004200941098df70dae314c270859d0b421492012c303004a13e427984a2804b00dc1d68dc8804300dc15785a3137d005e78580c7019630cc5fe8a9f087a00943148121026626ba009c001000e08a405e80031a96002458e8a5d002600841bd8f0b03e22c0c181802b167e005c6198091079900ae09d85c315e61b4c0544021817a00040038009163a004c52e82290006352c0108f0b0706))) (q (q (ReplayFast.packedGroup 6 0x120432583750c4a35241a886210c4e39e41318423043e0baa01fc2c3024900d600980590466352c0d18233006a251c31289d4806b08cc02f806d0c96019401a803f1362433c724403f8586001430c83310d7228842b584b30dd210540e4895912ee17442e983a10e0a289c6bf803f038d01b650c89911425019650c805f046625fc825885b1a1a0764509823913aa433c0f0405f846624cc4ea80490c4a251a02dc64b13a5016600d802080af14dc6c781450981014603b80e28093004403b80c701ba029406a403f89a2105a01dc03b0bf6089c6928a6500dd00ee38581511a5100d651c823280570dec006401b801a000400d8017005600ec0af803506f63dbc001834d007e04a4365815d00ca24d40b080e08077005c015803500ca003400d8587036200ec024816d06f6025a024c001069a05dc4278bdd0072254200dc1b10036057401dc16b1e1600d4141401b806a0534006837b00ca003c01a80170056000400d81611e4a36b40b68bdd011e046401cc53b0235006e0068001069a0dec032800f1e8200d400b802b0006026401f815f052e096400d8934806b005c015800d00020dec0328715006a0d7401f8f6f02be05840ae800f0072039c02f808d1e823d2455f834d00060a5c12c80c5168100e6006837b00ca00d40ae800f036205640d481ad02c2005c015815f1ede00fc1ae814500021c54001834d007200ec42780510102012422e84530186191c330807b12ae01642ef8cb712690126028834d109e3a64024807f202a101c2258cf3022501461a6884f00a60f0c02b84b11e0a012201dc34d1e822ab46b686dd00a200ec029805781d20fd403a403b88ba114c32384570392020411580c308321984080803b15fa033c12c80ab12ae1d242ef8f3b0f2a16246654051869a01441158c4b1602306409184bf11722cba028c053078612c47828c03009100d6006800106f601447a08aad035206b40d88f25002e00ac032803500ae01b4047805b03d20204061807e811f043c083805f03dd01b600181b1000205ac0b6800f03d207bc040806d00be041a036c34d0186215c580829b1ac6316202bc00d06f6005c0158051035a06a40d8803500020d3479280830072016c0f480810a221be402b807480b700340d682ef01120d4c036816b09dd00d67928dad0c3e0bbc01a891080a3005c00686cb035206c41bd8f2500a238f4000806520261be402d809102d605b41a68bed0006321c04784f508a9023e047829117960c045e240918d960236015834d000632246138255060224d202dc017001a06c437c81a900a2404c1bd8f251c7a00ac000806500060d3401c80571ada313c61382551739015e0b5816d09ea321a028c00d1e4a00041bd805700a208ba02bc09d035206b402d8053011a0d9436782f71cfe015a046c017001a06a40d6805307a200041bd8f2504062afc04e81b10df2016c01587150c6618ec125835901260a240488ded06161a3c1f383ef161e0d341d784eb10ae31cc01c80b91e16023427f8ac91602213c0fa409d802e003436581b10df206b402d8f25005600041bd86b50d8a1384377836500da082c3198093045e0274001834d164200e40ca8255060207ac4ab892104c224c202dc00d1e4a00041bd84d109aa134c02d822f2192082a02dc141001a1b2c7928017005600041bd87150b9a080c06583f107ea000c60c834d189602441b286bd0b5e016c2e488b91642036415d40918c660d6414485ad0d1d005e00680911e4a005c53f836504821b0c3868ee10e2a1ba449181ef000214241bd85cd045e3b4429e409982ee025e06c8196802f024468080910ae6003403281b101223c9400080990a6e05b400b8d750752025a04cc00d0dd202441bd871501320504081870300b605dc06c809109dd0266048800d06f62eec1b281110e2a18cc31d8ded0dd22eec27389231e4a38f46b680af01323c2c277409982ee090c04c843720290266322863321fe16a2048c1b1001a0dec032815d001e024405a81550062057c0d48f6f007e0d741ad80010e2a03c410580990e1a1b0c2848fd30b9a248c25a83c90e4e08bc662810108e607ba04cc091001a0dec03280b502aa00c401f835b0e2a1ba41858701008d02460ae8091001a0dec032800f000205640af8271002e025e484819e812300341bd81b31ede00fc3788001037a05840af834d0122025c5768b2d186a12fc63a409195a202445d04097843a049c04b8b5b07fa30f204bc1ff03f1024658584bf172d011e1858046811f061c577407f9662013203ec07f00fa014a036c37b057d00e61bd80fe805700e468e907f02aa00ac35b403980ca023c01c80971c16218c42d86411022029c120809903920044036860b0e2a1be406880eb0122051475c89d913c5029e120803901a5025e01c80f8811f02c401c89b1145601b404c89d50dbe0b7c19e80970f4e21447f985d10bfe27544bf8f4106f2023c29f8334812f02c4120809900da182c38a87311cd228840ee80908073434405880ef00ca04c401c8a13012e382c03289db10c21ff47f990750ba23cc201cc039028a02c4077806502622aac82588610ffa275419e8ff320ea124a01cc0b10262029c01c8aaa814f03bc0328d7b1e4a02c4098897f13aa0cf481690cb144d00e667a80011af6389c792864b0c16382c1ff886310b6) (ReplayFast.packedGroup 6 0x624224846d0dd203d41d58dae801f000c03a86b9000a003c1898e8f20861b2436286cf006e007400f85090a160a1c308401f800635f425483c3023d00760018dc5024202a46be400d805a01a2004c00300020cc403a86b9000a00d4004801900020cc486580010026005c61b904b001a218c158880b00ad00660018001066201d435c80051d460b0c01a8009001b004c00b84810006000403a904b10c6216c3ef8811048a2774027400989660bb42a38073082e010a000c013002e093432580030dd20004006904b10c61f7c4058009096643cc01a8481119643d431185471a02340c20b814502a6059408a816707860f247db8031003209f4161801d007e0414138811f017e116c1b881d7158a39242fe87b3014e008c3d58a6d1701006601a80df071a364c15880568013003482588610002192c01c8ea30012009400c40098c96000c0558033003e393400440398026005c006904b10b6204400080350072011402089dd015501164398da1012d00e60098017006a0034825885b1022000413e89dd0156014c048401d80061ba436981e30cc63a8405180b312d217f472c400d800203440098017018e023c06a800d013214ec25e814b016a3a8c01a80d303da36841ff8e890c42201441a866300390036879808f018e004c325803501a6003405a82c3047a1c5c43187df048a21e400e400d8e2e09d442d4001816200d4015904b10c6216c43287df10221ccc8688001008a35dc04b40018026005c01a8481001a000400d802b00061ba4325866d04c61744768805d0ab213c438286d300720914027405d8026005c240800d0002182c00185390a76018c04980a3015a08d4210804f07421b4c1424057800639e4349866d0cd617445fa80c280a70da402f404b9e162a2a01cc51300ad0066048809700320262001c0130005002602e801d21ba0182001c00300a600e400b8021001205b40b0816b069a01fc22f84690272016413e8071090600341528aad0096027c7038aef1bbe2b3204fcad517962d2409682c080b3016408e407f80b2047401c805300060164010816d02c201fc01e816b0352151c04f86c50d9e15341798537096a0f241d585c0813f0c5c03fc03f0199014e0018021013e005c0d481ad00120d340298cd100fe120c242901319ae02ec18d844702d2405205dc22b044e309c62781b91911014e004834d035a06a404f8039091a115c22f8f9700a6332426e8b4119ae083406483d701762f6c2778f0b16f6377c64440bb80120d340af815d15fa2dec09780da813f027c00b8035090200e466880e5010e043422f80bd1972335c05d86b11506339205dc16909862dea04fc017006a120432680390a7200840d081ad00120d346688ab515fa157c22b845f013e02ec067880f19922d0466f8cb9043e1a2420d86d910321f64140824f0f3100e601c8cdd019600e407380170a6e03ac07480ef086632ec0b58f0b144903be503800902d62f72075c03901ce03a4077846301d503be4298a2481d706a40049013197d03a60b08020819700e400b8533006a1204669810d1a0205947cb8cbb1f6e38e201cc0170042032c0b08d010071032e01090f5002e14ec06540e78042005c073853b02da057c07d80cb8196038476880930bb2337a073c02102da3372038c00902da05840b5834d15f22f5c5bb80031ac6320a034c665016e410c0bc81a9035a002402984770c6222aa016c3310d7201c403a8665016e01a4226839b000a045c016823f061e355c32186e90da1007e6a5801e8073352c01c400f9a96003a071cd4b039903866a5821681b3352c0cf40d59a9603da019cd4b0065034e6a5887a81a3352c4fc40cd9a962462065cd4b0b7d031e6a589a2818b352c4f540c39a96265205ccd4b141d02d66a5896a815f352c4e840ab9a9627ea053cd4b11c102766a588dc8133352c4da40979a962602049cd4b146502466a589da811f352c4d4408d9a96252203dcd4b12b501866a58a0880bb352c4c7404f9a9628c200ecd4b138100560338079019a005402e804e802f352c00b80591405005e6a5801d145a352c1a4808f00c20dcc257801705ca00cc6ce895106623a6c37090cb147d01866a5808f0c4a254475183110069007600b807b003a1eec32090f3006a3b640e48011123609c200ec08f00f61be42598061002e163c00e85331cde407c73a80b7028a23c41f7814f03c220bc11f82311aad00766a58061069228bc37c84b3002e163c01a80731a961be437480610e26340468184b5028a00743a089ba80f7352c6a68061a1a20182039d0a9076e0ee4478903b095101866a58a02802f1be403d808d002e01cc331805121a2352c4dd89e11406352c32580190ece261a00bcd4b137601cc028864b00c2352c516803507fe278425785370d7628fc2c086e11d3e22944018a030a3600ac0a28017098101866a589bb01623a8c5018061057101ce6a58051011e26ec4a8836d01220424015898719fe218c3c58d4300e620ac0e48e4b147d02466a589bb12a2014450180911e86369440440919a9628ba047cd4b13c101ee03d808d9a9628f2040c1df16d501ee03a8011000e0d346a58a1f0056353a03ac1e70b3e078c1898605022e014c11f84a680db34d4705406599de05fa00ec51f02ae007200fc9d1003e282a02fce0b10b63434431880b0fbe)) (q (ReplayFast.packedGroup 5 0x14010801b035a06a40d08011010600d400b8077000621cc000834d05660ad405c80a7013a382c036886110ca11ec23e87fd0e660134076855d0ba201f403084ff14161e3c2c18a5b1f4d00160008011069a008400d81ad0352068404180350cae005c03b800304fa0924002800700da11ec06b847d009a03b42e8807d1416029c37080b9013a01847b0895909fe38fa003c53b21ea02aa002c2490042006c0574003800a000c010800102c2044408e4003800200140088021035206b40528161000603f4676870c800b0004003800100120014008801701361c34361852700a203cc01083710036012466e853b01b203446ce80aa8013000429c8011002e0024026870d08f613c4079850b0042068400d80df000600d42ad8d79101900260008007814a0082002c0010026001a001c00100f2019c00a80550109000602c802b00020254002800300120b2c16385fd1afa1744158802b00023574334866b001600342f889890e690036505807b0c4a0312005c2cb058e003c00280030bfa35f401d8207022e17c44f94009801a002c152904b10ca1ccc004801f001a003c00582a50026005c1b880010052006400e80e30119007e006800f00160a9400980170056412c4328733001200a400c80ab003b11c468040198a7639dc02d8035028a0282004c0030dd21ae4007806b0026005c002802b00120c2c25a83c9200e343c23d80870a72151c2af855902b60684278817100960a32007c02f004e0022006c0030056002c1b8904b10c21fb435c80050c961ba4006806f1d1e0bb41cc81c90216007400c80ab0d0612bc15584c7001e13c40408d7d12ce018200cc0030dd200ac0058371001a01bc747801d0216072435c8399000a00043258683055602fc007819b010217f46be85d112b207dc00c400f8182073c01883a1001e011a00ec643048e06fc1858ac2801b004c00b904b10b6343440888610d72000416e82f1001a0bd40f58ea9011a3404238854704a5003616e80af1ada282c75d84af0156340468182f108e21ae428e8252801700040158387001a022400582a9054e06b40d4801c801705ac0ae800b015e07ac1b58bcd191e06445d0401d8006001474786cf003a35f4376886f095100760018e8f05e20b7418981c90d7200ac00085fd0c0e00644bb83a1039d00664ab81471d4a0182006c003070e06b40d48005001a0c4c11185fd007500360018387035206b4002864b021605a40ae800d0742325c6be800f89e204aa006c03d096a002635c854d006206f403740018006000419880750d7201ac00c8009016e1994006800f022e3c2c0b2816b1a3a037c308817f00ca) (ReplayFast.packedGroup 2 0x4c00080030022005c03b8083006a195c01081a1035206b40028007001201b423d804d01da17440d28956801300040d0808b08f6157c4118716800f000403b853b000e037487a80e0800f43d404640058042006c00b80050492001a002c2490002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25284 : (runProg 6 (evenMask 217) (s25284,get4 s25284 0) p25284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h62 h63 h64 h78 h91 h92 h94 h96 h103 h106 h107 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s25284 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z956,Z5568,Z956,Z956⟩,⟨(R u53 Z1881 53),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u53 Z1881 53),(R u53 Z1881 53)⟩,Z2704⟩,⟨⟨(R u68 Z173 68),Z4174,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1132,(R Z6362 u94 94),Z1132,Z1132⟩,⟨Z2044,(R (R (R Z7717 u64 64) u92 92) u128 128),Z2044,Z2044⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z427 65),(R Z4690 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1299,(R (R Z6883 u64 64) u128 128),Z1299,Z1299⟩,(R Z2267 u43 43),Z3086⟩,⟨⟨(R u15 Z709 15),(R Z5291 u63 63),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1594,Z7173,Z1594,Z1594⟩,(R u57 (R u53 Z2518 53) 57),Z3501⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R Z5697 u63 63),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1946 u46 46),(R (R Z7538 u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u53 Z2729 53)⟩,⟨⟨Z225,(R Z4254 u91 91),Z225,Z225⟩,⟨Z1164,(R Z6542 u94 94),Z1164,Z1164⟩,⟨Z2070,(R (R (R Z7767 u64 64) u94 94) u128 128),Z2070,Z2070⟩,(R Z2907 u128 128)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5057,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1346,(R Z6949 u94 94),Z1346,Z1346⟩,Z2330,(R Z3258 u128 128)⟩,⟨⟨Z758,(R Z5322 u91 91),Z758,Z758⟩,⟨Z1712,(R (R Z7253 u46 46) u94 94),Z1712,Z1712⟩,Z2601,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5849 u63 63),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1968,(R Z7601 u46 46),Z1968,Z1968⟩,(R u117 Z2749 117)⟩,⟨⟨(R u103 Z323 103),(R Z4344 u91 91),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1208 u32 32),Z6719,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u42 Z2145 42),Z7821,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z590 68),(R Z5114 u63 63),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1404,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1404,Z1404⟩,(R u107 (R u103 Z2432 103) 107),Z3357⟩,⟨⟨(R u65 Z845 65),(R Z5407 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1790 u39 39) u43 43),(R (R Z7306 u64 64) u128 128),(R (R Z1790 u39 39) u43 43),(R (R Z1790 u39 39) u43 43)⟩,Z2639,Z3599⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3876,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1099,(R Z6126 u92 92),Z1099,Z1099⟩,⟨(R u103 Z2014 103),(R (R Z7672 u64 64) u128 128),(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u68 Z371 68),(R Z4419 u63 63),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R (R Z6805 u64 64) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2234 107),(R (R Z7852 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z682 78),(R Z5193 u91 91),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1496 u94 94),(R Z7119 u92 92),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R (R Z2480 u46 46) u64 64),Z3424⟩,⟨⟨Z901,(R (R Z5493 u63 63) u91 91),Z901,Z901⟩,⟨(R u4 Z1836 4),(R (R Z7410 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2679,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u91 91),(R Z5576 u63 63),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1903 117),(R Z7491 u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2709⟩,⟨⟨(R u1 Z180 1),(R Z4186 u63 63),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1141,(R (R Z6400 u64 64) u128 128),Z1141,Z1141⟩,⟨(R Z2053 u39 39),(R (R (R (R Z7729 u46 46) u64 64) u92 92) u128 128),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2866⟩,⟨⟨Z436,(R Z4705 u63 63),Z436,Z436⟩,⟨(R Z1310 u58 58),Z6908,(R Z1310 u58 58),(R Z1310 u58 58)⟩,(R u107 Z2276 107),(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u15 Z713 15),Z5298,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R Z7187 u64 64) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,(R u121 (R u117 Z2544 117) 121),Z3530⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z5704 u63 63),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1951,(R (R Z7565 u64 64) u128 128),Z1951,Z1951⟩,(R (R u53 Z2736 53) u61 61)⟩,⟨⟨(R Z253 u14 14),Z4294,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1177,(R Z6585 u46 46),Z1177,Z1177⟩,⟨Z2076,(R (R Z7786 u64 64) u128 128),Z2076,Z2076⟩,(R Z2911 u128 128)⟩,⟨⟨(R u4 Z555 4),(R Z5072 u63 63),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1350,(R Z6972 u94 94),Z1350,Z1350⟩,Z2344,Z3263⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5339 u63 63),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1735,(R (R Z7264 u64 64) u128 128),Z1735,Z1735⟩,Z2607,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3841,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5856 u63 63),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,(R Z7619 u46 46),Z1973,Z1973⟩,(R u53 Z2754 53)⟩,⟨⟨(R u4 Z340 4),(R Z4358 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1215,Z6734,Z1215,Z1215⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u15 Z614 15),(R Z5171 u63 63),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1447,(R (R Z7067 u64 64) u128 128),Z1447,Z1447⟩,(R u107 Z2439 107),Z3375⟩,⟨⟨Z864,(R Z5416 u63 63),Z864,Z864⟩,⟨(R u107 (R u103 Z1802 103) 107),(R (R Z7342 u64 64) u128 128),(R u107 (R u103 Z1802 103) 107),(R u107 (R u103 Z1802 103) 107)⟩,Z2661,Z3613⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,Z6170,Z1105,Z1105⟩,⟨(R u103 Z2021 103),Z7679,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2806⟩,⟨⟨(R u68 Z378 68),(R Z4511 u63 63),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1253 57),Z6826,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u107 Z2238 107),(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨(R u78 Z689 78),Z5204,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u62 Z1507 62),(R Z7128 u94 94),(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2485,Z3469⟩,⟨⟨Z911,(R (R Z5498 u63 63) u91 91),Z911,Z911⟩,⟨(R u68 Z1851 68),Z7431,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2690,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),Z5681,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z7512 u92 92) u94 94),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,Z2715⟩,⟨⟨(R u65 Z206 65),(R Z4194 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1155,(R (R Z6446 u64 64) u128 128),Z1155,Z1155⟩,⟨(R u103 Z2059 103),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R Z2883 u64 64)⟩,⟨⟨(R Z461 u14 14),(R Z4717 u63 63),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1334,Z6923,Z1334,Z1334⟩,(R Z2294 u106 106),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z717 15),Z5303,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1659,(R (R Z7201 u64 64) u128 128),Z1659,Z1659⟩,Z2572,Z3540⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5827 u63 63),Z1023,Z1023⟩,⟨Z1957,(R (R Z7577 u64 64) u128 128),Z1957,Z1957⟩,(R u117 Z2740 117)⟩,⟨⟨Z264,Z4303,Z264,Z264⟩,⟨Z1182,(R (R Z6672 u64 64) u128 128),Z1182,Z1182⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z7796 u64 64) u128 128),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z563 4),Z5083,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1361,(R (R Z6997 u46 46) u94 94),Z1361,Z1361⟩,(R u78 Z2378 78),Z3331⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5362 u63 63),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1760 u106 106),(R (R Z7282 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2611,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,(R Z5867 u63 63),Z1082,Z1082⟩,⟨(R u103 Z2004 103),(R (R Z7631 u64 64) u128 128),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u62 (R u53 Z2758 53) 62)⟩,⟨⟨(R u4 Z347 4),Z4375,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1219 96),(R Z6760 u46 46),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u107 Z2220 107),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z631 78),(R Z5177 u63 63),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1470 u61 61),(R Z7085 u94 94),(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2459,Z3382⟩,⟨⟨Z885,(R (R Z5430 u63 63) u91 91),Z885,Z885⟩,⟨Z1818,Z7367,Z1818,Z1818⟩,Z2666,Z3641⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4126,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1123 u94 94),Z6242,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2025 103),(R (R Z7687 u64 64) u128 128),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u1 Z392 1),Z4651,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z6840 u94 94),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2242,Z3052⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5219 u91 91),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1553,(R (R Z7151 u64 64) u128 128),Z1553,Z1553⟩,Z2495,Z3477⟩,⟨⟨Z916,Z5525,Z916,Z916⟩,⟨(R u68 Z1859 68),(R (R Z7449 u46 46) u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2694,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z5692 u63 63),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,(R Z7522 u94 94),Z1924,Z1924⟩,(R u53 Z2722 53)⟩,⟨⟨(R u65 Z213 65),(R Z4249 u63 63),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1160,(R (R Z6494 u92 92) u94 94),Z1160,Z1160⟩,⟨(R u103 Z2065 103),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z2898⟩,⟨⟨(R Z490 u106 106),(R Z4725 u63 63),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1338 u92 92),Z6940,(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R (R Z2319 u46 46) u61 61),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u15 Z721 15),(R Z5311 u63 63),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u65 Z1692 65),(R (R Z7226 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2585 u58 58),Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3828,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),Z5838,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1964,(R (R (R Z7587 u64 64) u92 92) u128 128),Z1964,Z1964⟩,(R u117 Z2744 117)⟩,⟨⟨Z277,(R Z4312 u63 63),Z277,Z277⟩,⟨Z1195,(R (R Z6708 u64 64) u128 128),Z1195,Z1195⟩,⟨(R u121 Z2126 121),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z577 68),(R Z5095 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1367,(R (R Z7021 u64 64) u128 128),Z1367,Z1367⟩,Z2401,Z3351⟩,⟨⟨(R u1 Z819 1),Z5399,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1764 u106 106),(R (R Z7292 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2632,Z3593⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1090,(R Z6062 u94 94),Z1090,Z1090⟩,⟨(R u103 Z2009 103),(R Z7649 u94 94),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u62 (R u53 Z2762 53) 62)⟩,⟨⟨(R u68 Z361 68),Z4400,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1228 96),Z6787,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u107 Z2225 107),(R (R Z7847 u64 64) u128 128),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R (R Z2998 u106 106) u126 126)⟩,⟨⟨(R u78 Z635 78),Z5183,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1484,(R Z7097 u94 94),Z1484,Z1484⟩,(R (R Z2475 u46 46) u64 64),Z3417⟩,⟨⟨Z892,(R Z5482 u91 91),Z892,Z892⟩,⟨(R u4 Z1828 4),(R (R Z7391 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2671,Z3649⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4164,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1127 u94 94),(R Z6310 u94 94),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2029 103),(R (R Z7701 u46 46) u92 92),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z418 65),Z4674,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R (R Z6873 u64 64) u128 128),Z1288,Z1288⟩,(R u42 Z2256 42),(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5234 u63 63),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u15 Z1570 15),(R (R Z7166 u64 64) u128 128),(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R Z2504 u128 128),Z3493⟩,⟨⟨Z938,Z5560,Z938,Z938⟩,⟨(R u68 Z1864 68),(R (R Z7467 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2699,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u91 91),(R Z5571 u63 63),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1888 53),(R (R Z7487 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z2705⟩,⟨⟨(R u68 Z174 68),Z4176,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,Z6372,Z1134,Z1134⟩,⟨Z2047,(R (R (R Z7722 u64 64) u92 92) u128 128),Z2047,Z2047⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨(R u65 Z428 65),(R Z4691 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1300,(R (R Z6900 u64 64) u128 128),Z1300,Z1300⟩,(R u107 Z2273 107),Z3092⟩,⟨⟨(R u15 Z710 15),Z5292,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1605 u79 79) u91 91),Z7179,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R u57 (R u53 Z2524 53) 57),Z3503⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),Z5698,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1948 u46 46),(R (R Z7556 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2731 53)⟩,⟨⟨Z228,Z4258,Z228,Z228⟩,⟨Z1165,(R Z6562 u94 94),Z1165,Z1165⟩,⟨Z2071,(R (R (R Z7768 u64 64) u94 94) u128 128),Z2071,Z2071⟩,Z2908⟩,⟨⟨(R u4 Z548 4),Z5066,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1347,(R (R Z6958 u64 64) u128 128),Z1347,Z1347⟩,Z2334,(R Z3259 u128 128)⟩,⟨⟨(R u15 Z765 15),(R (R Z5326 u63 63) u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u42 Z1720 42),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u42 Z1720 42),(R u42 Z1720 42)⟩,Z2602,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5851 u63 63),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1969,(R (R Z7604 u64 64) u128 128),Z1969,Z1969⟩,(R u117 Z2750 117)⟩,⟨⟨(R Z328 u79 79),(R Z4346 u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1210 96),(R Z6721 u94 94),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u42 Z2151 42),(R (R Z7822 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z595 u92 92),Z5130,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1415 u32 32),(R (R Z7035 u64 64) u128 128),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u107 Z2433 107),Z3359⟩,⟨⟨(R u65 Z849 65),Z5408,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 (R u103 Z1796 103) 107),(R Z7310 u94 94),(R u107 (R u103 Z1796 103) 107),(R u107 (R u103 Z1796 103) 107)⟩,Z2646,Z3601⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3877,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1100,(R Z6130 u94 94),Z1100,Z1100⟩,⟨(R u103 Z2016 103),Z7673,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u68 Z372 68),Z4483,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1244 57),(R Z6808 u94 94),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u107 Z2235 107),(R (R Z3024 u43 43) u63 63)⟩,⟨⟨(R u78 Z683 78),Z5200,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1497 u94 94),(R Z7123 u92 92),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2481,Z3425⟩,⟨⟨Z903,(R Z5494 u91 91),Z903,Z903⟩,⟨(R u4 Z1837 4),(R (R Z7422 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2680,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R Z5580 u63 63),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1905 117),(R (R Z7500 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2710⟩,⟨⟨(R u1 Z181 1),(R Z4187 u63 63),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1146,(R Z6406 u92 92),Z1146,Z1146⟩,⟨(R Z2055 u39 39),(R (R (R Z7731 u64 64) u92 92) u128 128),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2878⟩,⟨⟨Z440,(R Z4706 u63 63),Z440,Z440⟩,⟨(R Z1311 u58 58),(R Z6913 u46 46),(R Z1311 u58 58),(R Z1311 u58 58)⟩,(R u107 Z2278 107),(R Z3102 u92 92)⟩,⟨⟨(R u15 Z714 15),Z5299,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z7193,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,(R u121 (R u117 Z2550 117) 121),Z3531⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R Z5706 u63 63),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1952,(R (R Z7566 u64 64) u128 128),Z1952,Z1952⟩,(R u117 Z2737 117)⟩,⟨⟨(R Z254 u14 14),Z4298,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1178,(R (R Z6597 u64 64) u128 128),Z1178,Z1178⟩,⟨Z2082,(R Z7787 u46 46),Z2082,Z2082⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z557 4),(R Z5073 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1355,(R (R Z6981 u64 64) u128 128),Z1355,Z1355⟩,Z2346,Z3317⟩,⟨⟨(R u78 Z797 78),Z5355,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1739,(R Z7268 u46 46),Z1739,Z1739⟩,Z2608,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5859 u63 63),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,(R (R Z7622 u64 64) u128 128),Z1974,Z1974⟩,(R u62 (R u53 Z2755 53) 62)⟩,⟨⟨(R u4 Z341 4),(R (R Z4366 u63 63) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1216 96),Z6740,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R Z7832 u64 64) u128 128),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u15 Z615 15),Z5172,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1450,(R Z7071 u92 92),Z1450,Z1450⟩,(R u103 Z2441 103),Z3376⟩,⟨⟨Z873,(R Z5424 u91 91),Z873,Z873⟩,⟨(R u103 Z1803 103),(R (R (R Z7352 u64 64) u92 92) u128 128),(R u103 Z1803 103),(R u103 Z1803 103)⟩,Z2662,Z3620⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3915 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,Z6182,Z1114,Z1114⟩,⟨(R u103 Z2022 103),(R (R Z7681 u64 64) u128 128),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u68 Z379 68),(R Z4512 u63 63),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1254 57),(R (R Z6828 u64 64) u128 128),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u107 Z2239 107),(R u121 Z3036 121)⟩,⟨⟨(R u78 Z691 78),(R Z5207 u63 63),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u62 Z1509 62),(R (R Z7133 u46 46) u94 94),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2489,Z3470⟩,⟨⟨Z913,(R (R Z5502 u63 63) u91 91),Z913,Z913⟩,⟨(R u68 Z1853 68),(R (R Z7433 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2691,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z5686 u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7513 u92 92),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,Z2716⟩,⟨⟨(R u65 Z207 65),Z4198,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1156,(R (R Z6448 u64 64) u128 128),Z1156,Z1156⟩,⟨(R u103 Z2061 103),(R (R Z7744 u46 46) u94 94),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u78 Z467 78),(R Z4718 u63 63),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z6928 u46 46),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,Z2295,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z718 15),Z5304,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u1 Z1663 1),(R Z7205 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2576,Z3543⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R u53 Z1027 53),(R Z5831 u63 63),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1961,(R (R Z7578 u92 92) u94 94),Z1961,Z1961⟩,(R u117 Z2741 117)⟩,⟨⟨(R u78 Z268 78),(R Z4309 u63 63),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1183,(R (R Z6688 u64 64) u128 128),Z1183,Z1183⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7803,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u4 Z564 4),Z5084,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1362,(R (R (R Z7000 u64 64) u94 94) u128 128),Z1362,Z1362⟩,(R u78 Z2383 78),Z3337⟩,⟨⟨Z811,Z5392,Z811,Z811⟩,⟨Z1761,(R (R Z7286 u64 64) u128 128),Z1761,Z1761⟩,Z2613,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1084,(R Z5870 u63 63),Z1084,Z1084⟩,⟨(R u103 Z2005 103),(R (R Z7632 u64 64) u128 128),(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u53 Z2759 53)⟩,⟨⟨(R u4 Z351 4),Z4394,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1222 96),(R (R Z6763 u64 64) u128 128),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u107 Z2221 107),(R (R Z7841 u64 64) u128 128),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u78 Z632 78),Z5179,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1471 u61 61),Z7086,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2461,Z3412⟩,⟨⟨Z888,(R Z5448 u91 91),Z888,Z888⟩,⟨(R u4 Z1822 4),(R (R Z7369 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2667,Z3642⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4130 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1124 u94 94),(R Z6250 u92 92),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2026 103),(R (R Z7688 u92 92) u94 94),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u1 Z398 1),(R Z4670 u63 63),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R Z6845 u94 94),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u42 Z2253 42),Z3060⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5221 u63 63) u91 91),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1564,(R (R Z7157 u64 64) u128 128),Z1564,Z1564⟩,Z2498,Z3488⟩,⟨⟨Z917,Z5526,Z917,Z917⟩,⟨(R u68 Z1860 68),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2695,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),Z5693,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1931,(R (R Z7527 u46 46) u94 94),Z1931,Z1931⟩,(R u53 Z2724 53)⟩,⟨⟨(R u65 Z214 65),(R Z4250 u63 63),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1161,(R Z6526 u92 92),Z1161,Z1161⟩,⟨(R u103 Z2066 103),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2901⟩,⟨⟨Z493,(R Z4726 u63 63),Z493,Z493⟩,⟨(R Z1339 u94 94),(R Z6942 u46 46),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R Z2320 u46 46) u61 61),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u15 Z722 15),(R Z5313 u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1694 65),(R (R Z7237 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2598,Z3555⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3829,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1039 53),Z5839,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1965,(R Z7589 u94 94),Z1965,Z1965⟩,(R u117 Z2745 117)⟩,⟨⟨(R u15 Z289 15),(R Z4314 u91 91),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1198,(R (R Z6710 u64 64) u128 128),Z1198,Z1198⟩,⟨(R u121 Z2128 121),(R (R Z7816 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z581 68),(R Z5096 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1396,(R Z7023 u46 46),Z1396,Z1396⟩,(R u15 Z2405 15),Z3352⟩,⟨⟨Z833,(R Z5402 u63 63),Z833,Z833⟩,⟨Z1765,Z7298,Z1765,Z1765⟩,Z2634,Z3594⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1093,(R (R Z6098 u64 64) u128 128),Z1093,Z1093⟩,⟨(R u103 Z2010 103),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u117 Z2780 117)⟩,⟨⟨(R u68 Z365 68),Z4402,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1231,(R (R Z6792 u64 64) u128 128),Z1231,Z1231⟩,⟨(R u107 Z2228 107),(R (R Z7848 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2999⟩,⟨⟨(R Z651 u79 79),(R Z5186 u63 63),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1485,(R Z7103 u46 46),Z1485,Z1485⟩,(R Z2476 u46 46),Z3418⟩,⟨⟨Z895,(R (R Z5487 u63 63) u91 91),Z895,Z895⟩,⟨(R u4 Z1831 4),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2673,Z3651⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4166,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1128 u94 94),(R (R Z6348 u64 64) u128 128),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2030,(R (R (R Z7704 u64 64) u92 92) u128 128),Z2030,Z2030⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u65 Z421 65),Z4682,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1293,(R (R Z6877 u64 64) u128 128),Z1293,Z1293⟩,(R u42 Z2258 42),(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u15 Z706 15),Z5251,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1581 96),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R Z2505 u128 128),Z3495⟩,⟨⟨Z940,(R Z5565 u63 63),Z940,Z940⟩,⟨Z1871,(R (R Z7473 u64 64) u128 128),Z1871,Z1871⟩,Z2700,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,Z5573,Z966,Z966⟩,⟨(R u53 Z1891 53),(R (R Z7488 u64 64) u128 128),(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2706⟩,⟨⟨Z175,Z4178,Z175,Z175⟩,⟨Z1135,Z6394,Z1135,Z1135⟩,⟨Z2050,(R (R Z7723 u46 46) u92 92),Z2050,Z2050⟩,Z2859⟩,⟨⟨(R u65 Z430 65),(R Z4692 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,Z6901,Z1302,Z1302⟩,(R u107 Z2274 107),(R Z3099 u128 128)⟩,⟨⟨(R u15 Z711 15),Z5294,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1640 96),(R Z7184 u46 46),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u57 (R u53 Z2525 53) 57),Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3792,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z5699,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1949 u46 46),(R (R Z7560 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2732 53)⟩,⟨⟨(R Z249 u14 14),Z4290,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1172,(R (R (R Z6566 u64 64) u94 94) u128 128),Z1172,Z1172⟩,⟨Z2072,(R (R Z7775 u64 64) u128 128),Z2072,Z2072⟩,(R Z2909 u128 128)⟩,⟨⟨(R u4 Z551 4),Z5068,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1348,Z6964,Z1348,Z1348⟩,Z2336,(R Z3260 u128 128)⟩,⟨⟨(R u15 Z767 15),Z5333,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u42 Z1726 42),(R Z7261 u46 46),(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2605,Z3572⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3839,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),Z5853,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,(R Z7608 u46 46),Z1971,Z1971⟩,(R u117 Z2751 117)⟩,⟨⟨(R u4 Z335 4),(R Z4348 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1212,Z6725,Z1212,Z1212⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z7825,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,(R u121 Z2938 121)⟩,⟨⟨Z599,Z5131,Z599,Z599⟩,⟨(R Z1419 u32 32),(R (R Z7036 u64 64) u128 128),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u103 Z2435 103),Z3372⟩,⟨⟨(R u65 Z851 65),(R Z5411 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1797 103),(R (R Z7319 u64 64) u128 128),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2649,Z3602⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3878,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1101,Z6140,Z1101,Z1101⟩,⟨(R u103 Z2018 103),Z7675,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u68 Z373 68),(R Z4509 u63 63),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1248 57),(R (R Z6817 u64 64) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u107 Z2236 107),(R u121 Z3026 121)⟩,⟨⟨(R u78 Z685 78),Z5201,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1498 u94 94),(R (R Z7124 u46 46) u92 92),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2482,Z3427⟩,⟨⟨Z905,(R Z5495 u91 91),Z905,Z905⟩,⟨(R u4 Z1838 4),Z7428,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2681,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R Z5583 u63 63),Z970,Z970⟩,⟨(R u117 Z1907 117),Z7509,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2713⟩,⟨⟨(R u1 Z186 1),(R Z4188 u63 63),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,(R Z6410 u94 94),Z1151,Z1151⟩,⟨(R u103 Z2057 103),(R (R (R Z7732 u64 64) u92 92) u128 128),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u42 Z450 42),(R Z4707 u63 63),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1313 u58 58),(R (R Z6916 u64 64) u128 128),(R Z1313 u58 58),(R Z1313 u58 58)⟩,Z2285,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u15 Z715 15),Z5300,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z7198 u46 46),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,(R u121 (R u117 Z2551 117) 121),Z3534⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R Z5822 u63 63),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,(R Z7567 u92 92),Z1954,Z1954⟩,(R u117 Z2738 117)⟩,⟨⟨(R u78 Z262 78),Z4300,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1179,(R (R Z6598 u64 64) u128 128),Z1179,Z1179⟩,⟨Z2083,(R (R Z7790 u64 64) u128 128),Z2083,Z2083⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z560 4),Z5081,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1358,(R (R Z6988 u46 46) u92 92),Z1358,Z1358⟩,Z2347,Z3321⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5356,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1744,(R (R Z7271 u64 64) u128 128),Z1744,Z1744⟩,Z2609,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3856,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R Z5861 u63 63),Z1076,Z1076⟩,⟨Z1975,(R (R Z7626 u64 64) u128 128),Z1975,Z1975⟩,(R u53 Z2756 53)⟩,⟨⟨(R u4 Z345 4),(R (R Z4367 u63 63) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1217 96),(R (R Z6747 u64 64) u128 128),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2216 107),Z7835,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u121 Z2943 121)⟩,⟨⟨Z618,Z5173,Z618,Z618⟩,⟨Z1453,Z7077,Z1453,Z1453⟩,(R u107 (R u103 Z2444 103) 107),Z3378⟩,⟨⟨Z879,(R Z5425 u91 91),Z879,Z879⟩,⟨(R u107 Z1805 107),(R (R Z7358 u46 46) u94 94),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2663,Z3629⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3971 u63 63),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R Z6194 u94 94),Z1115,Z1115⟩,⟨(R u103 Z2023 103),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u53 Z2810 53)⟩,⟨⟨Z387,(R Z4646 u63 63),Z387,Z387⟩,⟨Z1256,(R (R Z6835 u46 46) u92 92),Z1256,Z1256⟩,(R u107 Z2240 107),(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨(R u78 Z693 78),(R Z5216 u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u62 Z1518 62),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2491,Z3471⟩,⟨⟨Z914,(R (R Z5505 u63 63) u91 91),Z914,Z914⟩,⟨(R u68 Z1854 68),(R Z7439 u92 92),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2692,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),Z5687,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),(R (R Z7518 u46 46) u92 92),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2717⟩,⟨⟨(R u65 Z208 65),Z4230,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1157,(R Z6454 u94 94),Z1157,Z1157⟩,⟨(R u103 Z2062 103),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2892⟩,⟨⟨(R u78 Z472 78),(R Z4719 u63 63),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z6931 u64 64) u128 128),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R (R Z2316 u46 46) u61 61),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z719 15),(R Z5306 u63 63),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1680,(R (R Z7214 u64 64) u128 128),Z1680,Z1680⟩,(R Z2581 u58 58),Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3826,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5834 u63 63),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1962,(R (R Z7584 u46 46) u92 92),Z1962,Z1962⟩,(R u117 Z2742 117)⟩,⟨⟨(R u78 Z269 78),(R Z4310 u63 63),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1185,(R (R (R Z6697 u46 46) u64 64) u128 128),Z1185,Z1185⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7806,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z566 4),(R Z5087 u63 63),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1363,(R (R Z7008 u64 64) u128 128),Z1363,Z1363⟩,(R u78 Z2389 78),Z3339⟩,⟨⟨(R u1 Z814 1),(R Z5396 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2622,Z3586⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3861,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,(R Z5990 u94 94),Z1087,Z1087⟩,⟨(R u103 Z2007 103),(R Z7641 u92 92),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u4 Z352 4),Z4396,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1223 96),(R (R Z6778 u64 64) u128 128),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u107 Z2222 107),(R (R Z7842 u64 64) u128 128),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u78 Z633 78),Z5180,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1472 u61 61),(R Z7091 u46 46),(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2463,Z3413⟩,⟨⟨Z890,(R (R Z5453 u63 63) u91 91),Z890,Z890⟩,⟨(R u4 Z1825 4),(R (R Z7376 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2668,Z3645⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4134,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,(R Z6254 u94 94),Z1125,Z1125⟩,⟨(R u103 Z2027 103),(R (R (R Z7693 u46 46) u92 92) u94 94),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨(R u1 Z404 1),(R Z4671 u63 63),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u42 Z2254 42),Z3061⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5228,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u15 Z1565 15),Z7161,(R u15 Z1565 15),(R u15 Z1565 15)⟩,Z2502,Z3489⟩,⟨⟨Z919,(R Z5531 u63 63),Z919,Z919⟩,⟨(R u68 Z1862 68),Z7458,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2697,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z5694,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,(R Z7528 u94 94),Z1937,Z1937⟩,(R u53 Z2725 53)⟩,⟨⟨(R u65 Z218 65),(R Z4251 u63 63),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1162,(R (R (R Z6532 u64 64) u92 92) u128 128),Z1162,Z1162⟩,⟨Z2067,(R (R (R Z7762 u64 64) u94 94) u128 128),Z2067,Z2067⟩,Z2904⟩,⟨⟨(R Z517 u43 43),(R Z4727 u63 63),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z6945 u64 64) u128 128),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2325,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨(R u15 Z723 15),(R Z5319 u91 91),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1700 65),(R (R Z7244 u46 46) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2599,Z3559⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5842 u63 63),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,(R (R Z7593 u46 46) u94 94),Z1966,Z1966⟩,(R u117 Z2747 117)⟩,⟨⟨(R Z304 u39 39),(R Z4322 u91 91),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1203 u32 32),Z6716,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u42 Z2138 42),Z7818,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z583 68),(R (R Z5101 u63 63) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1398,(R (R Z7026 u64 64) u128 128),Z1398,Z1398⟩,(R u107 Z2428 107),Z3353⟩,⟨⟨(R u65 Z840 65),Z5403,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1787 u39 39) u43 43),(R Z7303 u46 46),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,Z2635,Z3595⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1094,(R (R Z6100 u64 64) u128 128),Z1094,Z1094⟩,⟨(R u103 Z2011 103),(R (R Z7659 u64 64) u128 128),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u117 Z2782 117)⟩,⟨⟨(R u68 Z366 68),(R Z4417 u63 63),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,(R Z6796 u94 94),Z1235,Z1235⟩,⟨(R u107 Z2230 107),(R (R (R Z7850 u46 46) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z679 78),(R Z5189 u63 63),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1487,(R (R Z7106 u64 64) u128 128),Z1487,Z1487⟩,(R (R Z2477 u46 46) u64 64),Z3420⟩,⟨⟨Z897,(R Z5488 u91 91),Z897,Z897⟩,⟨(R u4 Z1833 4),(R (R Z7396 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2674,Z3674⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4168,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,Z6350,Z1129,Z1129⟩,⟨Z2041,(R (R Z7708 u46 46) u92 92),Z2041,Z2041⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z422 65),Z4683,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1294,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1294,Z1294⟩,Z2259,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u15 Z707 15),Z5254,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1583 96),(R (R Z7171 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R Z2506 u128 128),Z3498⟩,⟨⟨Z941,Z5566,Z941,Z941⟩,⟨(R u53 Z1877 53),(R (R Z7478 u64 64) u128 128),(R u53 Z1877 53),(R u53 Z1877 53)⟩,Z2701,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),Z5574,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7490 u92 92),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,Z2707⟩,⟨⟨(R u1 Z176 1),(R Z4185 u63 63),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,(R (R Z6398 u64 64) u128 128),Z1137,Z1137⟩,⟨(R Z2052 u39 39),(R (R (R Z7726 u64 64) u92 92) u128 128),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2865⟩,⟨⟨(R u65 Z431 65),Z4698,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1305,Z6902,Z1305,Z1305⟩,(R u107 Z2275 107),(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u15 Z712 15),(R Z5297 u63 63),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z7185,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3527⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z5701 u63 63),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1950 u46 46),(R (R (R Z7563 u46 46) u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2735 53)⟩,⟨⟨(R Z250 u14 14),Z4292,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1176,(R (R (R Z6568 u64 64) u94 94) u128 128),Z1176,Z1176⟩,⟨Z2073,(R (R Z7781 u64 64) u128 128),Z2073,Z2073⟩,(R Z2910 u128 128)⟩,⟨⟨(R u4 Z554 4),Z5069,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1349,(R (R Z6970 u64 64) u128 128),Z1349,Z1349⟩,Z2342,(R Z3261 u128 128)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5334,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u42 Z1729 42),Z7262,(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2606,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3840,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),Z5854,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,(R (R Z7617 u64 64) u128 128),Z1972,Z1972⟩,(R u117 Z2752 117)⟩,⟨⟨(R u4 Z339 4),(R Z4350 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1213 96),(R (R Z6730 u64 64) u128 128),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R Z7826 u64 64) u128 128),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u15 Z612 15),(R Z5137 u63 63),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1420 u32 32),(R (R Z7052 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u107 (R u103 Z2438 103) 107),Z3373⟩,⟨⟨Z859,(R Z5414 u63 63),Z859,Z859⟩,⟨(R u107 Z1799 107),(R (R Z7331 u64 64) u128 128),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2660,Z3603⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3879,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,(R (R Z6168 u64 64) u128 128),Z1103,Z1103⟩,⟨(R u103 Z2020 103),(R (R Z7677 u64 64) u128 128),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R Z2805 u126 126)⟩,⟨⟨(R u68 Z377 68),(R Z4510 u63 63),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1251 57),Z6823,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u107 Z2237 107),(R u121 Z3027 121)⟩,⟨⟨(R u78 Z687 78),Z5203,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1505,(R (R (R Z7127 u64 64) u92 92) u128 128),Z1505,Z1505⟩,Z2484,Z3428⟩,⟨⟨Z908,(R Z5496 u91 91),Z908,Z908⟩,⟨(R u68 Z1848 68),Z7429,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2683,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3761,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R Z5585 u63 63),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z7511 u64 64) u128 128),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,Z2714⟩,⟨⟨(R u65 Z202 65),Z4190,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,Z6442,Z1153,Z1153⟩,⟨(R u103 Z2058 103),(R (R Z7737 u46 46) u94 94),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u42 Z456 42),(R Z4708 u63 63),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1322,Z6917,Z1322,Z1322⟩,Z2287,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u15 Z716 15),(R Z5302 u63 63),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z7199,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,Z2560,Z3539⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1018 u92 92),Z5825,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1955,Z7576,Z1955,Z1955⟩,(R u117 Z2739 117)⟩,⟨⟨(R u78 Z263 78),Z4302,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1180,(R (R Z6600 u64 64) u128 128),Z1180,Z1180⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z561 4),Z5082,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1359,(R (R (R Z6991 u64 64) u92 92) u128 128),Z1359,Z1359⟩,Z2376,Z3323⟩,⟨⟨(R u78 Z799 78),Z5359,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1750,(R (R Z7277 u64 64) u128 128),Z1750,Z1750⟩,Z2610,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,(R Z5865 u63 63),Z1079,Z1079⟩,⟨Z1976,(R (R (R Z7629 u46 46) u64 64) u128 128),Z1976,Z1976⟩,(R u53 Z2757 53)⟩,⟨⟨(R u4 Z346 4),(R (R Z4368 u63 63) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1218,Z6750,Z1218,Z1218⟩,⟨(R u107 Z2219 107),(R (R Z7836 u64 64) u128 128),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u121 Z2944 121)⟩,⟨⟨Z619,Z5174,Z619,Z619⟩,⟨(R Z1469 u61 61),(R (R Z7081 u64 64) u128 128),(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2454,Z3380⟩,⟨⟨Z882,(R Z5428 u91 91),Z882,Z882⟩,⟨(R u107 (R u103 Z1808 103) 107),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u107 (R u103 Z1808 103) 107),(R u107 (R u103 Z1808 103) 107)⟩,Z2665,Z3635⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4122,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1118,(R (R Z6232 u64 64) u128 128),Z1118,Z1118⟩,⟨(R u103 Z2024 103),(R (R Z7686 u64 64) u128 128),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u1 Z389 1),(R Z4648 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u107 Z2241 107),(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R u78 Z696 78),(R Z5217 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z7144 u64 64) u128 128),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,Z2493,Z3472⟩,⟨⟨Z915,(R (R Z5507 u63 63) u91 91),Z915,Z915⟩,⟨(R u68 Z1857 68),(R (R (R Z7443 u64 64) u92 92) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2693,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),Z5689,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2718⟩,⟨⟨(R u65 Z212 65),Z4242,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1158,(R (R Z6490 u64 64) u128 128),Z1158,Z1158⟩,⟨(R u103 Z2064 103),(R (R Z7750 u46 46) u94 94),(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2895⟩,⟨⟨(R u78 Z478 78),(R Z4720 u63 63),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6937,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R (R Z2318 u46 46) u61 61),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u15 Z720 15),(R Z5309 u63 63),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1689 65),(R Z7223 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2582 u58 58),Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3827,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5836 u63 63),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1963,(R Z7586 u92 92),Z1963,Z1963⟩,(R u117 Z2743 117)⟩,⟨⟨(R u78 Z274 78),(R Z4311 u63 63),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1186,(R (R (R Z6700 u46 46) u64 64) u128 128),Z1186,Z1186⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7810,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z574 68),(R Z5088 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1364,(R (R Z7015 u64 64) u128 128),Z1364,Z1364⟩,(R (R Z2395 u106 106) u126 126),Z3341⟩,⟨⟨(R u1 Z817 1),Z5398,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u106 106),(R (R Z7291 u64 64) u128 128),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2623,Z3589⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3866,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1088,Z6000,Z1088,Z1088⟩,⟨(R u103 Z2008 103),(R (R (R Z7642 u64 64) u92 92) u128 128),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u62 (R u53 Z2761 53) 62)⟩,⟨⟨(R u4 Z353 4),Z4398,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1226 96),Z6781,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u107 Z2224 107),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z634 78),(R Z5182 u63 63),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1473 u61 61),(R (R Z7094 u64 64) u128 128),(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2472,Z3415⟩,⟨⟨Z891,(R Z5481 u91 91),Z891,Z891⟩,⟨(R u4 Z1827 4),(R (R Z7387 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2669,Z3647⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4162,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1126 u94 94),(R (R Z6292 u64 64) u128 128),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2028 103),(R (R (R (R Z7696 u64 64) u92 92) u94 94) u128 128),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z415 65),(R Z4672 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R Z6855 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u42 Z2255 42),Z3072⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5229,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u15 Z1567 15),(R (R Z7162 u64 64) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R Z2503 u128 128),Z3491⟩,⟨⟨Z935,Z5559,Z935,Z935⟩,⟨(R u68 Z1863 68),(R (R Z7460 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2698,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z5695,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1945 u46 46),(R (R (R Z7530 u64 64) u94 94) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2728 53)⟩,⟨⟨(R u65 Z219 65),(R Z4252 u63 63),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,(R Z6534 u94 94),Z1163,Z1163⟩,⟨Z2068,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),Z2068,Z2068⟩,(R Z2906 u128 128)⟩,⟨⟨(R u107 Z523 107),(R Z4728 u63 63),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1343,Z6947,Z1343,Z1343⟩,Z2328,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u15 Z724 15),(R Z5320 u91 91),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1706,(R (R (R Z7247 u64 64) u92 92) u128 128),Z1706,Z1706⟩,Z2600,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5846 u63 63),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1967,(R (R (R Z7596 u64 64) u94 94) u128 128),Z1967,Z1967⟩,(R u117 Z2748 117)⟩,⟨⟨(R u103 Z317 103),(R Z4342 u91 91),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1207 u32 32),Z6717,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u42 Z2140 42),(R Z7819 u46 46),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z587 68),Z5108,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1403,(R (R Z7030 u64 64) u128 128),Z1403,Z1403⟩,(R u103 Z2429 103),Z3355⟩,⟨⟨(R u65 Z843 65),Z5404,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1789 u43 43),Z7304,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2637,Z3596⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3875,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1098,Z6114,Z1098,Z1098⟩,⟨(R u103 Z2012 103),(R (R Z7666 u64 64) u128 128),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u68 Z367 68),(R Z4418 u63 63),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),Z6803,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2233 107),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z680 78),(R Z5191 u63 63),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1495 u94 94),(R (R Z7117 u64 64) u128 128),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R Z2478 u46 46) u64 64),Z3422⟩,⟨⟨Z899,(R Z5489 u91 91),Z899,Z899⟩,⟨(R u4 Z1834 4),(R (R Z7397 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2677,Z3675⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4170,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1130,(R Z6358 u92 92),Z1130,Z1130⟩,⟨Z2042,(R (R (R Z7711 u64 64) u92 92) u128 128),Z2042,Z2042⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u65 Z424 65),(R Z4689 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,(R (R Z6882 u64 64) u128 128),Z1296,Z1296⟩,Z2261,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u15 Z708 15),(R Z5257 u63 63),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1588 96),(R (R Z7172 u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3500⟩,⟨⟨Z942,Z5567,Z942,Z942⟩,⟨(R u53 Z1879 53),(R (R Z7482 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2703,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25284 ok25284)
